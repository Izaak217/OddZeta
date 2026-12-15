module

import Batteries.Tactic.Lint
public import OddZeta.Realizations
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # OddZeta.IntegralExtension · v0.3.1

The finite-coefficient argument of §3.4. The group is allowed to have torsion.
Cochains are taken on the restricted group. Only the part of the comparison that
detects classes modulo dyadic powers is used.
-/

@[expose] public section

namespace OddZeta.IntegralExtension

/-- A nontorsion element of a finite type abelian group is detected by an
integer-valued coordinate, including when the group has 2-primary torsion. -/
theorem detecting_coordinate {B : Type} [AddCommGroup B] [Module.Finite ℤ B]
    {c : B} (hc : c ∉ Submodule.torsion ℤ B) :
    ∃ f : B →ₗ[ℤ] ℤ, f c ≠ 0 := by
  let T := Submodule.torsion ℤ B
  have hn : T.mkQ c ≠ 0 := by
    intro eq
    exact hc ((Submodule.Quotient.mk_eq_zero T).mp eq)
  let e := Module.Free.chooseBasis ℤ (B ⧸ T)
  by_contra! hf
  apply hn
  rw [e.ext_elem_iff]
  intro i
  simpa using (show e.coord i (T.mkQ c) = 0 from hf ((e.coord i).comp T.mkQ))

/-- A fixed multiple of a nontorsion class cannot vanish modulo every
positive power of two. No assertion of torsion-freeness of the whole group
is required. -/
theorem separated {B : Type} [AddCommGroup B] [Module.Finite ℤ B]
    {c : B} (hc : c ∉ Submodule.torsion ℤ B) (h : ℕ) :
    ¬ ∀ a : ℕ, 0 < a → ∃ y : B, ((2 : ℤ) ^ h) • c = ((2 : ℤ) ^ a) • y := by
  obtain ⟨f, hf⟩ := detecting_coordinate hc
  let m := (2 : ℤ) ^ h * f c
  have hm : m ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hf
  intro hdiv
  obtain ⟨y, hy⟩ := hdiv m.natAbs (Int.natAbs_pos.mpr hm)
  have hd : (2 : ℤ) ^ m.natAbs ∣ m := by
    refine ⟨f y, ?_⟩
    simpa only [map_smul, smul_eq_mul] using congrArg f hy
  apply hm
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

/-- Clearing a dyadic denominator uses a single power independent of the
reduction level. -/
theorem clear (v : ℚ_[2]) : ∃ h : ℕ, ∃ w : ℤ_[2], (w : ℚ_[2]) = 2 ^ h * v := by
  by_cases hv : v = 0
  · exact ⟨0, 0, by simp [hv]⟩
  obtain ⟨h, hh⟩ := PadicInt.exists_pow_neg_lt 2 (inv_pos.mpr (norm_pos_iff.mpr hv))
  have hnorm : ‖(2 : ℚ_[2]) ^ h * v‖ ≤ 1 := by
    have he : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
    rw [norm_mul, norm_pow, he, inv_pow]
    rw [zpow_neg, zpow_natCast, Nat.cast_ofNat] at hh
    rw [← one_div ‖v‖] at hh
    exact le_of_lt ((lt_div_iff₀ (norm_pos_iff.mpr hv)).mp hh)
  exact ⟨h, ⟨_, hnorm⟩, rfl⟩


/-- The coefficient character on the restricted group, reduced mod 2^a. -/
noncomputable def boundary (J : Subgroup Gamma) (s a : ℕ) :
    ZMod (2^a) →ₗ[ZMod (2^a)] (J → ZMod (2^a)) where
  toFun v g := PadicInt.toZModPow a ((chi g.val).val ^ s - 1) * v
  map_add' _ _ := by ext; simp only [Pi.add_apply, mul_add]
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Cochains modulo coboundaries. First cohomology maps injectively into
this larger quotient, so a zero-class test needs no cocycle hypotheses. -/
abbrev Classes (J : Subgroup Gamma) (s a : ℕ) :=
  (J → ZMod (2^a)) ⧸ LinearMap.range (boundary J s a)

/-- The class of the reduction of an integral cochain. -/
noncomputable def reduced (J : Subgroup Gamma) (s a : ℕ) (z : J → ℤ_[2]) :
    Classes J s a :=
  (LinearMap.range (boundary J s a)).mkQ (fun g => PadicInt.toZModPow a (z g))

/-- Clearing the primitive once suffices for *all* finite reductions. -/
theorem vanishes {J : Subgroup Gamma} {s : ℕ} (z : J → ℤ_[2]) (v : ℚ_[2])
    (hv : ∀ g : J, (z g : ℚ_[2]) = (((chi g.val).val : ℚ_[2]) ^ s - 1) * v) :
    ∃ h : ℕ, ∀ a : ℕ, ((2 : ℤ)^h) • reduced J s a z = 0 := by
  obtain ⟨h, w, hw⟩ := clear v
  have hi (g : J) : (2 : ℤ_[2])^h * z g = ((chi g.val).val ^ s - 1) * w := by
    apply PadicInt.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_sub, PadicInt.coe_one, hw, hv]
    have h2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
      simpa only [Nat.cast_ofNat] using (PadicInt.coe_natCast (p := 2) 2)
    rw [h2]
    ring
  refine ⟨h, fun a => ?_⟩
  rw [reduced, ← map_zsmul]
  apply (Submodule.Quotient.mk_eq_zero (LinearMap.range (boundary J s a))).mpr
  refine ⟨PadicInt.toZModPow a w, ?_⟩
  funext g
  change PadicInt.toZModPow a ((chi g.val).val ^ s - 1) * PadicInt.toZModPow a w =
    ((2 : ℤ)^h) • PadicInt.toZModPow a (z g)
  rw [← map_mul, ← hi, map_mul, map_pow, map_ofNat, zsmul_eq_mul, Int.cast_pow,
    Int.cast_ofNat]


/-- The finite realization map detects the integral class in the quotient.
The coefficient maps are additive. The kernel condition is the injectivity
of the induced maps on B / 2^a B. -/
theorem no_primitive {B : Type} [AddCommGroup B] [Module.Finite ℤ B]
    {J : Subgroup Gamma} {s : ℕ} {c : B}
    (hc : c ∉ Submodule.torsion ℤ B) (z : J → ℤ_[2])
    (red : ∀ a : ℕ, B →+ Classes J s a)
    (inj : ∀ a : ℕ, 0 < a → ∀ x : B, red a x = 0 → ∃ y : B, x = ((2 : ℤ) ^ a) • y)
    (rep : ∀ a : ℕ, 0 < a → red a c = reduced J s a z) :
    ¬ ∃ v : ℚ_[2], ∀ g : J, (z g : ℚ_[2]) = (((chi g.val).val : ℚ_[2]) ^ s - 1) * v := by
  rintro ⟨v, hv⟩
  obtain ⟨h, hzero⟩ := vanishes z v hv
  apply separated hc h
  intro a ha
  apply inj a ha
  rw [map_zsmul, rep a ha, hzero]

/-- Restriction followed by the norm and clearing denominators. The
rational extension class can only vanish if there is a Hodge retraction. -/
theorem nontorsion {B A : Type} [AddCommGroup B] [AddCommGroup A] [Module ℚ A]
    {c : B} (s : Order) (x : A) (transfer : B →+ A)
    (d : ℤ) (hd : d ≠ 0) (htr : transfer c = ((2 : ℤ) * d) • x)
    (split : x = 0 → ∃ y : ℚ, riemannZeta s.val + (y : ℂ) * tau ^ s.val = 0) :
    c ∉ Submodule.torsion ℤ B := by
  intro h
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff c).mp h
  have hn : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.property
  change (a : ℤ) • c = 0 at ha
  have he := congrArg transfer ha
  rw [map_zsmul, htr, map_zero, smul_smul, ← Int.cast_smul_eq_zsmul ℚ] at he
  have hx := (smul_eq_zero.mp he).resolve_left (by
    apply Int.cast_ne_zero.mpr
    exact mul_ne_zero hn (mul_ne_zero (by decide) hd))
  obtain ⟨y, hy⟩ := split hx
  have hf : (fun j : Bool => if j then (y : ℚ_[2]) else 1) ∈
      hodgeHomSpan ℚ_[2] s.val := by
    apply Submodule.subset_span
    refine ⟨1, y, by simpa only [Rat.cast_one, one_mul] using hy, ?_⟩
    simp
  rw [hodgeHomSpan_eq_bot s.property.1 s.property.2, Submodule.mem_bot] at hf
  exact one_ne_zero (congrFun hf false)

end OddZeta.IntegralExtension

#lint+ docBlameThm
