module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterReduction
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Dyadic realization injection on mixed Tate extensions · v3.0.9

Algebraic core of Lemma 3.3 (eq. (3.4)) in §3.4 and its applications in
§§2.4 and 3.3. Given compatible mod-2^a comparison maps on an integral source
whose finite subsets lie in finitely generated 2-saturated subgroups (covering
both `r ≥ 2` via `H¹_mot(O_K, ℤ(r))` and `r = 1` via `S`-unit groups in `Kˣ`),
we construct the continuous `ℤ₂`-module structure on the inverse limit, prove
injectivity of `ℤ₂ ⊗[ℤ] L → varprojlim H_a` without assuming torsion-freeness,
invert `2` via bounded denominators, and deduce global injectivity of
`ℚ₂ ⊗[ℚ] (ℚ ⊗[ℤ] M) → V`.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.DyadicInjection

open scoped TensorProduct
open Finset

/-! ## Inverse limit with its continuous 2-adic module structure -/

/-- A projective system of abelian groups indexed by `ℕ` whose `a`-th level is
annihilated by `2^a`, such as `H¹(G_K, μ_{2^a}^{⊗ r})`. -/
structure TorsionTower where
  /-- Group at level `a`. -/
  H : ℕ → Type
  /-- Additive group structure at every level. -/
  [group : ∀ a, AddCommGroup (H a)]
  /-- Transition homomorphism from level `a + 1` to level `a`. -/
  step : ∀ a, H (a + 1) →+ H a
  /-- Level `a` is killed by `2^a`. -/
  tor : ∀ a (y : H a), (2 ^ a : ℕ) • y = 0

attribute [instance] TorsionTower.group

/-- Inverse limit of a `2`-power torsion projective system. -/
structure InvLimit (T : TorsionTower) where
  /-- Component at level `a`. -/
  val : ∀ a, T.H a
  /-- Transition compatibility from level `a + 1` to level `a`. -/
  compat : ∀ a, T.step a (val (a + 1)) = val a

namespace InvLimit

variable {T : TorsionTower}

/-- Two inverse-limit elements with equal coordinates at every level are equal. -/
theorem ext {x y : InvLimit T} (h : ∀ a, x.val a = y.val a) : x = y := by
  cases x
  cases y
  congr
  funext a
  exact h a

/-- Componentwise additive group structure on an inverse limit. -/
instance : AddCommGroup (InvLimit T) where
  add x y := ⟨fun a => x.val a + y.val a, fun a => by rw [map_add, x.compat, y.compat]⟩
  zero := ⟨fun _ => 0, fun _ => map_zero _⟩
  neg x := ⟨fun a => -x.val a, fun a => by rw [map_neg, x.compat]⟩
  sub x y := ⟨fun a => x.val a - y.val a, fun a => by rw [map_sub, x.compat, y.compat]⟩
  nsmul n x := ⟨fun a => n • x.val a, fun a => by rw [map_nsmul, x.compat]⟩
  zsmul n x := ⟨fun a => n • x.val a, fun a => by rw [map_zsmul, x.compat]⟩
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  nsmul_zero _ := ext fun _ => zero_nsmul _
  nsmul_succ _ _ := ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := ext fun _ => zero_zsmul _
  zsmul_succ' n x := ext fun a => SubNegMonoid.zsmul_succ' n (x.val a)
  zsmul_neg' n x := ext fun a => SubNegMonoid.zsmul_neg' n (x.val a)
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  add_comm _ _ := ext fun _ => add_comm _ _

/-- Projection from the inverse limit to level `a`. -/
def proj (a : ℕ) : InvLimit T →+ T.H a where
  toFun x := x.val a
  map_zero' := rfl
  map_add' _ _ := rfl

/-- If `2^a` annihilates an abelian group `G`, natural scalar multiplication
depends only on the residue modulo `2^a`. -/
theorem nsmul_eq_of_zmod_eq {G : Type} [AddCommGroup G] {a : ℕ}
    (ht : ∀ y : G, (2 ^ a : ℕ) • y = 0) {m n : ℕ}
    (h : (m : ZMod (2 ^ a)) = (n : ZMod (2 ^ a))) (y : G) :
    m • y = n • y := by
  have hmod : ∀ k : ℕ, k • y = (k % 2 ^ a) • y := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k (2 ^ a)]
    rw [add_nsmul, mul_nsmul, ht, smul_zero, zero_add]
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  have heq : m % 2 ^ a = n % 2 ^ a := by
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast] using hv
  rw [hmod m, hmod n, heq]

/-- Scalar multiplication by `ℤ_[2]` on an inverse limit of `2^a`-torsion groups. -/
def smulAction (z : ℤ_[2]) (x : InvLimit T) : InvLimit T where
  val a := (PadicInt.toZModPow a z).val • x.val a
  compat a := by
    rw [map_nsmul, x.compat]
    apply nsmul_eq_of_zmod_eq (T.tor a)
    have hcast := PadicInt.cast_toZModPow a (a + 1) (Nat.le_succ a) z
    have : NeZero (2 ^ (a + 1)) := ⟨pow_ne_zero (a + 1) (by norm_num)⟩
    have hv : ((PadicInt.toZModPow (a + 1) z).val : ZMod (2 ^ a)) =
        ZMod.cast (PadicInt.toZModPow (a + 1) z) := by
      rw [ZMod.cast_eq_val]
    rw [hv, hcast, ZMod.natCast_zmod_val]

/-- The continuous `ℤ_[2]`-module structure on `InvLimit T`. -/
instance : Module ℤ_[2] (InvLimit T) where
  smul := smulAction
  one_smul x := ext fun a => by
    change (PadicInt.toZModPow a 1).val • x.val a = x.val a
    conv_rhs => rw [← one_nsmul (x.val a)]
    apply nsmul_eq_of_zmod_eq (T.tor a)
    rw [ZMod.natCast_zmod_val, map_one, Nat.cast_one]
  mul_smul z w x := ext fun a => by
    change (PadicInt.toZModPow a (z * w)).val • x.val a =
      (PadicInt.toZModPow a z).val • ((PadicInt.toZModPow a w).val • x.val a)
    rw [← mul_nsmul']
    apply nsmul_eq_of_zmod_eq (T.tor a)
    rw [ZMod.natCast_zmod_val, map_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  smul_zero z := ext fun a => by
    change (PadicInt.toZModPow a z).val • (0 : T.H a) = 0
    exact smul_zero _
  smul_add z x y := ext fun a => by
    change (PadicInt.toZModPow a z).val • (x.val a + y.val a) =
      (PadicInt.toZModPow a z).val • x.val a + (PadicInt.toZModPow a z).val • y.val a
    exact smul_add _ _ _
  add_smul z w x := ext fun a => by
    change (PadicInt.toZModPow a (z + w)).val • x.val a =
      (PadicInt.toZModPow a z).val • x.val a + (PadicInt.toZModPow a w).val • x.val a
    rw [← add_nsmul]
    apply nsmul_eq_of_zmod_eq (T.tor a)
    rw [ZMod.natCast_zmod_val, map_add, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  zero_smul x := ext fun a => by
    change (PadicInt.toZModPow a 0).val • x.val a = 0
    rw [map_zero, ZMod.val_zero, zero_nsmul]

end InvLimit

/-! ## 2-power saturation (handling weight `r = 1` S-unit subgroups) -/

/-- A subgroup `L ≤ M` is `2`-saturated if `2^a • x ∈ L` implies `x ∈ L`.
Valuations outside `S` give this property for `S`-unit groups inside `Kˣ`. -/
def TwoSaturated {M : Type} [AddCommGroup M] (L : AddSubgroup M) : Prop :=
  ∀ (a : ℕ) (x : M), ((2 : ℤ) ^ a) • x ∈ L → x ∈ L

/-- On a `2`-saturated subgroup, injectivity modulo `2^a` on the ambient group
restricts to injectivity modulo `2^a` on the subgroup (`L / 2^a L ↪ M / 2^a M`). -/
theorem sat_mod_two_pow_injective {M G : Type} [AddCommGroup M] [AddCommGroup G]
    (L : AddSubgroup M) (hsat : TwoSaturated L) (a : ℕ) (red : M →+ G)
    (hinj : ∀ x : M, red x = 0 → ∃ y : M, x = ((2 : ℤ) ^ a) • y) :
    ∀ x : L, red x.val = 0 → ∃ y : L, x = ((2 : ℤ) ^ a) • y := by
  intro x hx
  obtain ⟨y, hy⟩ := hinj x.val hx
  have hyL : y ∈ L := hsat a y (hy ▸ x.property)
  refine ⟨⟨y, hyL⟩, ?_⟩
  apply Subtype.ext
  exact hy

/-! ## 2-adic separation of `ℤ_[2] ⊗[ℤ] L` for finitely generated `L` -/

/-- An odd natural number is a unit in `ℤ_[2]`. -/
theorem odd_natCast_isUnit {m : ℕ} (hm : Odd m) : IsUnit (m : ℤ_[2]) := by
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact Nat.not_odd_zero hm
  have hnz : (m : ℤ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hspec := PadicInt.unitCoeff_spec hnz
  rcases Nat.eq_zero_or_pos (m : ℤ_[2]).valuation with hv0 | hvpos
  · rw [hv0, pow_zero, mul_one] at hspec
    rw [hspec]
    exact Units.isUnit _
  · exfalso
    have hmod : PadicInt.toZModPow 1 (m : ℤ_[2]) = 0 := by
      rw [hspec, map_mul, map_pow, map_natCast]
      have h2 : ((2 : ℕ) : ZMod (2 ^ 1)) = 0 := by decide
      rw [h2, zero_pow hvpos.ne', mul_zero]
    rw [map_natCast] at hmod
    have hdvd : 2 ∣ m := by
      simpa only [pow_one] using (ZMod.natCast_eq_zero_iff m (2 ^ 1)).mp hmod
    have hodd := Nat.odd_iff.mp hm
    omega

/-- Every finitely generated torsion `ℤ`-module has a nonzero natural exponent. -/
theorem exists_pos_exponent_of_torsion {T : Type} [AddCommGroup T] [Module.Finite ℤ T]
    (htor : ∀ t : T, t ∈ Submodule.torsion ℤ T) :
    ∃ N : ℕ, 0 < N ∧ ∀ t : T, N • t = 0 := by
  classical
  obtain ⟨s, hs⟩ := ‹Module.Finite ℤ T›.fg_top
  have hex : ∀ g : s, ∃ n : ℕ, 0 < n ∧ n • g.val = 0 := by
    intro g
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff g.val).mp (htor g.val)
    have hne : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.property
    refine ⟨(a : ℤ).natAbs, Int.natAbs_pos.mpr hne, ?_⟩
    rcases Int.natAbs_eq (a : ℤ) with hpos | hneg
    · have ha' : (a : ℤ) • g.val = 0 := ha
      rw [hpos, natCast_zsmul] at ha'
      exact ha'
    · have ha' : (a : ℤ) • g.val = 0 := ha
      rw [hneg, neg_smul, neg_eq_zero, natCast_zsmul] at ha'
      exact ha'
  choose n hnpos hn0 using hex
  let N : ℕ := ∏ g : s, n g
  have hNpos : 0 < N := Finset.prod_pos fun g _ => hnpos g
  refine ⟨N, hNpos, fun t => ?_⟩
  have hmem : t ∈ Submodule.span ℤ (s : Set T) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · intro g hg
    let gs : s := ⟨g, hg⟩
    have hdvd : n gs ∣ N := Finset.dvd_prod_of_mem n (Finset.mem_univ gs)
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, mul_comm, mul_nsmul', hn0 gs, smul_zero]
  · exact smul_zero N
  · intro x y _ _ hx hy
    rw [smul_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [← natCast_zsmul, smul_comm, natCast_zsmul, hx, smul_zero]

/-- In `ℤ_[2] ⊗[ℤ] T` for a finitely generated torsion `ℤ`-module `T`, some
power of `2` annihilates the entire module. -/
theorem exists_two_pow_annihilates_torsion {T : Type} [AddCommGroup T] [Module.Finite ℤ T]
    (htor : ∀ t : T, t ∈ Submodule.torsion ℤ T) :
    ∃ e : ℕ, ∀ x : ℤ_[2] ⊗[ℤ] T, ((2 : ℤ_[2]) ^ e) • x = 0 := by
  obtain ⟨N, hNpos, hN⟩ := exists_pos_exponent_of_torsion htor
  let e := N.factorization 2
  let m := N / 2 ^ e
  have hdvd : 2 ^ e ∣ N := Nat.ordProj_dvd N 2
  have hNm : 2 ^ e * m = N := Nat.mul_div_cancel' hdvd
  have hodd : Odd m := by
    rw [Nat.odd_iff]
    by_contra h
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2e1 : 2 ^ (e + 1) ∣ N := by
      obtain ⟨k, hk⟩ := h2m
      refine ⟨k, ?_⟩
      rw [← hNm, hk, pow_succ]
      ring
    have hle : e + 1 ≤ e := (Nat.prime_two.pow_dvd_iff_le_factorization hNpos.ne').mp h2e1
    omega
  obtain ⟨u, hu⟩ := odd_natCast_isUnit hodd
  refine ⟨e, fun x => ?_⟩
  have hNx : (N : ℤ_[2]) • x = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul z t =>
      have h1 : (N : ℤ_[2]) • (z ⊗ₜ[ℤ] t) = (z ⊗ₜ[ℤ] (N • t)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, ← nsmul_eq_mul, ← natCast_zsmul,
          TensorProduct.smul_tmul, natCast_zsmul]
      rw [h1, hN t, TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  have hsplit : ((u : ℤ_[2]) * (2 : ℤ_[2]) ^ e) • x = 0 := by
    have hcast : (u : ℤ_[2]) * (2 : ℤ_[2]) ^ e = (N : ℤ_[2]) := by
      rw [hu, mul_comm]
      have h2 : (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by simp
      rw [h2, ← Nat.cast_pow, ← Nat.cast_mul, hNm]
    rw [hcast]
    exact hNx
  have hcancel := congrArg (fun v => ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • v) hsplit
  simpa only [smul_smul, ← mul_assoc, Units.inv_mul, one_mul, smul_zero] using hcancel

/-- An element of `ℤ_[2] ⊗[ℤ] L` (for any finitely generated abelian group `L`,
allowing arbitrary finite 2-torsion) divisible by every power of `2` is zero. -/
theorem fg_two_adic_separated {L : Type} [AddCommGroup L] [Module.Finite ℤ L]
    (x : ℤ_[2] ⊗[ℤ] L) (hdiv : ∀ a : ℕ, ∃ y : ℤ_[2] ⊗[ℤ] L, x = ((2 : ℤ_[2]) ^ a) • y) :
    x = 0 := by
  classical
  let T := Submodule.torsion ℤ L
  let F := L ⧸ T
  have : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  have : Module.Finite ℤ F := Module.Finite.quotient ℤ T
  let b := Module.Free.chooseBasis ℤ F
  choose lift hlift using fun i => Submodule.Quotient.mk_surjective T (b i)
  let sec : F →ₗ[ℤ] L := b.constr ℤ lift
  have hsec : T.mkQ.comp sec = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, sec, Module.Basis.constr_basis]
    exact hlift i
  let projT : L →ₗ[ℤ] T :=
    { toFun := fun v => ⟨v - sec (T.mkQ v), by
        rw [← Submodule.Quotient.mk_eq_zero T]
        change T.mkQ (v - sec (T.mkQ v)) = 0
        rw [map_sub]
        have h := LinearMap.congr_fun hsec (T.mkQ v)
        simpa only [LinearMap.comp_apply, LinearMap.id_apply, sub_self] using congrArg (T.mkQ v - ·) h⟩
      map_add' := fun u v => by
        apply Subtype.ext
        show (u + v) - sec (T.mkQ (u + v)) = (u - sec (T.mkQ u)) + (v - sec (T.mkQ v))
        rw [map_add, map_add]
        abel
      map_smul' := fun r v => by
        apply Subtype.ext
        show r • v - sec (T.mkQ (r • v)) = r • (v - sec (T.mkQ v))
        rw [map_smul, map_smul, smul_sub] }
  have hdecomp : T.subtype.comp projT + sec.comp T.mkQ = LinearMap.id := by
    ext v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.id_apply, projT, LinearMap.coe_mk, AddHom.coe_mk, sub_add_cancel]
  have : Module.Finite ℤ T := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian T)
  have hTtor : ∀ t : T, t ∈ Submodule.torsion ℤ T := by
    intro t
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff t.val).mp t.property
    exact (Submodule.mem_torsion_iff t).mpr ⟨a, Subtype.ext ha⟩
  obtain ⟨e, he⟩ := exists_two_pow_annihilates_torsion hTtor
  have hprojT : LinearMap.baseChange ℤ_[2] projT x = 0 := by
    obtain ⟨y, hy⟩ := hdiv e
    rw [hy, map_smul, he]
  have hprojF : LinearMap.baseChange ℤ_[2] T.mkQ x = 0 := by
    let bc := b.baseChange ℤ_[2]
    rw [← bc.sum_repr (LinearMap.baseChange ℤ_[2] T.mkQ x)]
    apply Finset.sum_eq_zero
    intro i _
    have hcoord : bc.repr (LinearMap.baseChange ℤ_[2] T.mkQ x) i = 0 := by
      apply PadicInt.ext_of_toZModPow.mp
      intro a
      obtain ⟨y, hy⟩ := hdiv a
      rw [hy, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, map_pow,
        map_ofNat, map_zero]
      have h2a : (2 : ZMod (2 ^ a)) ^ a = 0 := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ a)
      rw [h2a, zero_mul]
    rw [hcoord, zero_smul]
  have hsum := LinearMap.congr_fun
    (show LinearMap.baseChange ℤ_[2] (T.subtype.comp projT + sec.comp T.mkQ) = LinearMap.id by
      rw [hdecomp]; exact LinearMap.baseChange_id) x
  rw [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hsum
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    hprojT, hprojF, map_zero, add_zero] using hsum.symm

/-! ## Injectivity of the integral inverse-limit map `ℤ_[2] ⊗[ℤ] L → InvLimit T` -/

/-- Canonical `ℤ_[2]`-linear map `ℤ_[2] ⊗[ℤ] L → InvLimit T` induced by
compatible additive maps `f : ∀ a, L →+ T.H a`. -/
def limitMap {L : Type} [AddCommGroup L] {T : TorsionTower}
    (f : ∀ a, L →+ T.H a) (hcompat : ∀ a x, T.step a (f (a + 1) x) = f a x) :
    ℤ_[2] ⊗[ℤ] L →ₗ[ℤ_[2]] InvLimit T :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun z =>
        { toFun := fun l => z • (⟨fun a => f a l, fun a => hcompat a l⟩ : InvLimit T)
          map_add' := fun l₁ l₂ => by
            rw [← smul_add]
            congr 1
            exact InvLimit.ext fun a => (f a).map_add l₁ l₂
          map_smul' := fun n l => by
            change z • (⟨fun a => f a (n • l), _⟩ : InvLimit T) =
              n • (z • (⟨fun a => f a l, _⟩ : InvLimit T))
            rw [smul_comm]
            congr 1
            exact InvLimit.ext fun a => map_zsmul (f a) n l }
      map_add' := fun z₁ z₂ => by
        ext l
        exact add_smul z₁ z₂ _
      map_smul' := fun r z => by
        ext l
        exact mul_smul r z _ }

/-- Value of `limitMap` on a pure tensor `z ⊗ₜ l` at level `a`. -/
theorem limitMap_tmul_val {L : Type} [AddCommGroup L] {T : TorsionTower}
    (f : ∀ a, L →+ T.H a) (hcompat : ∀ a x, T.step a (f (a + 1) x) = f a x)
    (z : ℤ_[2]) (l : L) (a : ℕ) :
    (limitMap f hcompat (z ⊗ₜ[ℤ] l)).val a =
      (PadicInt.toZModPow a z).val • f a l :=
  rfl

/-- Any element of `R ⊗[ℤ] M` is a finite sum of pure tensors. -/
theorem exists_fin_sum_tmul {R M : Type} [CommRing R] [AddCommGroup M] (x : R ⊗[ℤ] M) :
    ∃ (n : ℕ) (z : Fin n → R) (l : Fin n → M), x = ∑ i, z i ⊗ₜ[ℤ] l i := by
  induction x using TensorProduct.inductionOn with
  | tmul r m => exact ⟨1, fun _ => r, fun _ => m, by simp⟩
  | add x y hx hy =>
    obtain ⟨n₁, z₁, l₁, rfl⟩ := hx
    obtain ⟨n₂, z₂, l₂, rfl⟩ := hy
    refine ⟨n₁ + n₂, Fin.append z₁ z₂, Fin.append l₁ l₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [Fin.append_left, Fin.append_right]

/-- For every finitely generated abelian group `L` (allowing arbitrary finite
torsion), compatible additive maps `f a : L →+ T.H a` with `ker (f a) ≤ 2^a • L`
induce an injective `ℤ_[2]`-linear map `ℤ_[2] ⊗[ℤ] L ↪ InvLimit T`. -/
theorem fg_mod_two_pow_limit_injective {L : Type} [AddCommGroup L] [Module.Finite ℤ L]
    {T : TorsionTower} (f : ∀ a, L →+ T.H a)
    (hcompat : ∀ a x, T.step a (f (a + 1) x) = f a x)
    (hinj : ∀ a, 0 < a → ∀ l : L, f a l = 0 → ∃ y : L, l = ((2 : ℤ) ^ a) • y) :
    Function.Injective (limitMap f hcompat) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, z, l, rfl⟩ := exists_fin_sum_tmul x
  apply fg_two_adic_separated
  intro a
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨∑ i, z i ⊗ₜ[ℤ] l i, by simp⟩
  have hval : f a (∑ i, (PadicInt.toZModPow a (z i)).val • l i) = 0 := by
    rw [map_sum]
    have h0 := congrArg (fun v : InvLimit T => v.val a) hx
    rw [map_sum] at h0
    have hsum : (∑ i, limitMap f hcompat (z i ⊗ₜ[ℤ] l i)).val a =
        ∑ i, (PadicInt.toZModPow a (z i)).val • f a (l i) := by
      have hproj := map_sum (InvLimit.proj (T := T) a)
        (fun i => limitMap f hcompat (z i ⊗ₜ[ℤ] l i)) Finset.univ
      simpa only [InvLimit.proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        limitMap_tmul_val] using hproj
    rw [hsum] at h0
    change ∑ i, (PadicInt.toZModPow a (z i)).val • f a (l i) = 0 at h0
    simpa only [map_nsmul] using h0
  obtain ⟨y, hy⟩ := hinj a ha _ hval
  have hw : ∀ i, ∃ w : ℤ_[2],
      z i - ((PadicInt.toZModPow a (z i)).val : ℤ_[2]) = (2 : ℤ_[2]) ^ a * w := by
    intro i
    have hker : z i - ((PadicInt.toZModPow a (z i)).val : ℤ_[2]) ∈
        RingHom.ker (PadicInt.toZModPow a) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
    rcases hker with ⟨w, hw⟩
    exact ⟨w, by simpa only [Nat.cast_ofNat] using hw⟩
  choose w hw using hw
  refine ⟨(1 : ℤ_[2]) ⊗ₜ[ℤ] y + ∑ i, w i ⊗ₜ[ℤ] l i, ?_⟩
  have hdecomp : ∑ i, z i ⊗ₜ[ℤ] l i =
      (1 : ℤ_[2]) ⊗ₜ[ℤ] (∑ i, (PadicInt.toZModPow a (z i)).val • l i) +
        ∑ i, ((2 : ℤ_[2]) ^ a * w i) ⊗ₜ[ℤ] l i := by
    rw [TensorProduct.tmul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hw i, TensorProduct.sub_tmul]
    have hnat : (1 : ℤ_[2]) ⊗ₜ[ℤ] ((PadicInt.toZModPow a (z i)).val • l i) =
        ((PadicInt.toZModPow a (z i)).val : ℤ_[2]) ⊗ₜ[ℤ] l i := by
      rw [← natCast_zsmul, ← TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast, mul_one]
    rw [hnat, add_sub_cancel]
  rw [hdecomp, hy, smul_add, Finset.smul_sum]
  congr 1
  · rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      zsmul_eq_mul, mul_one, mul_one, Int.cast_pow, Int.cast_ofNat]

/-! ## Bounded denominators and inverting `2` -/

/-- Bounded-denominator cochain localization: if a `ℤ_[2]`-cocycle becomes a
coboundary after inverting `2` (via a `ℚ_[2]`-cochain with a uniform `2^k`
denominator), then `2^(m + k)` times the cocycle is already a `ℤ_[2]`-coboundary. -/
theorem cochain_two_torsion_kernel {C0 C1 : Type} [AddCommGroup C0] [AddCommGroup C1]
    [Module ℤ_[2] C0] [Module ℤ_[2] C1]
    {C0Q C1Q : Type} [AddCommGroup C0Q] [AddCommGroup C1Q]
    [Module ℚ_[2] C0Q] [Module ℚ_[2] C1Q]
    [Module ℤ_[2] C0Q]
    [Module ℤ_[2] C1Q] [IsScalarTower ℤ_[2] ℚ_[2] C1Q]
    (d : C0 →ₗ[ℤ_[2]] C1) (dQ : C0Q →ₗ[ℚ_[2]] C1Q)
    (i0 : C0 →ₗ[ℤ_[2]] C0Q) (i1 : C1 →ₗ[ℤ_[2]] C1Q)
    (hcomm : ∀ u, dQ (i0 u) = i1 (d u))
    (hbd : ∀ v : C0Q, ∃ (k : ℕ) (u : C0), i0 u = ((2 : ℚ_[2]) ^ k) • v)
    (hker1 : ∀ x : C1, i1 x = 0 → ∃ m : ℕ, ((2 : ℤ_[2]) ^ m) • x = 0)
    (z : C1) (v : C0Q) (hv : i1 z = dQ v) :
    ∃ k : ℕ, ((2 : ℤ_[2]) ^ k) • (LinearMap.range d).mkQ z = 0 := by
  obtain ⟨k, u, hu⟩ := hbd v
  have hdiff : i1 (((2 : ℤ_[2]) ^ k) • z - d u) = 0 := by
    rw [map_sub, map_smul, ← hcomm u, hu, map_smul, ← hv]
    have hsm : ((2 : ℤ_[2]) ^ k) • i1 z = ((2 : ℚ_[2]) ^ k) • i1 z := by
      rw [← algebraMap_smul ℚ_[2], map_pow, map_ofNat]
    rw [hsm, sub_self]
  obtain ⟨m, hm⟩ := hker1 _ hdiff
  refine ⟨m + k, ?_⟩
  rw [← map_smul]
  change Submodule.Quotient.mk (((2 : ℤ_[2]) ^ (m + k)) • z) = 0
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  refine ⟨((2 : ℤ_[2]) ^ m) • u, ?_⟩
  rw [map_smul, pow_add, mul_smul]
  rw [smul_sub, sub_eq_zero] at hm
  exact hm.symm

/-- Inclusion of integral tensors `ℤ_[2] ⊗[ℤ] L → ℚ_[2] ⊗[ℤ] L` as a
`ℤ_[2]`-linear map. -/
def integralToRationalTensor (L : Type) [AddCommGroup L] :
    ℤ_[2] ⊗[ℤ] L →ₗ[ℤ_[2]] ℚ_[2] ⊗[ℤ] L :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun z =>
        { toFun := fun l => (z : ℚ_[2]) ⊗ₜ[ℤ] l
          map_add' := fun l₁ l₂ => TensorProduct.tmul_add _ _ _
          map_smul' := fun n l => by
            change (z : ℚ_[2]) ⊗ₜ[ℤ] (n • l) = n • ((z : ℚ_[2]) ⊗ₜ[ℤ] l)
            rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul'] }
      map_add' := fun z₁ z₂ => by
        ext l
        change ((z₁ + z₂ : ℤ_[2]) : ℚ_[2]) ⊗ₜ[ℤ] l =
          (z₁ : ℚ_[2]) ⊗ₜ[ℤ] l + (z₂ : ℚ_[2]) ⊗ₜ[ℤ] l
        rw [PadicInt.coe_add, TensorProduct.add_tmul]
      map_smul' := fun r z => by
        ext l
        change ((r * z : ℤ_[2]) : ℚ_[2]) ⊗ₜ[ℤ] l = r • ((z : ℚ_[2]) ⊗ₜ[ℤ] l)
        rw [PadicInt.coe_mul]
        change ((r : ℚ_[2]) * (z : ℚ_[2])) ⊗ₜ[ℤ] l = (r : ℚ_[2]) • ((z : ℚ_[2]) ⊗ₜ[ℤ] l)
        rw [TensorProduct.smul_tmul', smul_eq_mul] }

/-- Evaluation of `integralToRationalTensor` on a pure tensor `z ⊗ₜ l`. -/
theorem integralToRationalTensor_tmul {L : Type} [AddCommGroup L] (z : ℤ_[2]) (l : L) :
    integralToRationalTensor L (z ⊗ₜ[ℤ] l) = (z : ℚ_[2]) ⊗ₜ[ℤ] l :=
  rfl

/-- Any finite sum of pure tensors in `ℚ_[2] ⊗[ℤ] L` has a uniform `2^m`
denominator lifting it to `ℤ_[2] ⊗[ℤ] L`. -/
theorem clear_tensor_dyadic {L : Type} [AddCommGroup L] (u : ℚ_[2] ⊗[ℤ] L) :
    ∃ (m : ℕ) (t : ℤ_[2] ⊗[ℤ] L),
      ((2 : ℚ_[2]) ^ m) • u = integralToRationalTensor L t := by
  obtain ⟨n, c, l, rfl⟩ := exists_fin_sum_tmul u
  obtain ⟨m, d, hd⟩ := Character.clear_all c
  refine ⟨m, ∑ i, d i ⊗ₜ[ℤ] l i, ?_⟩
  rw [Finset.smul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [TensorProduct.smul_tmul', smul_eq_mul, integralToRationalTensor_tmul, hd i]

/-- Natural `ℚ_[2]`-linear map `ℚ_[2] ⊗[ℤ] L →ₗ[ℚ_[2]] V` induced by a
`ℤ_[2]`-linear map `φ : ℤ_[2] ⊗[ℤ] L →ₗ[ℤ_[2]] V` into a `ℚ_[2]`-vector space `V`. -/
def rationalizeMap {L V : Type} [AddCommGroup L] [AddCommGroup V]
    [Module ℚ_[2] V] [Module ℤ_[2] V]
    (φ : ℤ_[2] ⊗[ℤ] L →ₗ[ℤ_[2]] V) : ℚ_[2] ⊗[ℤ] L →ₗ[ℚ_[2]] V :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q =>
        { toFun := fun l => q • φ ((1 : ℤ_[2]) ⊗ₜ[ℤ] l)
          map_add' := fun l₁ l₂ => by rw [TensorProduct.tmul_add, map_add, smul_add]
          map_smul' := fun n l => by
            change q • φ ((1 : ℤ_[2]) ⊗ₜ[ℤ] (n • l)) = n • (q • φ ((1 : ℤ_[2]) ⊗ₜ[ℤ] l))
            have h1 : (1 : ℤ_[2]) ⊗ₜ[ℤ] (n • l) = (n : ℤ_[2]) • ((1 : ℤ_[2]) ⊗ₜ[ℤ] l) := by
              rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, zsmul_eq_mul]
            rw [h1, map_smul, Int.cast_smul_eq_zsmul ℤ_[2], smul_comm] }
      map_add' := fun q₁ q₂ => by ext l; exact add_smul q₁ q₂ _
      map_smul' := fun r q => by ext l; exact mul_smul r q _ }

/-- `rationalizeMap φ` agrees with `φ` on the image of `ℤ_[2] ⊗[ℤ] L`. -/
theorem rationalizeMap_comp_integral {L V : Type} [AddCommGroup L] [AddCommGroup V]
    [Module ℚ_[2] V] [Module ℤ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V]
    (φ : ℤ_[2] ⊗[ℤ] L →ₗ[ℤ_[2]] V) (t : ℤ_[2] ⊗[ℤ] L) :
    rationalizeMap φ (integralToRationalTensor L t) = φ t := by
  induction t using TensorProduct.inductionOn with
  | tmul z l =>
    rw [integralToRationalTensor_tmul]
    change (z : ℚ_[2]) • φ ((1 : ℤ_[2]) ⊗ₜ[ℤ] l) = φ (z ⊗ₜ[ℤ] l)
    have hsm : (z : ℚ_[2]) • φ ((1 : ℤ_[2]) ⊗ₜ[ℤ] l) = z • φ ((1 : ℤ_[2]) ⊗ₜ[ℤ] l) :=
      algebraMap_smul ℚ_[2] z _
    rw [hsm, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Inverting `2` preserves injectivity for finitely generated `L`: if `limitMap`
embeds `ℤ_[2] ⊗[ℤ] L` into `InvLimit T` and `ι : InvLimit T → V` has
`2`-power torsion kernel, then `ℚ_[2] ⊗[ℤ] L → V` is injective. -/
theorem fg_dyadic_rational_injective {L V : Type} [AddCommGroup L] [Module.Finite ℤ L]
    [AddCommGroup V] [Module ℚ_[2] V] [Module ℤ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V]
    {T : TorsionTower} (f : ∀ a, L →+ T.H a)
    (hcompat : ∀ a x, T.step a (f (a + 1) x) = f a x)
    (hinj : ∀ a, 0 < a → ∀ l : L, f a l = 0 → ∃ y : L, l = ((2 : ℤ) ^ a) • y)
    (ι : InvLimit T →ₗ[ℤ_[2]] V)
    (hker : ∀ x : InvLimit T, ι x = 0 → ∃ k : ℕ, ((2 : ℤ_[2]) ^ k) • x = 0) :
    Function.Injective (rationalizeMap (ι.comp (limitMap f hcompat))) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨m, t, ht⟩ := clear_tensor_dyadic u
  have hφ : ι (limitMap f hcompat t) = 0 := by
    have h1 := congrArg (rationalizeMap (ι.comp (limitMap f hcompat))) ht
    rw [map_smul, hu, smul_zero, rationalizeMap_comp_integral] at h1
    exact h1.symm
  obtain ⟨k, hk⟩ := hker _ hφ
  have ht0 : ((2 : ℤ_[2]) ^ k) • t = 0 := by
    apply fg_mod_two_pow_limit_injective f hcompat hinj
    rw [map_smul, map_zero]
    exact hk
  have hu0 : ((2 : ℚ_[2]) ^ (k + m)) • u = 0 := by
    rw [pow_add, mul_smul, ht]
    have hsm : ((2 : ℚ_[2]) ^ k) • integralToRationalTensor L t =
        integralToRationalTensor L (((2 : ℤ_[2]) ^ k) • t) := by
      rw [map_smul]
      have h2 : ((2 : ℤ_[2]) ^ k : ℤ_[2]) = ((2 : ℤ_[2]) ^ k) := rfl
      have halg : ((2 : ℤ_[2]) ^ k) • integralToRationalTensor L t =
          (((2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2]) • integralToRationalTensor L t :=
        (algebraMap_smul ℚ_[2] ((2 : ℤ_[2]) ^ k) (integralToRationalTensor L t)).symm
      rw [halg, PadicInt.coe_pow]
      have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
        simpa only [Nat.cast_ofNat] using (PadicInt.coe_natCast (p := 2) 2)
      rw [h2c]
    rw [hsm, ht0, map_zero]
  exact (smul_eq_zero.mp hu0).resolve_left (pow_ne_zero (k + m) (by norm_num))

/-! ## Global injectivity on `ℚ_[2] ⊗[ℚ] (ℚ ⊗[ℤ] M)` (eq. (3.4) for all `r ≥ 1`) -/

/-- Canonical `ℚ_[2]`-linear realization map on `ℚ_[2] ⊗[ℚ] (ℚ ⊗[ℤ] M)`
induced by the integral inverse-limit comparison `ι ∘ limitMap`. -/
def globalRealization {M V : Type} [AddCommGroup M] [AddCommGroup V]
    [Module ℚ_[2] V] [Module ℤ_[2] V]
    {T : TorsionTower} (red : ∀ a, M →+ T.H a)
    (hcompat : ∀ a x, T.step a (red (a + 1) x) = red a x)
    (ι : InvLimit T →ₗ[ℤ_[2]] V) :
    ℚ_[2] ⊗[ℚ] (ℚ ⊗[ℤ] M) →ₗ[ℚ_[2]] V :=
  (rationalizeMap (ι.comp (limitMap red hcompat))).comp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℚ_[2] ℚ_[2] M).toLinearMap

/-- Global injectivity of (3.4): if every finite subset of `M` lies in a
finitely generated `2`-saturated subgroup `L ≤ M` (covering both `r ≥ 2` with
`L = M` and `r = 1` with `S`-unit groups in `Kˣ`), then the dyadic realization
`ℚ_[2] ⊗[ℚ] (ℚ ⊗[ℤ] M) → V` is injective on the entire space. -/
theorem directed_dyadic_rational_injective {M V : Type} [AddCommGroup M]
    [AddCommGroup V] [Module ℚ_[2] V] [Module ℤ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V]
    {T : TorsionTower} (red : ∀ a, M →+ T.H a)
    (hcompat : ∀ a x, T.step a (red (a + 1) x) = red a x)
    (hinj : ∀ a, 0 < a → ∀ x : M, red a x = 0 → ∃ y : M, x = ((2 : ℤ) ^ a) • y)
    (hcov : ∀ s : Finset M, ∃ L : AddSubgroup M,
      Module.Finite ℤ L ∧ TwoSaturated L ∧ ∀ m ∈ s, m ∈ L)
    (ι : InvLimit T →ₗ[ℤ_[2]] V)
    (hker : ∀ x : InvLimit T, ι x = 0 → ∃ k : ℕ, ((2 : ℤ_[2]) ^ k) • x = 0) :
    Function.Injective (globalRealization red hcompat ι) := by
  classical
  change Function.Injective ((rationalizeMap (ι.comp (limitMap red hcompat))).comp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℚ_[2] ℚ_[2] M).toLinearMap)
  apply Function.Injective.comp _
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℚ_[2] ℚ_[2] M).injective
  change Function.Injective (rationalizeMap (ι.comp (limitMap red hcompat)))
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨n, c, m, rfl⟩ := exists_fin_sum_tmul u
  obtain ⟨L, hfg, hsat, hmem⟩ := hcov (Finset.image m Finset.univ)
  have : Module.Finite ℤ L := hfg
  let inc : L →ₗ[ℤ] M := L.toIntSubmodule.subtype
  let fL : ∀ a, L →+ T.H a := fun a => (red a).comp L.subtype
  have hfLcompat : ∀ a x, T.step a (fL (a + 1) x) = fL a x := fun a x => hcompat a x.val
  have hfLinj : ∀ a, 0 < a → ∀ x : L, fL a x = 0 → ∃ y : L, x = ((2 : ℤ) ^ a) • y :=
    fun a ha => sat_mod_two_pow_injective L hsat a (red a) (hinj a ha)
  let pushL : ℚ_[2] ⊗[ℤ] L →ₗ[ℚ_[2]] ℚ_[2] ⊗[ℤ] M := LinearMap.baseChange ℚ_[2] inc
  let uL : ℚ_[2] ⊗[ℤ] L :=
    ∑ i, c i ⊗ₜ[ℤ] ⟨m i, hmem (m i) (Finset.mem_image_of_mem m (Finset.mem_univ i))⟩
  have hpush : pushL uL = ∑ i, c i ⊗ₜ[ℤ] m i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact LinearMap.baseChange_tmul inc (c i) _
  have hval : rationalizeMap (ι.comp (limitMap fL hfLcompat)) uL = 0 := by
    have hcomm : ∀ x : ℚ_[2] ⊗[ℤ] L,
        rationalizeMap (ι.comp (limitMap fL hfLcompat)) x =
        rationalizeMap (ι.comp (limitMap red hcompat)) (pushL x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul q l =>
        rw [show pushL (q ⊗ₜ[ℤ] l) = q ⊗ₜ[ℤ] (inc l) from LinearMap.baseChange_tmul inc q l]
        rfl
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    rw [hcomm, hpush]
    exact hu
  have huL0 : uL = 0 :=
    (injective_iff_map_eq_zero _).mp
      (fg_dyadic_rational_injective fL hfLcompat hfLinj ι hker) uL hval
  rw [← hpush, huL0, map_zero]

/-! ## Corollaries for §§2.4 and 3.3 -/

/-- Under any injective `ℚ_[2]`-linear map `Φ : ℚ_[2] ⊗[ℚ] E → V`, rationally
independent classes in `E` remain `ℚ_[2]`-linearly independent in `V`. -/
theorem dyadic_linearIndependent_of_rat {E V ι : Type}
    [AddCommGroup E] [Module ℚ E] [AddCommGroup V] [Module ℚ_[2] V]
    (Φ : ℚ_[2] ⊗[ℚ] E →ₗ[ℚ_[2]] V) (hΦ : Function.Injective Φ)
    {x : ι → E} (hx : LinearIndependent ℚ x) :
    LinearIndependent ℚ_[2] (fun i => Φ ((1 : ℚ_[2]) ⊗ₜ[ℚ] x i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h0 : ∑ j ∈ s, c j ⊗ₜ[ℚ] x j = 0 := by
    apply hΦ
    rw [map_zero, map_sum]
    have hsm : ∀ j, Φ (c j ⊗ₜ[ℚ] x j) = c j • Φ ((1 : ℚ_[2]) ⊗ₜ[ℚ] x j) := fun j => by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simpa only [hsm] using hc
  let xs : s → E := fun j => x j.val
  let target : s → ℚ := fun j => if j.val = i then 1 else 0
  obtain ⟨f, hf⟩ := Character.extend_coordinate xs target (fun q hq => by
    have hlin : ∑ j ∈ s, (if hj : j ∈ s then q ⟨j, hj⟩ else 0) • x j = 0 := by
      rw [← Finset.sum_coe_sort s (fun j => (if hj : j ∈ s then q ⟨j, hj⟩ else 0) • x j)]
      rw [← hq]
      apply Finset.sum_congr rfl
      intro j _
      simp [j.property, xs]
    have hq0 : ∀ j : s, q j = 0 := fun j => by
      have hz := linearIndependent_iff'.mp hx s (fun k => if hk : k ∈ s then q ⟨k, hk⟩ else 0)
        hlin j.val j.property
      simpa only [j.property, dite_true] using hz
    apply Finset.sum_eq_zero
    intro j _
    rw [hq0 j, zero_mul])
  have hproj := congrArg (LinearMap.baseChange ℚ_[2] f) h0
  rw [map_zero, map_sum] at hproj
  have hterm : ∑ j ∈ s, LinearMap.baseChange ℚ_[2] f (c j ⊗ₜ[ℚ] x j) =
      c i ⊗ₜ[ℚ] (1 : ℚ) := by
    rw [Finset.sum_eq_single i]
    · rw [LinearMap.baseChange_tmul]
      have hfi : f (x i) = 1 := by
        simpa only [xs, target, ↓reduceIte] using hf ⟨i, hi⟩
      rw [hfi]
    · intro j hj hji
      rw [LinearMap.baseChange_tmul]
      have hfj : f (x j) = 0 := by
        simpa only [xs, target, hji, ↓reduceIte] using hf ⟨j, hj⟩
      rw [hfj, TensorProduct.tmul_zero]
    · intro hni
      exact (hni hi).elim
  rw [hterm] at hproj
  have hmul := congrArg (TensorProduct.rid ℚ ℚ_[2]) hproj
  simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using hmul

/-- Section 2.4 nonsplitting criterion: if a `2`-dimensional upper-triangular
representation has nontrivial Tate character (`t(g)^s ≠ 1` for some `g`) and its
cocycle `b` is not a coboundary (`¬ ∃ u, ∀ g, b g = u * (1 - t g ^ s)`), then
every equivariant row `(x, y)` into `ℚ_[2]` vanishes (`Hom_Γ(U_{s,2}, ℚ₂) = 0`). -/
theorem odd_nonsplit_of_dyadic_injection {G : Type} [Group G]
    (t : G →* ℚ_[2]) (s : ℕ) (b : G → ℚ_[2])
    (hchar : ∃ g : G, t g ^ s ≠ 1)
    (hnoncob : ¬ ∃ u : ℚ_[2], ∀ g : G, b g = u * (1 - t g ^ s))
    (x y : ℚ_[2])
    (heq : ∀ g : G, x * 1 = x ∧ x * b g + y * t g ^ s = y) :
    x = 0 ∧ y = 0 := by
  have hx : x = 0 := by
    by_contra hx0
    apply hnoncob
    refine ⟨y / x, fun g => ?_⟩
    have hg := (heq g).2
    have hmul : x * b g = y * (1 - t g ^ s) := by linear_combination hg
    calc
      b g = (x * b g) / x := by rw [mul_div_cancel_left₀ _ hx0]
      _ = (y * (1 - t g ^ s)) / x := by rw [hmul]
      _ = (y / x) * (1 - t g ^ s) := by ring
  refine ⟨hx, ?_⟩
  obtain ⟨g, hg⟩ := hchar
  have hgy := (heq g).2
  rw [hx, zero_mul, zero_add] at hgy
  have hfac : y * (t g ^ s - 1) = 0 := by linear_combination hgy
  exact (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hg)

end OddZeta.V3.DyadicInjection

#lint+ docBlameThm
