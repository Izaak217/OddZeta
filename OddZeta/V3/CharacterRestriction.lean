module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterKummer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Change of the Galois group in a finite comparison · v3.0.0

Finite reductions restrict to smaller subgroups. This does not assert
injectivity after restriction modulo a power of two. For the dyadic
readers one can instead use the original integral comparison and then
restrict in characteristic zero. This works even for a nonnormal subgroup.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open IntegralExtension

variable {H J : Subgroup Gamma}

/-- Restriction of cochains modulo boundaries, in the integral convention. -/
def restrictClasses (h : J ≤ H) (w a : ℕ) :
    Classes H w a →ₗ[ZMod (2 ^ a)] Classes J w a :=
  let f : (H → ZMod (2 ^ a)) →ₗ[ZMod (2 ^ a)] (J → ZMod (2 ^ a)) :=
    { toFun := fun u => u ∘ Subgroup.inclusion h
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (boundary H w a).range.mapQ (boundary J w a).range f (by
    rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩)

/-- Finite reduction commutes with change of the field of definition. -/
theorem restrict_reduced (h : J ≤ H) (w a : ℕ) (z : H → ℤ_[2]) :
    restrictClasses h w a (reduced H w a z) = reduced J w a (z ∘ Subgroup.inclusion h) :=
  rfl

/-- Kummer classes of equal elements of two sources agree under restriction.
The source in the larger field may have additional roots. -/
theorem Kummer.Source.restrict_red {B C : Type} [AddCommGroup B] [AddCommGroup C]
    (h : J ≤ H) (S : Kummer.Source H B) (T : Kummer.Source J C)
    {x : B} {y : C} (he : S.val x = T.val y) (a : ℕ) :
    restrictClasses h 1 a (S.red a x) = T.red a y := by
  obtain ⟨z, hz⟩ := S.exists_rep x a
  rw [S.compatible hz, restrict_reduced]
  obtain ⟨r, hr, hg⟩ := hz
  exact (T.compatible ⟨r, hr.trans he, fun g => hg (Subgroup.inclusion h g)⟩).symm

/-- Cohomological entries with the convention used by the marked action. -/
def entries (H : Subgroup Gamma) (w : ℕ) : Submodule ℚ_[2] (H → ℚ_[2]) where
  carrier := {b | ∀ g h, b (g * h) = b h + b g * tate h.val ^ w}
  zero_mem' := by simp
  add_mem' := by
    intro b c hb hc g l
    simp only [Pi.add_apply, hb g l, hc g l]
    ring
  smul_mem' := by
    intro u b hb g l
    simp only [Pi.smul_apply, smul_eq_mul, hb g l]
    ring

/-- A cohomological entry is determined by restriction to a subgroup
of finite index. For positive weights use the intersection with a conjugate
of that subgroup and an infinite-order Tate element. -/
theorem entries_restrict_zero (h : J ≤ H) (hj : J.index ≠ 0) (w : ℕ)
    (b : H → ℚ_[2]) (hb : b ∈ entries H w)
    (hz : ∀ g : J, b (Subgroup.inclusion h g) = 0) (g : H) : b g = 0 := by
  change ∀ g l : H, b (g * l) = b l + b g * tate l.val ^ w at hb
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · obtain ⟨n, hn, _, hm⟩ := J.exists_pow_mem_of_index_ne_zero hj g.val
    have hp (k : ℕ) : b (g ^ k) = (k : ℚ_[2]) * b g := by
      induction k with
      | zero =>
        rw [pow_zero, Nat.cast_zero, zero_mul]
        exact hz 1
      | succ k ih =>
        rw [pow_succ, hb, pow_zero, ih, Nat.cast_succ]
        ring
    have he : b (g ^ n) = 0 := hz ⟨g.val ^ n, hm⟩
    rw [hp] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  obtain ⟨x, hx⟩ := tate_infinite
  obtain ⟨n, hn, _, hnJ⟩ := J.exists_pow_mem_of_index_ne_zero hj x
  let y : J := ⟨x ^ n, hnJ⟩
  obtain ⟨m, hm, _, hmJ⟩ := J.exists_pow_mem_of_index_ne_zero hj (g.val * y.val * g.val⁻¹)
  let z : J := ⟨_, hmJ⟩
  have he : Subgroup.inclusion h z * g = g * Subgroup.inclusion h (y ^ m) := by
    apply Subtype.ext
    change (g.val * y.val * g.val⁻¹) ^ m * g.val = g.val * y.val ^ m
    rw [conj_pow, inv_mul_cancel_right]
  have ht : tate (Subgroup.inclusion h (y ^ m)).val ^ w ≠ 1 := by
    intro hf
    change tate ((x ^ n) ^ m) ^ w = 1 at hf
    rw [map_pow, map_pow, ← pow_mul, ← pow_mul, ← pow_zero (tate x)] at hf
    exact (show 0 < n * (m * w) by positivity).ne' (hx hf)
  have hr := congrArg b he
  rw [hb, hb, hz, hz, zero_mul, add_zero, zero_add] at hr
  by_contra hn
  exact ht (mul_left_cancel₀ hn (hr.symm.trans (mul_one _).symm))

/-- A linear extension of the inverse on the image of restricted entries.
There is no use of an inverse to reduction modulo two. -/
theorem lift_entries (h : J ≤ H) (hj : J.index ≠ 0) (w : ℕ) :
    ∃ L : (J → ℚ_[2]) →ₗ[ℚ_[2]] (H → ℚ_[2]),
      ∀ b ∈ entries H w, L (b ∘ Subgroup.inclusion h) = b := by
  let F : (entries H w) →ₗ[ℚ_[2]] (J → ℚ_[2]) :=
    { toFun := fun b => b.val ∘ Subgroup.inclusion h
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hk : F.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro b hb
    rw [Submodule.mem_bot]
    exact Subtype.ext (funext (entries_restrict_zero h hj w b.val b.property
      (fun g => congrFun (LinearMap.mem_ker.mp hb) g)))
  obtain ⟨L, hL⟩ := F.exists_leftInverse_of_injective hk
  refine ⟨(entries H w).subtype.comp L, fun b hb => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hL ⟨b, hb⟩)

/-- A split entry in the cohomological convention. -/
theorem split_entry (H : Subgroup Gamma) (w : ℕ) (u : ℚ_[2]) :
    (fun g : H => u - u * tate g.val ^ w) ∈ entries H w := by
  intro g l
  simp only [Subgroup.coe_mul, map_mul, mul_pow]
  ring

/-- A coordinate extracted before restriction remains available on the smaller
Galois group. Each marked lift may change independently by a coboundary. -/
theorem restrict_reader (h : J ≤ H) (hj : J.index ≠ 0) {w : ℕ}
    (E : (H → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2])
    (he : ∀ u, E (fun g => u - u * tate g.val ^ w) = 0) :
    ∃ F : (J → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2],
      (∀ u, F (fun g => u - u * tate g.val ^ w) = 0) ∧
      ∀ b ∈ entries H w, ∀ u, F (fun g => b (Subgroup.inclusion h g) +
        (u - u * tate g.val ^ w)) = E b := by
  obtain ⟨L, hL⟩ := lift_entries h hj w
  let F := E.comp L
  have hf (u : ℚ_[2]) : F (fun g => u - u * tate g.val ^ w) = 0 := by
    change E (L ((fun g : H => u - u * tate g.val ^ w) ∘ Subgroup.inclusion h)) = 0
    rw [hL _ (split_entry H w u), he]
  refine ⟨F, hf, fun b hb u => ?_⟩
  change F (b ∘ Subgroup.inclusion h + (fun g => u - u * tate g.val ^ w)) = _
  rw [map_add, hf, add_zero, show F (b ∘ Subgroup.inclusion h) = E b from
    congrArg E (hL b hb)]

/-- A single integral source and its finite maps can be kept over the
original field while the marked rows are used over a finite extension. -/
theorem IntegralSource.reader_after_restriction {w : ℕ} {I X : Type} [Fintype I]
    {b : I → H → ℚ_[2]} {v : I → X → ℂ} (D : IntegralSource H w b v)
    (hb : ∀ i, b i ∈ entries H w) (h : J ≤ H) (hj : J.index ≠ 0)
    (q : D.B →+ ℤ) (d : I → ℚ_[2]) :
    ∃ F : (J → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2],
      (∀ u, F (fun g => u - u * tate g.val ^ w) = 0) ∧
      ∀ i, F (fun g => b i (Subgroup.inclusion h g) +
        (d i - d i * tate g.val ^ w)) = (q (D.c i) : ℚ_[2]) := by
  obtain ⟨E, he, hv⟩ := D.reader q
  obtain ⟨F, hf, hu⟩ := restrict_reader h hj E he
  exact ⟨F, hf, fun i => (hu _ (hb i) (d i)).trans (hv i)⟩

end OddZeta.V3.Character

#lint+ docBlameThm

