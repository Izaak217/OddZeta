module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterSigns
public import OddZeta.V3.CharacterProjection
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Distribution at the logarithmic boundary · v3.0.0

At weight one we work with the paired real logarithms. The product over
all lifts is computed by the polynomial of the roots of unity. This
argument never rearranges the conditionally convergent Dirichlet series.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open Finset DirichletCharacter Polynomial
open scoped Classical

variable {m k : ℕ} [NeZero m] [NeZero k]

/-- The standard phase of one has the full prescribed order. -/
theorem phase_one (k : ℕ) [NeZero k] : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod k)) k := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one] at hn
    exact (ZMod.natCast_eq_zero_iff n k).mp (Classical.byContradiction fun h => phase_ne h hn)

/-- All the roots of unity at a given level, with no repetitions. -/
theorem phase_roots (k : ℕ) [NeZero k] :
    univ.image (ZMod.stdAddChar (N := k)) = nthRootsFinset k (1 : ℂ) := by
  classical
  have hh (a : ZMod k) : ZMod.stdAddChar a ^ k = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hp := phase_one k
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact (mem_nthRootsFinset (NeZero.pos k) _).mpr (hh a)
  · rw [hp.card_nthRootsFinset, card_image_of_injective _ ZMod.injective_stdAddChar,
      card_univ, ZMod.card]

/-- Product formula for the complementary arguments in one fiber. -/
theorem complement_prod (k : ℕ) [NeZero k] {z : ℂ} (hz : z ≠ 0) :
    ∏ b : ZMod k, (1 - z * ZMod.stdAddChar b) = 1 - z ^ k := by
  classical
  have hp := phase_one k
  have hh := X_pow_sub_one_eq_prod (NeZero.pos k) hp
  rw [← phase_roots, prod_image ZMod.injective_stdAddChar.injOn] at hh
  have he := congrArg (Polynomial.eval z⁻¹) hh
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at he
  have hf (b : ZMod k) : 1 - z * ZMod.stdAddChar b = z * (z⁻¹ - ZMod.stdAddChar b) := by
    rw [mul_sub, mul_inv_cancel₀ hz]
  simp_rw [hf, prod_mul_distrib, prod_const, card_univ, ZMod.card, ← he,
    mul_sub, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]

/-- The two normalized logarithms at an opposite pair have an exact
distribution law over the fiber of every nonzero residue. -/
theorem projected_sum (k : ℕ) [NeZero k] {a : ZMod m} (ha : a ≠ 0) :
    ∑ b : ZMod k, projected 1 (lift (a, b)) = projected 1 a := by
  have hl (b : ZMod k) : lift (a, b) ≠ 0 := by
    intro h
    have he := lift_reduce (a,b)
    rw [h, map_zero] at he
    exact ha he.symm
  have hz (b : ZMod k) : ‖1 - ZMod.stdAddChar (lift (a,b))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (phase_ne (hl b)).symm)
  have he (b : ZMod k) : ZMod.stdAddChar (lift (a,b)) =
      ZMod.stdAddChar (a.val : ZMod (m*k)) * ZMod.stdAddChar b := by
    rw [lift, AddChar.map_add_eq_mul, phase_mul, ZMod.natCast_zmod_val]
  have hz' : ZMod.stdAddChar (a.val : ZMod (m*k)) ≠ 0 := by
    rw [← norm_ne_zero_iff, show ‖ZMod.stdAddChar (a.val : ZMod (m*k))‖ = 1 from
      Circle.norm_coe _]
    exact one_ne_zero
  have log_eval {n : ℕ} [NeZero n] {u : ZMod n} (hu : u ≠ 0) :
      projected 1 u = -(Real.log ‖1 - ZMod.stdAddChar u‖ : ℂ) := by
    simpa only [Complex.ofReal_neg] using projected_one hu
  simp_rw [log_eval (hl _), log_eval ha, sum_neg_distrib, ← Complex.ofReal_sum,
    ← Real.log_prod (s := univ) (fun b _ => hz b), ← norm_prod, he,
    complement_prod k hz', phase_raise, ZMod.natCast_zmod_val]

end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

