module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterIntegral

/-! # Conjugate character indices and actual L-values · v3.0.0

Conjugation of the analytic value is deduced from the full Gauss transform.
The weight-one step uses the logarithmic identity and its branch condition.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open HurwitzZeta Finset
open scoped ComplexConjugate

namespace Index

/-- The inverse character represents the conjugate member of the same list. -/
def bar (i : Index) : Index where
  j := i.j
  f := i.f
  χ := i.χ⁻¹
  hj := i.hj
  hf := i.hf
  prim := i.prim.inv
  parity := by rw [← conjugate, i.parity, map_pow, map_neg, map_one]
  regular := i.regular.imp_left fun h h' => h (inv_eq_one.mp h')

/-- Complex conjugation is an involution on the indexed family. -/
theorem bar_bar (i : Index) : i.bar.bar = i := by
  cases i
  simp only [bar]
  congr 1
  exact inv_inv _

/-- If the character differs from its inverse, it appears as a separate index. -/
theorem bar_ne (i : Index) (hi : i.χ ≠ i.χ⁻¹) : i.bar ≠ i := by
  intro he
  apply hi
  apply MulChar.ext
  intro a
  have h := congrArg (fun k : Index => k.χ (a.val.val : ZMod k.f)) he
  change i.χ⁻¹ (a.val.val : ZMod i.f) = i.χ (a.val.val : ZMod i.f) at h
  rw [ZMod.natCast_zmod_val] at h
  exact h.symm

/-- Conjugation in the circular analytic function for all admissible indices. -/
theorem circle_bar (i : Index) (a : (ZMod i.f)ˣ) :
    conj (expZeta (ZMod.toAddCircle a.val) i.j) =
      expZeta (ZMod.toAddCircle (-a.val)) i.j := by
  by_cases h : i.j = 1
  · have : Nontrivial (ZMod i.f) := ZMod.nontrivial_iff.mpr (i.level_ne_one h)
    have hs : 1 - ZMod.stdAddChar a.val ∈ Complex.slitPlane :=
      one_sub_slit (Circle.norm_coe _) (phase_ne a.isUnit.ne_zero)
    rw [h, Nat.cast_one, expZeta_one a.isUnit.ne_zero,
      expZeta_one (neg_ne_zero.mpr a.isUnit.ne_zero), phase_neg, map_neg,
      ← Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hs), map_sub, map_one]
  · exact (circle_conj (lt_of_le_of_ne i.hj (Ne.symm h)) a.val).symm

/-- The two numbers in the joint list are genuinely complex conjugates. -/
theorem bar_value (i : Index) : i.bar.value = conj i.value := by
  have h1 := analytic_gauss i 1
  simp only [Units.val_one, mul_one, map_one, one_mul] at h1
  have h2 := analytic_gauss i.bar (-1)
  simp only [Units.val_neg, Units.val_one, mul_neg, mul_one] at h2
  have hh : conj (gauss i.χ) = i.bar.χ (-1) * gauss i.bar.χ := by
    change conj (gaussSum i.χ⁻¹ ZMod.stdAddChar) =
      i.χ⁻¹ (-1) * gaussSum (i.χ⁻¹)⁻¹ ZMod.stdAddChar
    rw [starRingEnd_apply, star_gaussSum_eq, gaussSum_inv_right,
      ← conjugate i.χ (-1), inv_inv, i.parity, map_pow, map_neg, map_one]
  apply mul_left_cancel₀ (show conj (gauss i.χ) ≠ 0 from (map_ne_zero _).mpr (gauss_ne i.prim))
  rw [← map_mul, ← h1, map_sum, hh, ← h2]
  change (∑ a : (ZMod i.f)ˣ, (i.χ⁻¹)⁻¹ a *
    expZeta (ZMod.toAddCircle (-a.val)) i.j) = _
  apply sum_congr rfl
  intro a _
  rw [map_mul, conjugate, circle_bar]

end Index

/-- The simultaneous test includes both members of a nonreal pair. -/
theorem conjugate_pair (D : IntegralSystems) (test : ∀ p s, (D.rows p s).FixedLine)
    (i : Index) (hi : i.χ ≠ i.χ⁻¹) :
    AlgebraicIndependent AlgNumbers (fun b : Bool => if b then conj i.value else i.value) := by
  let f : Bool → Option (Nat.Primes ⊕ Index) :=
    fun b => some (.inr (if b then i.bar else i))
  have hf : Function.Injective f := by
    intro b c h
    cases b <;> cases c <;> simp_all only [f, Bool.false_eq_true, ite_false,
      ite_true, Option.some.injEq, Sum.inr.injEq, i.bar_ne hi, (i.bar_ne hi).symm]
  convert (joint_integral D test).comp f hf using 1
  funext b
  cases b <;> simp [f, values, i.bar_value]

end OddZeta.V3.Character

#lint+ docBlameThm

