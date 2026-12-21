module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Failure of the exact-denominator representative rule at fourteen · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Fourteen

/-- The smallest positive representative. -/
def one : Num 14 := ⟨1,by decide⟩

/-- The second sign representative. -/
def three : Num 14 := ⟨3,by decide⟩

/-- The third sign representative. -/
def five : Num 14 := ⟨5,by decide⟩

/-- The three distinct coprime representatives with no opposite pair. -/
def labels : Fin 3 → Num 14 := ![one,three,five]

/-- The nontrivial signed dependence. -/
def signs : Fin 3 → ℤ := ![1,-1,-1]

/-- Arithmetic verification of the premise of the sign test. -/
theorem admissible : (∀ i, (labels i).val.Coprime 14) ∧ Function.Injective labels ∧
    ∀ i j, (labels i).val + (labels j).val ≠ 14 := by
  unfold Function.Injective
  decide

/-- Reducing the product of the two canonical representatives computes
the integer weight without any floating-point evaluation. -/
theorem eval_H (a : Num 14) (u : (ZMod 14)ˣ) :
    H a u = 14 - 2 * (((u.val.val * a.val) % 14 : ℕ) : ℤ) := by
  rw [H,← ZMod.natCast_zmod_val u.val,← Nat.cast_mul,ZMod.val_natCast]
  norm_num

/-- All six embeddings satisfy this single nonzero linear relation. -/
theorem dependence : weight one = weight three + weight five := by
  have hs : ∀ n : Fin 14, n.val.Coprime 14 →
      14 - 2 * (((n.val * 1) % 14 : ℕ) : ℤ) =
      (14 - 2 * (((n.val * 3) % 14 : ℕ) : ℤ)) + (14 - 2 * (((n.val * 5) % 14 : ℕ) : ℤ)) :=
    by decide
  funext u
  have hc := (ZMod.isUnit_iff_coprime u.val.val 14).mp
    (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
  rw [Pi.add_apply,weight,weight,weight,← Int.cast_add]
  apply congrArg (Int.cast : ℤ → ℚ)
  rw [eval_H,eval_H,eval_H]
  exact hs ⟨u.val.val,ZMod.val_lt u.val⟩ hc

/-- The relation holds in the vector space of all embeddings. -/
theorem sign_sum : ∑ i, (signs i : ℚ) • weight (labels i) = 0 := by
  simp [Fin.sum_univ_three,labels,signs,dependence]

/-- This sign-admissible table is not independent. -/
theorem dependent : ¬LinearIndependent ℚ (weight ∘ labels) := by
  intro h
  have h0 := Fintype.linearIndependent_iff.mp h (fun i ↦ (signs i : ℚ)) sign_sum 0
  norm_num [signs] at h0

/-- The signed product of the three Gamma squares normalized by the
Tate factor is algebraic. No geometric realization is required. -/
theorem algebraic :
    normalizedGamma one / (normalizedGamma three * normalizedGamma five) ∈ AlgNumbers := by
  have h := normalized_product_algebraic labels signs sign_sum
  rw [Fin.prod_univ_three] at h
  change normalizedGamma one ^ (1 : ℤ) * normalizedGamma three ^ (-1 : ℤ) *
    normalizedGamma five ^ (-1 : ℤ) ∈ AlgNumbers at h
  rw [zpow_one,zpow_neg_one,zpow_neg_one] at h
  rw [div_eq_mul_inv,mul_inv,← mul_assoc]
  exact h

end Fourteen


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
