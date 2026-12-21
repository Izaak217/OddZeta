module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixDepthIntegral
public import OddZeta.V3.DepthTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixDepthBinary · v3.0.0

Traversal words of the existing binary test evaluated as actual
double sums, in particular the F Z F Z Z word at the reciprocal of three.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Depth

open Filter Finset Topology Lerch

open Binary Curve

/-- The order is inner b first and outer a second, exactly as in the
binary traversal of the ordered bracket. -/
theorem join_read (a b : ℕ) :
    (Tree.join (block b) (block a)).read = double (a+2) (b+2) := by
  simp [Tree.read,block_read,double,single,List.append_assoc]

/-- The binary tree gives an actual iterated integral with the numerical
double sum as its coefficient, with no change in normalization. -/
theorem join_integral {r : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) (a b : ℕ) :
    (integral (Tree.join (block b) (block a)).read r:ℂ) = B r (a+2) (b+2) := by
  rw [join_read]
  exact integral_double (by omega) (by omega) hr

/-- The coefficient at each reciprocal point is a period, and the
bracket has the strict ordering and inversion required by the binary test. -/
theorem ordered_value {p a b : ℕ} (hp : 1 < p) (hab : b < a) :
    let v := Tree.join (block b) (block a)
    v.ordered ∧ ¬ Sorted v.read ∧
    (integral v.read (p:ℝ)⁻¹:ℂ) = B (p:ℂ)⁻¹ (a+2) (b+2) ∧
    B (p:ℂ)⁻¹ (a+2) (b+2) ∈ curvePeriodField := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hr : (p:ℝ)⁻¹ ∈ Set.Ico (0:ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans hp'.le),inv_lt_one_of_one_lt₀ hp'⟩
  refine ⟨two_ordered hab,two_inverted a b,?_,reciprocal_mem hp (by omega) (by omega)⟩
  simpa only [Complex.ofReal_inv,Complex.ofReal_natCast] using join_integral hr a b

/-- The particular F Z F Z Z example at p = 3. -/
theorem at_three :
    (integral [Letter.F,Letter.Z,Letter.F,Letter.Z,Letter.Z] (1/3):ℂ) =
      B (1/3) 3 2 ∧ B (1/3) 3 2 ∈ curvePeriodField := by
  have h := (ordered_value (show 1 < 3 by decide) (show 0 < 1 by decide)).2.2
  have hw : (Tree.join (block 0) (block 1)).read =
      [Letter.F,Letter.Z,Letter.F,Letter.Z,Letter.Z] := by decide
  rw [hw] at h
  simpa only [Nat.cast_ofNat,one_div,show 1+2 = (3:ℕ) from rfl,zero_add] using h

end OddZeta.V3.Depth
end

#lint+ docBlameThm
