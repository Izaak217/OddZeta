module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixWindowInputs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixWindowSelection · v3.0.0

Transfer the exact shift and point lists from the quotient theory to
the ordinary-coordinate selection theorem. The explicit conductor at weight
one provides the logarithm already present in these lists.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace WindowValues

open Quotient.Window Quotient.EulerWindow Examples

variable {ι : Type} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s : ℕ}

/-- The two lists on complete rational shifts have sizes R and R + 1.
The second one adds the polynomial grid to the R recovered values. -/
theorem shifts (C : CoordinateSubspace) (H : Regular s S r d x)
    (hi : AlgebraicIndependent ℚ (shiftList s S r d x)) :
    Selected (Width s S r d) (labels (shiftList s S r d x)) ∧
      Selected (Width s S r d + 1) (extend two (labels (shiftList s S r d x))) := by
  apply both C (index_card s S r d) (shift H) hi
    (j := some (.inl ⟨0,Nat.zero_lt_of_lt H.order⟩))
  simp [shiftList,conductor]

/-- The corresponding unscaled polylogarithms at rational points. -/
theorem points (C : CoordinateSubspace) {I : Finset ℚ} {δ : ℚ → ℕ}
    (H : Regular s I (fun _ => 1) δ id)
    (hi : AlgebraicIndependent ℚ (pointList s I δ)) :
    Selected (Width s I (fun _ => 1) δ) (labels (pointList s I δ)) ∧
      Selected (Width s I (fun _ => 1) δ + 1) (extend two (labels (pointList s I δ))) := by
  apply both C (index_card s I _ δ) (point H) hi
    (j := some (.inl ⟨0,Nat.zero_lt_of_lt H.order⟩))
  simp [pointList,conductor]

/-- The finite comparison data for a whole rational list use the
actual weights s-j and actual analytic interior readings. -/
abbrev Tests (s : ℕ) (S : Finset ι) (r d : ι → ℕ) (x : ι → ℚ) :=
  Lerch.FiniteTest (fun i : Interior S r d => s-i.2.2.val)
    (fun i => shiftList s S r d x (some (.inr i)))

/-- A finite shift comparison with its indicated rank and fixed-line
tests provides the required independence, including the circle. -/
theorem shifts_independent (A : Character.Systems) (t : ∀ p J, (A.rows p J).FixedLine)
    (D : Tests s S r d x) (test : D.Tests) :
    AlgebraicIndependent ℚ (shiftList s S r d x) :=
  shiftList_of_comparison (Character.joint A t) (D.independent test)

/-- For conductor one the canonical fixed-line and product comparisons
already discharge the arithmetic ranks for every ordinary interior layer. -/
theorem ordinary (C : CoordinateSubspace) {P : Finset ℕ} {a b : ℕ → ℕ}
    (H : Regular s P a b (Quotient.primePoint ℚ (fun _ => 1)))
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : OrdinaryDepth s P b)
    (A : Character.Systems) (t : ∀ p J, (A.rows p J).FixedLine)
    (L : Lerch.Canonical.DirectOrdinary) :
    let u := shiftList s P a b (Quotient.primePoint ℚ (fun _ => 1))
    Selected (Width s P a b) (labels u) ∧
      Selected (Width s P a b + 1) (extend two (labels u)) :=
  shifts C H (ordinary_independent hp hd a (Lerch.Canonical.ordinary_direct A t L))

end WindowValues

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
