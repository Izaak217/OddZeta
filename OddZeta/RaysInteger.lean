module

import Batteries.Tactic.Lint
public import OddZeta.RaysHeights
public import OddZeta.RaysExtrema
public import OddZeta.SingleRowWitness
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysInteger · v0.3.1

Theorem 1.1 for integer blocks with the rational selector and the actual reduced denominators.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness Kernel PrimeLogs

variable {ι : Type} [Fintype ι] [Nonempty ι] {T : RowTheory Gamma ℚ_[2]}
    {G : Finset (Option ι × Option ι)} {δ ε : ℝ}

/-- The local estimates of Section 5 apply to the nearest signed correction
at every admissible base and order. -/
theorem actual_orders {A k : ℕ} (hA : 0 < A) (hk : 0 < k) : localOrders k A :=
  SingleRow.signed_orders hk hA 0 (fun n => round (ray k A n 0))

/-- All labels have the required height estimates. -/
theorem actual_checked (i : Label) : checked i := by
  rcases i with (⟨p,k⟩ | s)
  · exact actual_orders (prev_pos p) k.property
  · exact True.intro

/-- The mixed theorem on integer blocks, with the original corrected
fractions, simultaneous denominator estimates and specified rational algorithm. -/
theorem integer_mixed (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {l : ι → Label} (hl : Function.Injective l)
    (S : Finset Nat.Primes) (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (hδ : 0 < δ) (hε : 0 < ε) : weighted G S l δ ε :=
  weighted_of_orders C E test hl S hG (fun i => actual_checked (l i)) hδ hε

/-- The single-base theorem includes every integer base B = A+1 at
least two, independently of the integral comparison and fixed line inputs. -/
theorem integer_fixed (C : CoordinateSubspace) {A : ℕ} (hA : 0 < A) {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) (hi : Function.Injective k) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    oneBase G S A k δ ε :=
  oneBase_of_orders C hA hk hi S hG (fun i => actual_orders hA (hk i)) hδ hε

/-- Both infima and the rational witness in the integer mixed theorem
are consequences of a single selection argument. -/
theorem integer_joint (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {l : ι → Label} (hl : Function.Injective l)
    (S : Finset Nat.Primes) (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (hδ : 0 < δ) (hε : 0 < ε) :
    Infima G S (fun n i => value (l i) n) δ ε ∧ weighted G S l δ ε := by
  have h := integer_mixed C E test hl S hG hδ hε
  exact ⟨Selected.infima h,h⟩

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
