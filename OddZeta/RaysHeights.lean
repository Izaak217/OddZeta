module

import Batteries.Tactic.Lint
public import OddZeta.RaysSelection
public import OddZeta.SingleRowCenter
public import OddZeta.IntegralRows
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysHeights · v0.3.1

The exact initial corrected fractions and their limiting height constants.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness Kernel PrimeLogs

variable {ι : Type} [Fintype ι] {T : RowTheory Gamma ℚ_[2]}

/-- The reduced denominator of the actual corrected fraction on the signed grid. -/
def correctedDen (k A e n : ℕ) (a : ℤ) : ℕ :=
  (Kernel.R k (A*n+e) n + (a:ℚ) / signedGrid A n).den

/-- The exponent printed in Theorem 1.1, with the prime-overlap rate. -/
def gridRate (k B : ℕ) : ℝ :=
  ((k+3:ℕ):ℝ)*B + binRate B + SingleRow.overlapRate B

/-- The exact denominator test in a mixed family, vacuous for ordinary coordinates. -/
def denominator : Label → ℕ → ℤ → ℕ
  | .inl (p,k) => correctedDen k.val (p.val-1) 0
  | .inr _ => fun _ _ => 1

/-- The exact integer center at which the denominator is tested. -/
def heightCenter : Label → ℕ → ℕ
  | .inl (p,k) => SingleRow.center (k.val+3) p.val
  | .inr _ => fun _ => 1

/-- The target logarithmic height of the polynomial coordinate. -/
def rate : Label → ℝ
  | .inl (p,k) => gridRate k.val p.val
  | .inr _ => 0

/-- All integer centers are positive even before the asymptotic regime. -/
theorem heightCenter_pos (i : Label) (n : ℕ) : 0 < heightCenter i n := by
  rcases i with (⟨p,k⟩ | s)
  · exact SingleRow.center_pos p.property.pos (k.val+3) n
  · exact one_pos

/-- The unconditional height limit of the rationally computable centers. -/
theorem heightCenter_limit (i : Label) :
    Tendsto (fun n : ℕ => Real.log (heightCenter i n) / n) atTop (𝓝 (rate i)) := by
  rcases i with (⟨p,k⟩ | s)
  · exact SingleRow.center_limit p.property.two_le (k.val+3)
  · simp [heightCenter,rate]

variable [Nonempty ι]

/-- Initial rows on a labelled family carrying the actual height information. -/
def weighted (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes) (l : ι → Label)
    (δ ε : ℝ) : Prop :=
  Selected G S (fun n i => value (l i) n) (trials l)
    (fun n i => denominator (l i) n) (fun n i => heightCenter (l i) n)
    (fun i => rate (l i)) δ ε

/-- The corresponding one-base assertion needs no geometric input. -/
def oneBase (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (A : ℕ) (k : ι → ℕ) (δ ε : ℝ) : Prop :=
  Selected G S (fun n i => ray (k i) A n) (fun n i => rayTrial (k i) A (A+1) n)
    (fun n i => correctedDen (k i) A 0 n)
    (fun n i => SingleRow.center (k i+3) (A+1) n)
    (fun i => gridRate (k i) (A+1)) δ ε

/-- The single-row estimate enters only through local orders of
the actual reduced denominators, at the true nearest correction. -/
def localOrders (k A : ℕ) : Prop :=
  OrderInputs (fun n => correctedDen k A 0 n (round (ray k A n 0)))
    (SingleRow.center (k+3) (A+1))

/-- The individual local hypotheses needed for each mixed coordinate. -/
def checked : Label → Prop
  | .inl (p,k) => localOrders k.val (p.val-1)
  | .inr _ => True

omit [Fintype ι] [Nonempty ι] in
/-- The actual center and denominator pass the graph selector's sparsity
interface as soon as the single-row local estimates have been proved. -/
theorem sparse {l : ι → Label} (h : ∀ i, checked (l i)) :
    Sparse (fun n i => value (l i) n 0)
      (fun n i => denominator (l i) n) (fun n i => heightCenter (l i) n) := by
  apply sparse_of_orders
  intro i
  have hh := h i
  generalize l i = j at hh ⊢
  rcases j with (⟨p,k⟩ | s)
  · right
    change localOrders k.val (p.val-1) at hh
    rw [localOrders,Nat.sub_add_cancel p.property.pos] at hh
    exact hh
  · exact .inl ⟨fun _ _ => rfl,fun _ => rfl⟩

variable {G : Finset (Option ι × Option ι)} {δ ε : ℝ}

/-- Section 9 after supplying the exact signed-grid estimates. -/
theorem weighted_of_orders (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {l : ι → Label} (hl : Function.Injective l)
    (S : Finset Nat.Primes) (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (h : ∀ i, checked (l i)) (hδ : 0 < δ) (hε : 0 < ε) :
    weighted G S l δ ε :=
  selected_mixed C E.rows (T.dual_iff.mp test) hl S hG (sparse h)
    (fun i => Eventually.of_forall (heightCenter_pos (l i))) (fun i => heightCenter_limit (l i)) hδ hε

/-- The proof for a single common base uses the same centers and sieve
but no geometric assumptions on odd zeta values. -/
theorem oneBase_of_orders (C : CoordinateSubspace) {A : ℕ} (hA : 0 < A) {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) (hi : Function.Injective k) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (h : ∀ i, localOrders (k i) A)
    (hδ : 0 < δ) (hε : 0 < ε) :
    oneBase G S A k δ ε :=
  selected_fixed C hA hk hi S hG
    (sparse_of_orders (fun i => .inr (h i)))
    (fun i => Eventually.of_forall (SingleRow.center_pos (Nat.succ_pos A) (k i+3)))
    (fun i => SingleRow.center_limit (by omega : 2 ≤ A+1) (k i+3)) hδ hε

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
