module

import Batteries.Tactic.Lint
public import OddZeta.RaysCleared
public import OddZeta.SearchEval
public import OddZeta.Prescribed
public import OddZeta.LocalApplications
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysExecutable · v0.3.1

Executable versions of the exact rational selector applied to the actual mixed coordinates.
-/

@[expose] public section

section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness Kernel PrimeLogs FreeStarts

namespace Executable

variable {ι : Type} [Fintype ι] {T : RowTheory Gamma ℚ_[2]}

/-- Rational trial on a polynomial grid via the proved finite evaluation recurrence. -/
def gridTrial (k A P n : ℕ) : ℚ :=
  signedGrid A n * (Search.row k n (P*n) - Search.row k n (A*n))

/-- Exact denominator of the corrected grid fraction, including its sign. -/
def gridDen (k A n : ℕ) (a : ℤ) : ℕ :=
  (Search.row k n (A*n) + (a:ℚ)/signedGrid A n).den

/-- At every order the trial input is precisely the mathematical rational trial. -/
theorem gridTrial_eq (k A P : ℕ) : gridTrial k A P = rayTrial k A P := by
  funext n
  rw [gridTrial,rayTrial,Search.row_eq,Search.row_eq]

/-- The machine denominator agrees with the true reduced denominator. -/
theorem gridDen_eq (k A : ℕ) : gridDen k A = correctedDen k A 0 := by
  funext n a
  rw [gridDen,correctedDen,Nat.add_zero,Search.row_eq]

/-- Computable phase at either kind of label. Order three uses the same
proved recurrence at k equal to zero. -/
def atLabel : Label → ℕ → ℕ → ℚ
  | .inl (p,k) => gridTrial k.val (p.val-1)
  | .inr s => fun P n => (n:ℚ)*Search.row (s.val-3) n (P*n)

/-- Use the largest base in the family, defaulting to two. -/
def values (l : ι → Label) (n : ℕ) (i : ι) : ℚ := atLabel (l i) (comparison l) n

/-- Denominators at ordinary coordinates are unused and set to one. -/
def denominators : Label → ℕ → ℤ → ℕ
  | .inl (p,k) => gridDen k.val (p.val-1)
  | .inr _ => fun _ _ => 1

/-- Exact agreement for both kinds of label, with one shared comparison index. -/
theorem values_eq (l : ι → Label) : values l = trials l := by
  funext n i
  rw [values,trials]
  rcases l i with (⟨p,k⟩|s)
  · exact congrFun (gridTrial_eq k.val (p.val-1) (comparison l)) n
  · simp only [atLabel,trial,Search.row_eq]

/-- All denominator tests use the same inputs as the theorem. -/
theorem denominators_eq : denominators = denominator := by
  funext i
  rcases i with (⟨p,k⟩|s)
  · exact gridDen_eq k.val (p.val-1)
  · rfl

variable [Nonempty ι] {G : Finset (Option ι × Option ι)} {δ ε : ℝ}

/-- The selection itself is a finite algorithm on integer and rational data.
An empty candidate set is encoded by index zero, as in the generic selector. -/
def choose (l : ι → Label) (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (X D : ℕ) (P : ι → ℕ) : ℕ :=
  Witness.select G S (values l) (fun n i => denominators (l i) n)
    (fun n i => heightCenter (l i) n) X D P

/-- The executable selector is definitionally the selector of the computed inputs
and provably the very same index as the mathematical selector. -/
theorem choose_eq (l : ι → Label) (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (X D : ℕ) (P : ι → ℕ) :
    choose l G S X D P = Witness.select G S (trials l) (fun n i => denominator (l i) n)
      (fun n i => heightCenter (l i) n) X D P := by
  rw [choose,values_eq,denominators_eq]

/-- The full main integer assertion with both rational inputs evaluated algorithmically. -/
theorem mixed (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {l : ι → Label} (hl : Function.Injective l)
    (S : Finset Nat.Primes) (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    Selected G S (fun n i => value (l i) n) (values l)
      (fun n i => denominators (l i) n) (fun n i => heightCenter (l i) n)
      (fun i => rate (l i)) δ ε := by
  rw [values_eq,denominators_eq]
  exact integer_mixed C E test hl S hG hδ hε

/-- The same executable conclusion at an arbitrary single base,
with only the coordinate subspace input. -/
theorem fixed (C : CoordinateSubspace) {A : ℕ} (hA : 0 < A) {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) (hi : Function.Injective k) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    Selected G S (fun n i => ray (k i) A n) (fun n i => gridTrial (k i) A (A+1) n)
      (fun n i => gridDen (k i) A n) (fun n i => SingleRow.center (k i+3) (A+1) n)
      (fun i => gridRate (k i) (A+1)) δ ε := by
  simp only [gridTrial_eq,gridDen_eq]
  exact integer_fixed C hA hk hi S hG hδ hε

/-- The actual executable instance of the opening pair in the introduction. -/
def opening (X : ℕ) : ℕ :=
  Witness.select openingGraph ∅
    (fun n => ![(n:ℚ)*Search.row 4 n (2*n),gridTrial 4 1 2 n])
    (fun n => ![fun _ => 1,gridDen 4 1 n]) seventhCenter X 1 (fun _ => 1)

/-- This is exactly the index used by the cleared-error limit. -/
theorem opening_eq (X : ℕ) : opening X = chosen X := by
  simp only [opening,chosen,Search.row_eq,gridTrial_eq,gridDen_eq]
  rfl

end Executable

open Curve.Plane Approx

variable {T : RowTheory Gamma ℚ_[2]}

/-- Corollary 9.1 of v0.3.1, including every fixed positive start and every
convolution order, with the integral comparison input and the dual line test. -/
theorem fixed_errors (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) :
    (reducedExponent (zetaReal 7) = 2 ∧ irrationalityExponent (zetaReal 7) = 2) ∧
    (∀ S, Prescribed S (zetaReal 7) ∧ Best S (zetaReal 7)) ∧
    ∀ n u, 0 < u →
      (reducedExponent (J 4 u n) = 2 ∧ irrationalityExponent (J 4 u n) = 2) ∧
      ∀ S, Prescribed S (J 4 u n) ∧ Best S (J 4 u n) :=
  C.seven_corollary E.rows (T.dual_iff.mp test)

/-- Corollary 9.2 of v0.3.1, with arbitrary cyclic interval endpoints,
all supported progressions, and the full local counts and minima. -/
theorem seventh_estimates (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) (S : Finset Nat.Primes) :
    (Discrepancy S together ∧ ProductMin S together (fun _ => 0) ∧
      MaxMin S together (fun _ => 0)) ∧
    (ResidueDiscrepancy S together ∧ ExactDiscrepancy S together ∧ LocalMinima S together) :=
  ⟨C.together_estimates E.rows (T.dual_iff.mp test) S,
    together_local_estimates C E.rows (T.dual_iff.mp test) S⟩

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
