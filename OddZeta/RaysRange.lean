module

import Batteries.Tactic.Lint
public import OddZeta.RaysLength
public import OddZeta.RaysRestricted
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysRange · v0.3.1

The actual least common multiple and minimum width used in the growing-modulus range.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


variable {ι : Type} [Fintype ι] {D : ℕ} {P : ι → ℕ} {h : ι → ℝ}
    {S : Finset Nat.Primes}

/-- Least common multiple of the common index modulus and all coordinate moduli. -/
def commonModulus (D : ℕ) (P : ι → ℕ) : ℕ :=
  univ.lcm (fun l : Option ι => l.elim D P)

/-- Every individual divisibility constraint divides the common modulus. -/
theorem dvd_commonModulus (D : ℕ) (P : ι → ℕ) (l : Option ι) :
    l.elim D P ∣ commonModulus D P :=
  Finset.dvd_lcm (f:=fun j : Option ι => j.elim D P) (mem_univ l)

/-- Prescribed prime parts always give a positive least common multiple. -/
theorem commonModulus_pos (hD : sPart S D = D) (hP : ∀ i, sPart S (P i) = P i) :
    0 < commonModulus D P := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro l _
  exact (show 0 < l.elim D P from parts_supported hD hP l ▸ sPart_pos S _).ne'

/-- Substituting the optimized integer length into the absolute discrepancy. -/
theorem optimize_length {E X C B V t ε a : ℝ} {W L : ℕ}
    (hE : 0 ≤ E) (hx : 0 < X) (ht : 0 < t) (hC : 0 < C)
    (hL : typedScale X t a ≤ 2*C*W*L) (he : E*L ≤ B*V*X^ε) :
    E ≤ 2*C*B * V * X^ε * W * (X*t^a)^(-1/(a+1)) := by
  rw [show -1/(a+1) = -((a+1)⁻¹) by ring,Real.rpow_neg (by positivity),
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hL hE).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*C*W by positivity)]

variable [Nonempty ι]

/-- The least admissible coordinate radius. -/
def minimumWidth (h : ι → ℝ) : ℝ := univ.inf' univ_nonempty h

/-- The minimum is positive, no larger than one, and no larger than any
of the individual radii of the original window. -/
theorem minimumWidth_bounds (hh : ∀ i, 0 < h i ∧ h i ≤ 1/2) :
    0 < minimumWidth h ∧ minimumWidth h ≤ 1 ∧ ∀ i, minimumWidth h ≤ h i := by
  have hle i : minimumWidth h ≤ h i := Finset.inf'_le h (mem_univ i)
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact ⟨(Finset.lt_inf'_iff _).mpr (fun j _ => (hh j).1),
    (hle i).trans ((hh i).2.trans (by norm_num)),hle⟩

end OddZeta.GraphSieve
end

#lint+ docBlameThm
