module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerAntisymmetric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerCoefficients · v3.0.0

Identification of all coefficients and exponents in the mixed
rate with the labels used in the action calculation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


open Finset

/-- Coefficient in the finite reciprocity sum. -/
def weight (k a : Slot q) : ℂ := ((index a:ℂ)-(q:ℂ)/2)*root k^index a

/-- Product kernel for a pair of compact differential coefficients. -/
def productTerm (k a : Slot q) (p : ℝ × ℝ) : ℂ :=
  weight k a * ((first (opposite a) p.1:ℂ)*first a p.2)

/-- The bilinear term in the reciprocity law. -/
def bilinear (k : Slot q) (s t : ℝ) : ℂ :=
  ∑ a : Slot q, weight k a * ((I (opposite a) s:ℂ)*I a t)

/-- The difference of polynomial derivatives has coefficients a−q/2. -/
theorem weighted_polynomial (k : Slot q) (s t : ℝ) :
    root k*((left q (root k*t) s-right q (root k*t) s)/2) =
      ∑ a : Slot q, weight k a * ((s:ℂ)^(opposite a).val*(t:ℂ)^a.val) := by
  unfold left right weight index opposite
  simp only
  rw [← sum_sub_distrib,sum_div,mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro a _
  rw [Nat.cast_add,Nat.cast_one,pow_succ,mul_pow]
  ring

/-- All compact products and no others occur in the mixed derivative. -/
theorem weighted_mixed (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    mixed k s t - mixed (opposite k) t s = ∑ a : Slot q, productTerm k a (s,t) := by
  rw [mixed_difference k hs ht,weighted_polynomial,sum_div]
  apply sum_congr rfl
  intro a _
  unfold productTerm first
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  ring


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
