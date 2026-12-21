module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gauss multiplication for arbitrary positive integral order · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Gauss

open Real Set

/-- The logarithm of the product over an affine Gamma fiber. -/
def fiber (k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, log (Gamma ((s+j)/k))

/-- The additive correction turns the fiber into a convex solution of the
ordinary log-Gamma recurrence. -/
def corrected (k : ℕ) (s : ℝ) : ℝ := fiber k s + s * log k

variable {k : ℕ} (hk : 0 < k)

include hk in
/-- A direct verification of convexity, with all Gamma arguments positive. -/
theorem convex : ConvexOn ℝ (Ioi 0) (corrected k) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  have h (j : ℕ) : log (Gamma ((a*x+b*y+j)/k)) ≤
      a * log (Gamma ((x+j)/k)) + b * log (Gamma ((y+j)/k)) := by
    have he : (a*x+b*y+j)/k = a*((x+j)/k)+b*((y+j)/k) := by
      rw [show a*x+b*y+j = a*(x+j)+b*(y+j) by
        linear_combination -(j : ℝ) * hab]
      ring
    rw [he]
    exact convexOn_log_Gamma.2 (x := (x+j)/k) (y := (y+j)/k)
      (show 0 < (x+j)/k by positivity) (show 0 < (y+j)/k by positivity) ha hb hab
  have hs := Finset.sum_le_sum (s := Finset.range k) (fun j _ ↦ h j)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  simp only [corrected,fiber,smul_eq_mul]
  linarith

include hk in
/-- Telescoping leaves the endpoint ratio Gamma(1+s/k) over Gamma(s/k). -/
theorem recurrence {s : ℝ} (hs : 0 < s) :
    corrected k (s+1) = corrected k s + log s := by
  let f := fun j : ℕ ↦ log (Gamma ((s+j)/k))
  have he : fiber k (s+1) = ∑ j ∈ Finset.range k, f (j+1) := by
    unfold fiber
    apply sum_congr rfl
    intro j _
    simp only [f,Nat.cast_add,Nat.cast_one]
    rw [add_assoc s,add_comm (1 : ℝ)]
  have ht : (∑ j ∈ Finset.range k, f (j+1)) + f 0 =
      (∑ j ∈ Finset.range k, f j) + f k := by
    rw [← sum_range_succ',sum_range_succ]
  have hp : 0 < (k : ℝ) := by positivity
  have hx : 0 < s/k := div_pos hs hp
  have hl : f k = f 0 + log s - log k := by
    unfold f
    rw [Nat.cast_zero,add_zero,add_div,div_self hp.ne',Gamma_add_one hx.ne',
      log_mul hx.ne' (Gamma_pos_of_pos hx).ne', log_div hs.ne' hp.ne']
    ring
  unfold corrected
  rw [he]
  change _ = ((∑ j ∈ Finset.range k, f j) + s * log k) + _
  linarith

include hk in
/-- The exact log multiplication law normalized at one. The constant is
a finite fiber at one and vanishes in the antisymmetric quotient. -/
theorem multiplication {s : ℝ} (hs : 0 < s) :
    fiber k s = log (Gamma s) + fiber k 1 + (1-s) * log k := by
  have h := tendsto_nhds_unique
    (BohrMollerup.tendsto_logGammaSeq (convex hk) (fun {_} h ↦ recurrence hk h) hs)
    (BohrMollerup.tendsto_log_gamma hs)
  unfold corrected at h
  linarith

end Gauss


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
