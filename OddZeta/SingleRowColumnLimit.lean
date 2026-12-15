module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowCoefficientLimit
/-! # OddZeta.SingleRowColumnLimit · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter
open scoped Topology

/-- The exact local column T in the notation of the short sum.
Taking the base order to be the same as the step order removes Q_n/Q_j. -/
theorem column_product {A j : ℕ} (hA : 0<A) (hj : 0<j) (e : ℕ) :
    (column A j e j:ℝ) = ∑ t ∈ range (A+1),
      (coefficient A t j (A*j+e+t):ℝ)/((4*j+2:ℕ):ℝ) * (shiftProduct A j (e+t):ℝ) := by
  have hb := base_pos j (Nat.mul_pos hA hj)
  rw [column,Rat.cast_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [piece_product hA hj,div_self (by positivity),one_mul,Rat.cast_mul,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_natCast]

/-- The limiting coefficient of the normalized column, independent of e. -/
noncomputable def columnRate (A : ℕ) : ℝ :=
  ∑ t ∈ range (A+1), columnWeight A t * decay A ^ t

/-- Positivity includes the last, quadratic, step. -/
theorem column_rate_pos {A : ℕ} (hA : 0<A) : 0 < columnRate A := by
  have hp := decay_pos hA
  apply sum_pos
  · intro t _
    rw [columnWeight]
    split <;> positivity
  · exact nonempty_range_iff.mpr (by omega)

/-- Normalized T has the same limit along any joint variation satisfying
the logarithmic bound on e. -/
theorem column_limit {ι : Type*} {u : Filter ι} {j e : ι → ℕ} {C : ℝ} {A : ℕ}
    (hA : 0<A) (hj : Tendsto j u atTop) (he : ∀ᶠ i in u, (e i:ℝ) ≤ C*log (j i)) :
    Tendsto (fun i => (column A (j i) (e i) (j i):ℝ) / ((j i:ℝ)*decay A ^ e i))
      u (𝓝 (columnRate A)) := by
  have h := tendsto_finsetSum (range (A+1)) (fun t _ =>
    (coefficient_limit hA hj he t).mul (shift_limit hA hj he t))
  refine h.congr' ?_
  filter_upwards [hj.eventually (eventually_gt_atTop 0)] with i hi
  rw [column_product hA hi,sum_div]
  refine sum_congr rfl fun t _ => ?_
  ring

/-- The literal uniform statement in the short-difference proof.
All nonnegative delays up to C log j share a single cut-off. -/
theorem column_uniform {A : ℕ} (hA : 0<A) (C : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ j : ℕ in atTop, ∀ e : ℕ, (e:ℝ) ≤ C*log j →
      |(column A j e j:ℝ) / ((j:ℝ)*((A:ℝ)/(A+1))^(4*e)) - columnRate A| < ε := by
  let S : Set (ℕ × ℕ) := {z | (z.2:ℝ) ≤ C*log z.1}
  let u := comap (@Prod.fst ℕ ℕ) atTop ⊓ principal S
  have hj : Tendsto Prod.fst u atTop := tendsto_comap.mono_left inf_le_left
  have he : ∀ᶠ z in u, (z.2:ℝ) ≤ C*log z.1 := by
    rw [show u = comap (@Prod.fst ℕ ℕ) atTop ⊓ principal S from rfl,eventually_inf_principal]
    exact Eventually.of_forall (fun _ h => h)
  have h := (Metric.tendsto_nhds.mp (column_limit hA hj he)) ε hε
  rw [show u = comap (@Prod.fst ℕ ℕ) atTop ⊓ principal S from rfl,eventually_inf_principal,eventually_comap] at h
  filter_upwards [h] with j h' e he'
  simpa only [Real.dist_eq,decay,pow_mul] using h' (j,e) rfl he'

end OddZeta.SingleRow

#lint+ docBlameThm

