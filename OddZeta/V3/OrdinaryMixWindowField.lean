module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSamples
public import OddZeta.V3.QuotientOrdinary
public import OddZeta.V3.QuotientApplications
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixWindowField · v3.0.0

The actual rational-point and rational-shift targets are real
curve-period coefficients, including the circle and Tate entries.
Only admissibility, with no independence test, is needed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace WindowValues

open Quotient.Window Quotient.EulerWindow

variable {ι : Type} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s : ℕ}

/-- A complex value that can be used as an actual ordinary coefficient. -/
def RealPeriod (z : ℂ) : Prop := (z.re:ℂ) = z ∧ z ∈ curvePeriodField

/-- Every conductor-four entry is real, including the logarithm at one. -/
theorem conductor_real {k : ℕ} (hk : 0 < k) : RealPeriod (conductor k) := by
  constructor
  · unfold conductor
    split
    · rfl
    split
    · rfl
    rename_i h₁ _
    rw [← zetaReal_eq (by omega)]
    rfl
  rw [← circleIndex_value k hk]
  exact Examples.old_mem _

/-- A rational shift at any nonzero algebraic interior argument.
Take one algebraic root, without prescribing its argument. -/
theorem interior_mem {z : ℂ} (ha : z ∈ AlgNumbers) (h₀ : z ≠ 0)
    (hz : ‖z‖ < 1) {q t k : ℕ} (ht : 0 < t) (ht' : t ≤ q) (hk : 0 < k) :
    Lerch.phi z k ((t:ℝ)/q) ∈ curvePeriodField := by
  have hq := ht.trans_le ht'
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z hq
  have hw₀ : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne'] at hw
    exact h₀ hw.symm
  have hw' : ‖w‖ < 1 := by
    rw [← hw,norm_pow] at hz
    exact lt_of_not_ge fun h => hz.not_ge (one_le_pow₀ h)
  have hwa : w ∈ AlgNumbers := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow hq
    rw [hw]
    exact mem_algebraicClosure_iff.mp ha
  rw [← hw]
  exact PeriodField.phi_pow_mem hwa hw' hw₀ q ht ht' hk

/-- Every member of the list with a shift grid is an ordinary real period. -/
theorem shift (H : Regular s S r d x) (i : Index s S r d) :
    RealPeriod (shiftList s S r d x i) := by
  rcases i with _|(j|⟨p,t,j⟩)
  · exact ⟨rfl,PeriodField.pi_mem⟩
  · exact conductor_real j.val.succ_pos
  rw [shiftList]
  have hp := H.depth p p.property
  constructor
  · simpa only [Complex.ofReal_ratCast] using
      Examples.phi_real (x p) (((t.val:ℝ)+1)/r p) (s-j.val)
  rw [← Nat.cast_add_one]
  exact interior_mem (SubfieldClass.ratCast_mem _ _)
    (by exact_mod_cast H.nonzero p p.property) (H.disk p p.property)
    t.val.succ_pos t.isLt (by omega)

/-- Every member of the list with unscaled polylogarithms is an ordinary real period. -/
theorem point {I : Finset ℚ} {δ : ℚ → ℕ}
    (H : Regular s I (fun _ => 1) δ id) (i : Index s I (fun _ => 1) δ) :
    RealPeriod (pointList s I δ i) := by
  rcases i with _|(j|⟨p,t,j⟩)
  · exact ⟨rfl,PeriodField.pi_mem⟩
  · exact conductor_real j.val.succ_pos
  rw [pointList]
  have hp := H.depth p p.property
  constructor
  · have h := Examples.phi_real p.val 1 (s-j.val)
    rw [Complex.ofReal_ratCast] at h
    rw [Lerch.li_eq_mul_phi]
    conv_lhs => rw [← h,← Complex.ofReal_ratCast,← Complex.ofReal_mul]
    rw [Complex.ofReal_re,Complex.ofReal_mul,Complex.ofReal_ratCast,h]
  exact PeriodField.li_mem (SubfieldClass.ratCast_mem _ _) (H.disk p p.property) (by omega)

end WindowValues

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
