module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientRational
public import OddZeta.V3.WindowEuler
public import OddZeta.V3.QuotientTailored
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientVisible · v3.0.0

Passage from raw coefficient limits to rational linear observations.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {E : Subfield ℂ}

/-- A sequence of rational observables converges in the ambient complex numbers
to a value in the indicated subfield. No closedness of the subfield is assumed. -/
def Visible (E : Subfield ℂ) (x : ℕ → ℚ) : Prop :=
  ∃ a ∈ E, Tendsto (fun m => (x m : ℂ)) atTop (𝓝 a)

/-- Uniqueness transfers visibility to a specified limit. -/
theorem Visible.mem {x : ℕ → ℚ} {a : ℂ} (h : Visible E x)
    (hx : Tendsto (fun m => (x m : ℂ)) atTop (𝓝 a)) : a ∈ E := by
  obtain ⟨b, hb, hy⟩ := h
  rwa [tendsto_nhds_unique hx hy]

/-- Fixed rational rows preserve membership in any subfield of ℂ. -/
theorem liftRow_mem {I : Type*} [Fintype I] (L : (I → ℚ) →ₗ[ℚ] ℚ)
    {z : I → ℂ} (hz : ∀ i, z i ∈ E) : liftRow L z ∈ E := by
  classical
  exact E.sum_mem fun i _ => E.mul_mem (SubfieldClass.ratCast_mem E _) (hz i)

/-- A fixed finite rational row preserves visibility. -/
theorem Visible.row {I : Type*} [Fintype I] (L : (I → ℚ) →ₗ[ℚ] ℚ)
    {x : ℕ → I → ℚ} (hx : ∀ i, Visible E (fun m => x m i)) :
    Visible E fun m => L (x m) := by
  unfold Visible at hx
  choose z hz ht using hx
  exact ⟨_, liftRow_mem L hz, liftRow_tendsto L (x := x) ht⟩

/-- The coefficient limits in the progression are the actual, unadjusted
outputs of polynomial division, indexed from zero. -/
def Actual (D K B : ℚ[X]) (s b h : ℕ) (Y : ℕ → ℂ) : Prop :=
  ∀ j, Tendsto (fun M => ((samplePolynomial D K B s M).coeff (b + j*h) : ℂ))
    atTop (𝓝 (Y j))

variable {D K B W : ℚ[X]} {s b h j : ℕ} {Y : ℕ → ℂ}

/-- Subtracting the known prefix uses only rational coefficients. -/
theorem Actual.corrected_limit (ha : Actual D K B s b h Y) (j : ℕ) :
    Tendsto (fun M => ((corrected D K B s M (b + j*h) : ℚ) : ℂ)) atTop
      (𝓝 (Y j - ((knownPrefix D K B s (b+j*h) : ℚ) : ℂ))) := by
  simpa only [corrected, Rat.cast_sub] using
    (ha j).sub_const ((knownPrefix D K B s (b+j*h) : ℚ) : ℂ)

/-- A polynomial filter of degree d uses precisely the indicated d+1 slots
of each translated block. -/
theorem Actual.window_visible {n : ℕ} (ha : Actual D K B s b h Y)
    (hy : ∀ k < n + W.natDegree + 1, Y k ∈ E) (hj : j ≤ n) :
    Visible E fun M => window W (corrected D K B s M) (b+j*h) h := by
  let a (k : ℕ) := Y k - ((knownPrefix D K B s (b+k*h) : ℚ) : ℂ)
  refine ⟨∑ i ∈ range (W.natDegree + 1),
    (W.coeff i : ℂ) * a (j + (W.natDegree - i)), ?_, ?_⟩
  · exact E.sum_mem fun i _ => E.mul_mem (SubfieldClass.ratCast_mem E _)
      (E.sub_mem (hy _ (by omega)) (SubfieldClass.ratCast_mem E _))
  simp only [window, Rat.cast_sum, Rat.cast_mul]
  apply tendsto_finsetSum
  intro i _
  simpa only [a, Nat.add_mul, Nat.add_assoc] using
    (ha.corrected_limit (j + (W.natDegree-i))).const_mul (W.coeff i : ℂ)


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
