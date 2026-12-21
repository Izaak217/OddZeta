module

import Batteries.Tactic.Lint
public import OddZeta.V3.WindowRigidity

/-! # Recovering every row from a finite recurrence · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.EulerWindow

open Polynomial Finset Filter Topology IntermediateField

variable {K ι : Type} [Field K] [Algebra K ℂ]

local notation "φ₀" => algebraMap K ℂ

/-- A shifted row window, with the multiplier in the coefficient field. -/
def convolve (W : K[X]) (y : ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ i ∈ range (W.natDegree + 1), φ₀ (W.coeff i) * y (t + (W.natDegree - i))

/-- A nonzero constant coefficient determines the next unknown from the preceding rows. -/
theorem convolve_mem {E : IntermediateField K ℂ} {W : K[X]} (hW : W.coeff 0 ≠ 0)
    {y : ℕ → ℂ} (h0 : ∀ j < W.natDegree, y j ∈ E)
    (hw : ∀ t, convolve W y t ∈ E) (j : ℕ) : y j ∈ E := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < W.natDegree
    · exact h0 j hj
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    have h := hw t
    rw [convolve, sum_range_succ'] at h
    simp only [Nat.sub_zero] at h
    have hp : (∑ i ∈ range W.natDegree, φ₀ (W.coeff (i + 1)) *
        y (t + (W.natDegree - (i + 1)))) ∈ E := by
      apply sum_mem
      intro i hi
      have hi' := mem_range.mp hi
      exact mul_mem (E.algebraMap_mem _) (ih _ (by omega))
    rw [Nat.add_comm W.natDegree]
    have hn := (map_ne_zero_iff φ₀ (algebraMap K ℂ).injective).mpr hW
    have hq := E.div_mem (E.sub_mem h hp) (E.algebraMap_mem (W.coeff 0))
    rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ hn] at hq

/-- Fixed finite windows commute with ordinary limits of the actual residuals. -/
theorem convolve_limit {D U : K[X]} (hD : D.Monic) (h0 : D.coeff 0 ≠ 0)
    (hd : 0 < D.natDegree) (W : K[X]) (s b h : ℕ)
    {y : ℕ → ℂ} (hy : ∀ j, Tendsto (fun M => residual (D.map φ₀)
      (U.map φ₀ * input ℂ s M) (b + j * h)) atTop (𝓝 (y j))) (t : ℕ) :
    Tendsto (fun M => residual (D.map φ₀) (((W.comp (X ^ h) * U).map φ₀) *
       input ℂ s M) (b + t * h + W.natDegree * h)) atTop (𝓝 (convolve W y t)) := by
  have hD' := hD.map φ₀
  have h0' : (D.map φ₀).coeff 0 ≠ 0 := by
    rw [coeff_map]
    exact (map_ne_zero_iff φ₀ (algebraMap K ℂ).injective).mpr h0
  have hd' : 0 < (D.map φ₀).natDegree := by rwa [hD.natDegree_map]
  have hfun (M : ℕ) : residual (D.map φ₀)
      (((W.comp (X ^ h) * U).map φ₀) * input ℂ s M) (b + t*h + W.natDegree*h) =
      ∑ i ∈ range (W.natDegree+1), φ₀ (W.coeff i) * residual (D.map φ₀)
        (U.map φ₀ * input ℂ s M) (b + (t+(W.natDegree-i))*h) := by
    have he := window_residual hD' h0' hd' (W.map φ₀) (U.map φ₀ * input ℂ s M) (b + t*h) h
    rw [window, natDegree_map_eq_of_injective (algebraMap K ℂ).injective] at he
    rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow, map_X, mul_assoc, ← he]
    simp only [coeff_map, Nat.add_mul, Nat.add_assoc]
  simp_rw [hfun]
  exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (hy _))

end OddZeta.V3.Quotient.EulerWindow

#lint+ docBlameThm
