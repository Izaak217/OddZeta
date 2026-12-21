module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreSystem
public import OddZeta.V3.LegendreBounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreRelation · v3.0.0

The constant pairing has limit π/2 at the left endpoint,
which proves Legendre's relation with no external input.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


open Filter Topology

/-- The product with the divergent complementary integral is bounded
by an expression tending to zero. -/
theorem gap_product_bounds (hm : m ∈ Ioo (0:ℝ) 1) :
    0 ≤ (K m - E m)*K (1-m) ∧ (K m - E m)*K (1-m) ≤ √m * (K m * (π/2)) := by
  have ht : K (1-m) ≤ π/2 * (√m)⁻¹ := by simpa using (K_bounds (complement hm)).2
  have hs := sqrt_pos.mpr hm.1
  refine ⟨mul_nonneg (gap_bounds hm).1 (K_pos (complement hm)).le,?_⟩
  calc
    _ ≤ m*K m * (π/2 * (√m)⁻¹) := mul_le_mul (gap_bounds hm).2 ht
      (K_pos (complement hm)).le (mul_nonneg hm.1.le (K_pos hm).le)
    _ = (√m)^2*K m * (π/2 * (√m)⁻¹) := by rw [sq_sqrt hm.1.le]
    _ = _ := by field_simp

/-- The parameter eventually belongs to the interval of validity. -/
theorem near_zero : ∀ᶠ m : ℝ in 𝓝[>] 0, m ∈ Ioo (0:ℝ) 1 :=
  Ioo_mem_nhdsGT zero_lt_one

/-- The endpoint value of K by the elementary squeeze estimate. -/
theorem K_limit : Tendsto K (𝓝[>] 0) (𝓝 (π/2)) := by
  have h : ContinuousAt (fun u : ℝ => π/2 * (√(1-u))⁻¹) 0 := by
    fun_prop (disch := norm_num)
  have hu : Tendsto (fun u : ℝ => π/2 * (√(1-u))⁻¹) (𝓝[>] 0) (𝓝 (π/2)) := by
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (near_zero.mono fun _ hm => (K_bounds hm).1)
    (near_zero.mono fun _ hm => (K_bounds hm).2)

/-- The endpoint value of the complementary E. -/
theorem E_complement_limit :
    Tendsto (fun u : ℝ => E (1-u)) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun u : ℝ => 1 + π/2 * √u) := by fun_prop
  have hu : Tendsto (fun u : ℝ => 1 + π/2 * √u) (𝓝[>] 0) (𝓝 1) := by
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (near_zero.mono fun _ hm => (E_complement_bounds hm).1)
    (near_zero.mono fun _ hm => (E_complement_bounds hm).2)

/-- Vanishing of the remaining product, proved without evaluating the
logarithmic asymptotic of the complementary K. -/
theorem gap_product_limit :
    Tendsto (fun u : ℝ => (K u - E u)*K (1-u)) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun u : ℝ => √u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hu : Tendsto (fun u : ℝ => √u * (K u * (π/2))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hs.mul (K_limit.mul_const (π/2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (near_zero.mono fun _ hm => (gap_product_bounds hm).1)
    (near_zero.mono fun _ hm => (gap_product_bounds hm).2)

/-- Legendre's relation for the actual unscaled complete integrals. -/
theorem legendre_relation (hm : m ∈ Ioo (0:ℝ) 1) :
    K m * E (1-m) + E m * K (1-m) - K m * K (1-m) = π/2 := by
  have h : Tendsto pairing (𝓝[>] 0) (𝓝 (π/2)) := by
    simpa using! (K_limit.mul E_complement_limit).sub gap_product_limit
  have hc : Tendsto pairing (𝓝[>] 0) (𝓝 (pairing m)) := by
    exact tendsto_const_nhds.congr' (near_zero.mono fun _ ht => pairing_eq hm ht)
  have he := tendsto_nhds_unique hc h
  rw [← he]
  unfold pairing
  ring

/-- With the Tate period available the complementary E adds no coordinate. -/
theorem complementary_E (hm : m ∈ Ioo (0:ℝ) 1) :
    E (1-m) = (π/2 + (K m - E m)*K (1-m)) / K m := by
  rw [eq_div_iff (K_pos hm).ne']
  linarith [legendre_relation hm]


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
