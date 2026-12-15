module

import Batteries.Tactic.Lint
public import OddZeta.PhaseScales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
public import Mathlib.Topology.Algebra.Polynomial
/-! # OddZeta.PhaseCoefficients · v0.3.1

Uniform upper and lower bounds for the delay polynomials.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray FreeStarts Polynomial
open scoped Topology


/-- Uniform control of a single monomial. -/
theorem monomial_cost (i : ℕ) :
    WindowErr 1 8 0 (fun _ (e : ℕ) => (e:ℝ)^i) := by
  refine ⟨i, _, Err.const 1,fun n hn e he => ?_⟩
  simp only [abs_one,mul_one,abs_of_nonneg (show 0 ≤ (e:ℝ)^i by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) _

/-- The restored constant varies quadratically in the delay. -/
theorem intercept_cost :
    WindowErr 1 8 0 (fun _ e => Ray.lambda 1 e 4) := by
  let t := data (by decide : 0 < (1:ℕ)) (by decide : 0 < (4:ℕ))
  have h0 := lift_err (Err.const (t.b 0)) 8
  apply ((h0.plus ((monomial_cost 1).scale (t.b 1))).plus
    ((monomial_cost 2).scale (t.b 2))).eq
  intro n hn e
  rw [← data_offset (by decide) (by decide),Jet.offset,pow_one]

/-- The restored reciprocal coefficient varies quartically in the delay. -/
theorem reciprocal_cost :
    WindowErr 1 8 0 (fun _ e => Ray.rho 1 e 4) := by
  let t := data (by decide : 0 < (1:ℕ)) (by decide : 0 < (4:ℕ))
  have h0 := lift_err (Err.const (t.c 0)) 8
  apply ((((h0.plus ((monomial_cost 1).scale (t.c 1))).plus
    ((monomial_cost 2).scale (t.c 2))).plus ((monomial_cost 3).scale (t.c 3))).plus
      ((monomial_cost 4).scale (t.c 4))).eq
  intro n hn e
  rw [← data_corr (by decide) (by decide),Jet.corr,pow_one]

/-- A polynomial with no zeros on the nonnegative integers has a bounded
reciprocal there. -/
theorem bound_inverse (p : ℝ[X]) :
    ∃ K : ℝ, 0 < K ∧ ∀ e : ℕ, |(p.eval (e:ℝ))⁻¹| ≤ K := by
  by_cases h : p.degree ≤ 0
  · rw [Polynomial.eq_C_of_degree_le_zero h]
    exact ⟨1+|(p.coeff 0)⁻¹|,by positivity,by intro e; simp⟩
  have ht : Tendsto (fun e : ℕ => ‖(e:ℝ)‖) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((p.tendsto_norm_atTop (lt_of_not_ge h) ht).eventually
    (eventually_ge_atTop 1))
  let v (e : ℕ) := |(p.eval (e:ℝ))⁻¹|
  have hv (i : ℕ) : 0 ≤ v i := abs_nonneg _
  have hs : 0 ≤ ∑ i ∈ range N, v i := sum_nonneg (fun i _ => hv i)
  refine ⟨1+∑ i ∈ range N, v i,by positivity,fun e => ?_⟩
  rcases lt_or_ge e N with hl|hl
  · exact (single_le_sum (fun i _ => hv i) (mem_range.mpr hl)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hh : 1 ≤ |p.eval (e:ℝ)| := by simpa only [Real.norm_eq_abs] using hN e hl
  rw [abs_inv]
  exact (inv_le_one_of_one_le₀ hh).trans (le_add_of_nonneg_right hs)

/-- There is a positive universal lower bound on the absolute reciprocal
coefficient at integral offsets. -/
theorem reciprocal_lower :
    ∃ K : ℝ, 0 < K ∧ ∀ e : ℕ, 1 ≤ K * |Ray.rho 1 e 4| := by
  let t := data (by decide : 0 < (1:ℕ)) (by decide : 0 < (4:ℕ))
  let p : ℝ[X] := C (t.c 0) + C (t.c 1)*X + C (t.c 2)*X^2 + C (t.c 3)*X^3 + C (t.c 4)*X^4
  obtain ⟨K,hK,h⟩ := bound_inverse p
  refine ⟨K,hK,fun e => ?_⟩
  have hp : p.eval (e:ℝ) = Ray.rho 1 e 4 := by
    rw [← data_corr (by decide) (by decide)]
    simp [p,Jet.corr,t]
  have he := h e
  rw [hp,abs_inv,← one_div] at he
  exact (div_le_iff₀ (abs_pos.mpr (rho_ne (by decide) (by decide) e))).mp he

end OddZeta.Search.Phase
end

#lint+ docBlameThm
