module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreQuinticRecovery
public import OddZeta.V3.LegendreQuinticGalois
public import OddZeta.V3.LegendreQuarter
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

/-! # OddZeta.V3.LegendreQuintic · v3.0.4

The actual positive argument of the quarter-period identity in Example 8.5
is algebraic, but no nonzero integral power belongs to the radical field.
The parameter is a root of the stated quintic, whose existence is proved.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Quarter

open Real Set

variable {m s a : ℝ}

/-- The initial tangent quotient has value minus one. -/
theorem tangent_at_zero (hm : m ∈ Ioo (0:ℝ) 1) : g m 0 = -1 := by
  have h := neg_g hm (show (0:ℝ) ∈ Icc 0 1 by simp)
  simpa [ratio, k, neg_eq_iff_eq_neg] using h

/-- At the marked endpoint, the normalized tangent quotient is the
complementary modulus itself. -/
theorem tangent_at_mark (hm : m ∈ Ioo (0:ℝ) 1) :
    g m (t m) / g m 0 = d m := by
  rw [tangent_quotient hm (t_closed hm), ratio_t hm]

private theorem algebraic_of_sq (x : ℝ) (hx : ((x^2:ℝ):ℂ) ∈ algebraicClosure ℚ ℂ) :
    (x:ℂ) ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff, Complex.ofReal_pow] at hx
  exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by decide : 0 < 2) hx)

/-- Algebraicity of the complementary modulus. -/
theorem d_algebraic (hm : m ∈ Ioo (0:ℝ) 1) (hm' : (m:ℂ) ∈ algebraicClosure ℚ ℂ) :
    (d m:ℂ) ∈ algebraicClosure ℚ ℂ := by
  apply algebraic_of_sq
  rw [d_sq hm, Complex.ofReal_sub, Complex.ofReal_one]
  exact sub_mem (one_mem _) hm'

/-- Algebraicity of the order-four endpoint. -/
theorem t_algebraic (hm : m ∈ Ioo (0:ℝ) 1) (hm' : (m:ℂ) ∈ algebraicClosure ℚ ℂ) :
    (t m:ℂ) ∈ algebraicClosure ℚ ℂ := by
  rw [t, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
  exact div_mem (one_mem _) (add_mem (one_mem _) (d_algebraic hm hm'))

/-- The coefficient of the first-kind correction is algebraic. -/
theorem correction_algebraic (hm : m ∈ Ioo (0:ℝ) 1) (hm' : (m:ℂ) ∈ algebraicClosure ℚ ℂ) :
    2*(1+(d m:ℂ)) ∈ algebraicClosure ℚ ℂ :=
  mul_mem (by simp) (add_mem (one_mem _) (d_algebraic hm hm'))

/-- An algebraic modulus and endpoint give an algebraic argument on the
entire real arc. -/
theorem tangent_algebraic (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hm' : (m:ℂ) ∈ algebraicClosure ℚ ℂ) (hs' : (s:ℂ) ∈ algebraicClosure ℚ ℂ) :
    ((g m s / g m 0 : ℝ):ℂ) ∈ algebraicClosure ℚ ℂ := by
  have hd := d_algebraic hm hm'
  have hk : (k m s:ℂ) ∈ algebraicClosure ℚ ℂ := by
    apply algebraic_of_sq
    rw [(eq_div_iff (one_sub_pos hm hs.2).ne').mpr (k_sq_mul hm hs)]
    push_cast
    exact div_mem (mul_mem (mul_mem (pow_mem (sub_mem (one_mem _) hd) _) hs')
      (sub_mem (one_mem _) hs')) (sub_mem (one_mem _) (mul_mem hm' hs'))
  rw [tangent_quotient hm hs, ratio]
  push_cast
  exact div_mem (sub_mem (one_mem _) hk) (add_mem (one_mem _) hk)

/-- A real root of the original Selmer quintic exists strictly between
one and two. -/
theorem quintic_root_exists : ∃ a ∈ Ioo (1:ℝ) 2, a^5 - a - 1 = 0 := by
  let f (x : ℝ) := x^5 - x - 1
  have hc : Continuous f :=
    ((continuous_id.pow 5).sub continuous_id).sub continuous_const
  exact intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2) hc.continuousOn
    (show (0:ℝ) ∈ Ioo (f 1) (f 2) by norm_num [f])

/-- The positive argument used in Example 8.5, in the tangent coordinates. -/
def quinticArgument (a : ℝ) : ℝ := g (1/3) (1/(2*a)) / g (1/3) 0

private theorem third_mem : (1/3:ℝ) ∈ Ioo 0 1 := by norm_num

/-- Algebraicity of the parameter used in the strict example. -/
theorem third_algebraic : ((1/3:ℝ):ℂ) ∈ algebraicClosure ℚ ℂ := by
  push_cast
  exact div_mem (one_mem _) (by simp)

/-- The endpoint 1/(2a) descends to the same field as the abscissae in
the family of algebraic samples. -/
theorem quintic_endpoint_algebraic (hp : a^5 - a - 1 = 0) :
    ((1/(2*a):ℝ):ℂ) ∈ algebraicClosure ℚ ℂ := by
  have ha' : (a:ℂ) ∈ algebraicClosure ℚ ℂ := by
    apply mem_algebraicClosure_iff.mpr
    refine ⟨Quintic.poly, Quintic.irreducible.ne_zero, ?_⟩
    simp only [Quintic.poly, map_sub, map_pow, Polynomial.aeval_X, map_one]
    exact_mod_cast hp
  push_cast
  exact div_mem (one_mem _) (mul_mem (by simp) ha')

/-- The real logarithm is taken at a strictly positive number. -/
theorem quintic_argument_pos (ha : 1 < a) : 0 < quinticArgument a := by
  have hs := Ioo_subset_Icc_self (quintic_endpoint ha)
  rw [quinticArgument, tangent_quotient third_mem hs]
  exact ratio_pos third_mem hs

/-- The two endpoints give the displayed normalized logarithmic identity. -/
theorem quintic_integral (ha : 1 < a) :
    4*d (1/3) * P (1/3) (1/(2*a)) (t (1/3)) =
      log (quinticArgument a) + 2*(1+d (1/3))*F (1/3) (1/(2*a)) := by
  have hs := Ioo_subset_Icc_self (quintic_endpoint ha)
  rw [quinticArgument, tangent_quotient third_mem hs]
  exact third_log third_mem hs

/-- Algebraicity in the complex algebraic closure used by the logarithmic
tensor. -/
theorem quintic_argument_algebraic (ha : 1 < a) (hp : a^5 - a - 1 = 0) :
    (quinticArgument a : ℂ) ∈ algebraicClosure ℚ ℂ :=
  tangent_algebraic third_mem (Ioo_subset_Icc_self (quintic_endpoint ha))
    third_algebraic (quintic_endpoint_algebraic hp)

/-- No nonzero integer power of the actual argument is solvable by radicals. -/
theorem quintic_argument_zpow (ha : 1 < a) (hp : a^5 - a - 1 = 0)
    {n : ℤ} (hn : n ≠ 0) : (quinticArgument a : ℂ)^n ∉ solvableByRad ℚ ℂ := by
  refine quintic_tangent_exclusion ha ?_ hn
  apply Quintic.not_radical
  exact_mod_cast hp

/-- In particular the argument itself lies outside the radical field. -/
theorem quintic_argument_not_radical (ha : 1 < a) (hp : a^5 - a - 1 = 0) :
    (quinticArgument a : ℂ) ∉ solvableByRad ℚ ℂ := by
  simpa using quintic_argument_zpow ha hp (by decide : (1:ℤ) ≠ 0)

/-- Existence form of the strict algebraic example, with no parameter or
Galois-group assumptions. -/
theorem quintic_example :
    ∃ a ∈ Ioo (1:ℝ) 2, a^5 - a - 1 = 0 ∧ 0 < quinticArgument a ∧
      (quinticArgument a : ℂ) ∈ algebraicClosure ℚ ℂ ∧
      ∀ n : ℤ, n ≠ 0 → (quinticArgument a : ℂ)^n ∉ solvableByRad ℚ ℂ := by
  obtain ⟨a, ha, hp⟩ := quintic_root_exists
  exact ⟨a, ha, hp, quintic_argument_pos ha.1, quintic_argument_algebraic ha.1 hp,
    fun _ hn ↦ quintic_argument_zpow ha.1 hp hn⟩

end OddZeta.V3.Legendre.Forms.Quarter

#lint+ docBlameThm
