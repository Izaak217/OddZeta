module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreQuinticDyadic
public import OddZeta.V3.LegendreQuarter
public import OddZeta.V3.LegendreCriteria
public import OddZeta.V3.LegendreRank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreQuinticDyadicRank · v3.0.4

On the scaled model the endpoint X_t and the pole S_t differ by Q.
Their common double is the nonzero branch point (1,0). Rationalizing
the two marked paths in Example 8.5 leaves exactly the direction of s.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.QuinticDyadic

open WeierstrassCurve Forms.Abel Forms.Quarter Set TensorProduct

variable {m : ℝ}

/-- The positive real endpoint X_t in scaled coordinates. -/
def quarterEndpoint (hm : m ∈ Ioo (0:ℝ) 1) : RealPoints m :=
  affine hm (endpoint_sq hm (t_mem hm))

/-- The pole S_t with coordinates (1+d,−d(1+d)) in the monic model. -/
def quarterPole (hm : m ∈ Ioo (0:ℝ) 1) : RealPoints m :=
  .some (1+d m) (-d m*(1+d m)) (by
    let := real_elliptic hm
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
    simp [realCurve, WeierstrassCurve.toAffine]
    linear_combination d m * (1 + d m) * d_sq hm)

/-- The common double of the two order-four points. -/
def branch (hm : m ∈ Ioo (0:ℝ) 1) : RealPoints m :=
  .some 1 0 (by
    let := real_elliptic hm
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
    simp [realCurve, WeierstrassCurve.toAffine])

/-- Addition of Q moves the positive real endpoint to the pole. -/
theorem endpoint_add_origin (hm : m ∈ Ioo (0:ℝ) 1) :
    quarterEndpoint hm + origin hm = quarterPole hm := by
  let W := (realCurve m).toAffine
  have hx := (mul_pos hm.1 (t_mem hm).1).ne'
  have hs : W.slope (m*t m) 0 (m*Forms.y m (t m)) 0 = d m := by
    rw [Affine.slope_of_X_ne hx, sub_zero, sub_zero, y_t hm, div_eq_iff hx]
    ring
  have hX : W.addX (m*t m) 0 (d m) = 1+d m := by
    simp [W, Affine.addX, realCurve, mt hm]
    linarith [d_sq hm]
  rw [quarterEndpoint, affine, origin, Affine.Point.add_of_X_ne hx, quarterPole,
    Affine.Point.some.injEq, hs]
  refine ⟨hX, ?_⟩
  rw [Affine.addY, Affine.negAddY, hX]
  simp [Affine.negY, realCurve, WeierstrassCurve.toAffine, y_t hm]
  ring

/-- The path displacement R_t equals the pole S_t because Q is its own negative. -/
theorem marked_eq_pole (hm : m ∈ Ioo (0:ℝ) 1) :
    Forms.Abel.marked hm (t m) = quarterPole hm := by
  have hQ : -origin hm = origin hm := by
    rw [origin, Affine.Point.neg_some, Affine.Point.some.injEq]
    simp [Affine.negY, realCurve, WeierstrassCurve.toAffine]
  rw [marked_eq hm (t_mem hm), sub_eq_add_neg, hQ]
  exact endpoint_add_origin hm

private theorem pole_not_vertical (hm : m ∈ Ioo (0:ℝ) 1) :
    -d m*(1+d m) ≠ (realCurve m).toAffine.negY (1+d m) (-d m*(1+d m)) := by
  have hd := d_pos hm
  have hp : 0 < d m*(1+d m) := by positivity
  simp [Affine.negY, realCurve, WeierstrassCurve.toAffine]
  linarith

/-- Slope of the tangent at the actual pole. -/
theorem pole_slope (hm : m ∈ Ioo (0:ℝ) 1) :
    (realCurve m).toAffine.slope (1+d m) (1+d m) (-d m*(1+d m)) (-d m*(1+d m)) =
      -(1+d m) := by
  rw [Affine.slope_of_Y_ne rfl (pole_not_vertical hm),
    div_eq_iff (sub_ne_zero.mpr (pole_not_vertical hm))]
  simp [Affine.negY, realCurve, WeierstrassCurve.toAffine]
  linear_combination -(1 + 2*d m) * d_sq hm

/-- The tangent at the pole meets the cubic again at (1,0). -/
theorem double_pole (hm : m ∈ Ioo (0:ℝ) 1) :
    (2:ℕ) • quarterPole hm = branch hm := by
  have hX : (realCurve m).toAffine.addX (1+d m) (1+d m) (-(1+d m)) = 1 := by
    simp [Affine.addX, realCurve, WeierstrassCurve.toAffine]
    linear_combination d_sq hm
  rw [two_smul, quarterPole, Affine.Point.add_self_of_Y_ne (pole_not_vertical hm),
    branch, Affine.Point.some.injEq, pole_slope hm]
  refine ⟨hX, ?_⟩
  rw [Affine.addY, Affine.negAddY, hX]
  simp [Affine.negY, realCurve, WeierstrassCurve.toAffine]
  ring

/-- The endpoint X_t has the same double, although its coordinates differ. -/
theorem double_endpoint (hm : m ∈ Ioo (0:ℝ) 1) :
    (2:ℕ) • quarterEndpoint hm = branch hm := by
  have hQ : (2:ℕ) • origin hm = 0 := by
    rw [two_smul, origin]
    apply Affine.Point.add_self_of_Y_eq
    simp [Affine.negY, realCurve, WeierstrassCurve.toAffine]
  rw [← double_pole hm, ← endpoint_add_origin hm, nsmul_add, hQ, add_zero]

private theorem order_four (hm : m ∈ Ioo (0:ℝ) 1) {P : RealPoints m}
    (h : (2:ℕ) • P = branch hm) : addOrderOf P = 4 := by
  apply addOrderOf_eq_prime_pow (p := 2) (n := 1)
  · rw [pow_one, h]
    exact Affine.Point.some_ne_zero _
  rw [pow_succ, pow_one, mul_smul, h, two_smul, branch]
  apply Affine.Point.add_self_of_Y_eq
  simp [Affine.negY, realCurve, WeierstrassCurve.toAffine]

/-- Exact order of the pole S_t. -/
theorem pole_order (hm : m ∈ Ioo (0:ℝ) 1) :
    addOrderOf (quarterPole hm) = 4 := order_four hm (double_pole hm)

/-- Exact order of the positive endpoint X_t. -/
theorem endpoint_order (hm : m ∈ Ioo (0:ℝ) 1) :
    addOrderOf (quarterEndpoint hm) = 4 := order_four hm (double_endpoint hm)

/-- Exact order of the marked displacement R_t. -/
theorem marked_order (hm : m ∈ Ioo (0:ℝ) 1) :
    addOrderOf (Forms.Abel.marked hm (t m)) = 4 := by
  rw [marked_eq_pole hm, pole_order hm]

/-- Rationalization kills exactly the finite-order marked displacements. -/
theorem rationalPoint_zero_iff (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    rationalPoint hm u = 0 ↔ IsOfFinAddOrder (Forms.Abel.marked hm u) := by
  change (TensorProduct.mk ℤ ℚ (RealPoints m) 1) (Forms.Abel.marked hm u) = 0 ↔ _
  rw [IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ), isOfFinAddOrder_iff_zsmul_eq_zero]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n.val, nonZeroDivisors.coe_ne_zero n, hn⟩
  rintro ⟨n, hn, hz⟩
  exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, hz⟩

/-- The quarter-period contributes no direction to the point rank. -/
theorem quarter_rational_zero (hm : m ∈ Ioo (0:ℝ) 1) :
    rationalPoint hm (t m) = 0 := by
  rw [rationalPoint_zero_iff, ← addOrderOf_pos_iff, marked_order hm]
  decide

/-- The quintic endpoint supplies a nonzero vector in the rationalized group. -/
theorem quintic_rational_ne {a : ℝ} (ha : a^5 - a - 1 = 0) (ha1 : 1 < a) :
    rationalPoint (m := 1/3) (by norm_num) (1/(2*a)) ≠ 0 :=
  fun h ↦ marked_infinite ha ha1 ((rationalPoint_zero_iff _ _).mp h)

/-- In the ordered list (s,t), the singleton s spans the whole rational point space. -/
theorem pair_span (a : ℝ) (hm : (1/3:ℝ) ∈ Ioo 0 1) :
    Submodule.span ℚ (Set.range (rationalPoint hm ∘ ![1/(2*a), t (1/3)])) =
      Submodule.span ℚ {rationalPoint hm (1/(2*a))} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span (Set.mem_singleton _)
    change rationalPoint hm (t (1/3)) ∈ _
    rw [quarter_rational_zero hm]
    exact Submodule.zero_mem _
  exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨0, rfl⟩)

/-- The point rank in the strict example is exactly one, with basis at s. -/
theorem pair_rank {a : ℝ} (ha : a^5 - a - 1 = 0) (ha1 : 1 < a) :
    pointRank (m := 1/3) (by norm_num) ![1/(2*a), t (1/3)] = 1 := by
  rw [pointRank, pair_span]
  exact finrank_span_singleton (quintic_rational_ne ha ha1)

/-- The rational model with parameter 1/3 has a nonintegral j-invariant. -/
theorem third_j_nonintegral :
    letI := elliptic (p := 3) (by decide)
    ¬IsIntegral ℤ (curve 3).j :=
  j_not_integral (p := 3) (by decide) (by decide)

/-- Specialization of the existing criterion. The implication from CM to
integral j is the classical input carried by H. -/
theorem third_nonCM {CM : WeierstrassCurve ℚ → Prop}
    {Isogenous : WeierstrassCurve ℚ → WeierstrassCurve ℚ → Prop}
    (H : Criteria CM Isogenous) : ¬CM (curve 3) :=
  H.nonCM (p := 3) (by decide) (by decide)

end OddZeta.V3.Legendre.QuinticDyadic

#lint+ docBlameThm
