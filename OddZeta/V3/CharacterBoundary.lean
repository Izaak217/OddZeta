module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterDifference
public import OddZeta.V3.CharacterFourier
public import OddZeta.V3.LerchCrossPrime
public import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Ordinary sums on the boundary of the Lerch disk · v3.0.0

At order one all limits are taken through ordinary initial segments.
Summability is invoked only for a first difference, or for orders
strictly larger than one. Finite Fourier transformation then gives the
actual Dirichlet values without any rearrangement of a conditional sum.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Filter Finset HurwitzZeta DirichletCharacter Lerch
open scoped Topology

/-- An ordinary boundary sum, with coefficients indexed from zero
and denominators starting at one. -/
def HasBoundarySum (c : ℕ → ℂ) (k : ℕ) (z : ℂ) : Prop :=
  Tendsto (fun N : ℕ => ∑ n ∈ range N, c n / ((n : ℂ) + 1)^k) atTop (𝓝 z)

/-- Uniqueness for ordered partial sums, including conditional limits. -/
theorem HasBoundarySum.unique {c : ℕ → ℂ} {k : ℕ} {u v : ℂ}
    (hu : HasBoundarySum c k u) (hv : HasBoundarySum c k v) : u = v :=
  tendsto_nhds_unique hu hv

/-- The first difference is absolutely summable all the way to the unit circle. -/
theorem tail_summable {z : ℂ} (hz : ‖z‖ = 1) : Summable (tail z 1) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (by decide : 1 < 2))
  have hb : Summable (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1)^2)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using h.mul_left 2
  apply Summable.of_norm_bounded hb
  intro n
  rw [tail, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact diff_bound le_rfl (by norm_num) n

/-- The last term of the finite summation by parts. -/
def edge (z : ℂ) (n : ℕ) := z^(n+1) / ((n : ℂ)+1)

/-- Identity on each individual segment, before passing to a limit. -/
theorem tail_segment (z : ℂ) (N : ℕ) :
    ∑ n ∈ range N, tail z 1 n =
      z - (1-z) * (∑ n ∈ range N, edge z n) - edge z N := by
  have he (n : ℕ) : tail z 1 n = z * edge z n - edge z (n+1) := by
    simp only [tail, term, Real.rpow_neg_one, Complex.ofReal_sub, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, edge, Nat.cast_add,
      Nat.cast_one, div_eq_mul_inv, pow_succ]
    ring
  induction N with
  | zero => simp [edge]
  | succ N ih => rw [sum_range_succ, ih, sum_range_succ, he]; ring

/-- The last term has norm exactly the reciprocal of the denominator. -/
theorem edge_zero {z : ℂ} (hz : ‖z‖ = 1) : Tendsto (edge z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hu : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  apply hu.congr'
  filter_upwards with n
  rw [edge, norm_div, norm_pow, hz, one_pow, one_div,
    ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_of_nonneg (by positivity)]

variable {f : ℕ} [NeZero f]

/-- A nontrivial additive character has the claimed ordinary boundary
limit, obtained from finite summation by parts. -/
theorem phase_boundary {a : ZMod f} (ha : a ≠ 0) :
    HasBoundarySum (fun n => ZMod.stdAddChar a ^ (n+1)) 1
      (expZeta (ZMod.toAddCircle a) 1) := by
  let z := ZMod.stdAddChar a
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hn : 1-z ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => ha (ZMod.injective_stdAddChar
      (h.symm.trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have hh := (tail_summable hz).hasSum.tendsto_sum_nat
  have hu := ((tendsto_const_nhds (x := z)).sub (hh.add (edge_zero hz))).div_const (1-z)
  have he : ∑' n, tail z 1 n = z - (1-z) * expZeta (ZMod.toAddCircle a) 1 := tail_order ha
  rw [he, add_zero, sub_sub_cancel, mul_div_cancel_left₀ _ hn] at hu
  apply hu.congr'
  filter_upwards with N
  rw [tail_segment, sub_add_cancel, sub_sub_cancel, mul_div_cancel_left₀ _ hn]
  simp only [edge, z, pow_one]

/-- Primitive analytic Fourier identity at one. The assumption excludes
the trivial character, and no parity assumption is necessary. -/
theorem analytic_one {χ : DirichletCharacter ℂ f} (hχ : χ.IsPrimitive) (hn : χ ≠ 1) :
    ∑ a : (ZMod f)ˣ, χ⁻¹ a * expZeta (ZMod.toAddCircle a.val) 1 =
      gauss χ * χ.LFunction 1 := by
  have : Nontrivial (ZMod f) := ZMod.nontrivial_iff.mpr fun e => hn (χ.level_one' e)
  have hh (a : (ZMod f)ˣ) :=
    ZMod.LFunction_stdAddChar_eq_expZeta a.val 1 (.inl a.isUnit.ne_zero)
  simp_rw [← hh]
  unfold LFunction ZMod.LFunction
  simp_rw [← mul_assoc, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  calc
    _ = (∑ a : (ZMod f)ˣ, χ⁻¹ a * ZMod.stdAddChar (k * a.val)) *
        ((f : ℂ) ^ (-(1 : ℂ)) * hurwitzZeta (ZMod.toAddCircle k) 1) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro a _
          rw [mul_comm k a.val]
          ring
    _ = _ := by rw [gauss_frequency hχ]; ring

/-- The finite Fourier coefficient of the shifted sequence. -/
theorem shifted_frequency {χ : DirichletCharacter ℂ f} (hχ : χ.IsPrimitive) (n : ℕ) :
    ∑ a : (ZMod f)ˣ, χ⁻¹ a * ZMod.stdAddChar a.val ^ (n+1) = χ (n+1) * gauss χ := by
  simpa only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
    gauss_frequency hχ ((n : ZMod f)+1)

/-- Boundary value for all primitive nonprincipal characters, even or odd. -/
theorem boundary_one {χ : DirichletCharacter ℂ f} (hχ : χ.IsPrimitive) (hn : χ ≠ 1) :
    HasBoundarySum (fun n => χ (n+1)) 1 (χ.LFunction 1) := by
  have : Nontrivial (ZMod f) := ZMod.nontrivial_iff.mpr fun e => hn (χ.level_one' e)
  have h (a : (ZMod f)ˣ) :
      Tendsto (fun N : ℕ => χ⁻¹ a * ∑ n ∈ range N,
        ZMod.stdAddChar a.val ^ (n+1) / ((n : ℂ)+1)^1) atTop
        (𝓝 (χ⁻¹ a * expZeta (ZMod.toAddCircle a.val) 1)) := by
    have ht := phase_boundary a.isUnit.ne_zero
    unfold HasBoundarySum at ht
    exact ht.const_mul _
  have hu := (tendsto_finsetSum univ (fun a _ => h a)).div_const (gauss χ)
  rw [analytic_one hχ hn, mul_div_cancel_left₀ _ (gauss_ne hχ)] at hu
  apply hu.congr'
  filter_upwards with N
  simp_rw [mul_sum, ← mul_div_assoc]
  rw [sum_comm]
  simp_rw [← sum_div, shifted_frequency hχ, mul_div_right_comm, ← sum_mul,
    mul_div_cancel_right₀ _ (gauss_ne hχ)]

/-- Above order one the shifted ordinary partial sums are those of an
absolutely convergent Dirichlet series. -/
theorem boundary_higher (χ : DirichletCharacter ℂ f) {k : ℕ} (hk : 1 < k) :
    HasBoundarySum (fun n => χ (n+1)) k (χ.LFunction k) := by
  have hs : 1 < (k : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast hk
  have h := (hasSum_nat_add_iff' 1).mpr (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
  rw [sum_range_one, LSeries.term_zero, sub_zero, ← LFunction_eq_LSeries χ hs] at h
  apply h.tendsto_sum_nat.congr'
  filter_upwards with N
  apply sum_congr rfl
  intro n _
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero _), Complex.cpow_natCast, Nat.cast_succ,
    Nat.cast_succ]

/-- Each actual primitive coordinate is its ordinary boundary limit. -/
theorem Index.boundary (i : Index) :
    HasBoundarySum (fun n => i.χ (n+1)) i.j i.value := by
  by_cases hw : i.j = 1
  · have h := boundary_one i.prim (i.regular.resolve_right (not_not.mpr hw))
    rwa [Index.value, hw, Nat.cast_one]
  · exact boundary_higher i.χ (lt_of_le_of_ne i.hj (Ne.symm hw))

/-- At every cutoff the order-one negative-discriminant sum is exactly
the Leibniz partial sum, with the interleaved zero terms removed. -/
theorem chiFour_segment (N : ℕ) :
    ∑ n ∈ range N, chiFour (n+1) / ((n : ℂ)+1)^1 =
      ∑ k ∈ range ((N+1)/2), (-1 : ℂ)^k / (2*(k : ℂ)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    obtain ⟨k,hk⟩ : ∃ k, N = k * 2 ∨ N = k * 2 + 1 := ⟨N/2, by omega⟩
    rcases hk with rfl | rfl
    · rw [show (k*2+1)/2 = k by omega, show (k*2+1+1)/2 = k+1 by omega, sum_range_succ,
        show ((k*2 : ℕ) : ZMod 4) + 1 = ((k*2+1 : ℕ) : ZMod 4) by simp,
        chiFour_odd, pow_one, Nat.cast_mul, Nat.cast_ofNat, mul_comm (k : ℂ)]
    · rw [show (k*2+1+1)/2 = k+1 by omega, show (k*2+1+1+1)/2 = k+1 by omega,
        show ((k*2+1 : ℕ) : ZMod 4) + 1 = (((k+1)*2 : ℕ) : ZMod 4) by push_cast; ring,
        chiFour_even, zero_div, add_zero]

/-- The boundary profile for the pure Tate coordinate at order one. -/
theorem chiFour_boundary :
    HasBoundarySum (fun n => chiFour (n+1)) 1 ((Real.pi : ℂ)/4) := by
  have hh : Tendsto (fun N : ℕ => (N+1)/2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n*2)] with k hk
    omega
  have hu := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Real.tendsto_sum_pi_div_four.comp hh)
  rw [Complex.ofReal_div, Complex.ofReal_ofNat] at hu
  apply hu.congr'
  filter_upwards with N
  rw [chiFour_segment]
  simp [Function.comp_def]

/-- The same value for the analytic Dirichlet L-function. -/
theorem chiFour_one : chiFour.LFunction 1 = (Real.pi : ℂ)/4 := by
  have hn : chiFour ≠ 1 := by
    intro h
    have he := chiFour_odd 1
    rw [show ((1 * 2 + 1 : ℕ) : ZMod 4) = -1 by decide, h,
      MulChar.one_apply isUnit_one.neg, pow_one] at he
    norm_num at he
  exact (boundary_one chiFour_primitive hn).unique chiFour_boundary

end OddZeta.V3.Character

#lint+ docBlameThm

