module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.LSeries.ZMod
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # Weight one at a root of unity · v3.0.0

A first difference gives an absolutely convergent series, uniformly for
real orders in [1, 2] and arguments in the closed unit disk. Its limits
from larger orders and smaller radii identify the weight-one value
without exchanging any conditionally convergent series.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Filter Finset HurwitzZeta
open scoped Topology ComplexConjugate

/-- Positive reciprocal powers, indexed from denominator one. -/
def term (s : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-s)

/-- The uniform first-difference estimate at the edge of absolute convergence. -/
theorem diff_bound {s : ℝ} (hs : 1 ≤ s) (ht : s ≤ 2) (n : ℕ) :
    |term s n - term s (n + 1)| ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
  let x : ℝ := n + 1
  have hx : 1 ≤ x := by simp [x]
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hy : 0 < x + 1 := by positivity
  have he : term s (n + 1) = (x + 1) ^ (-s) := by simp [term, x]
  have hd : (x + 1) ^ (-s) = x ^ (-s) * (x / (x + 1)) ^ s := by
    rw [Real.rpow_neg hy.le, Real.rpow_neg hx'.le, Real.div_rpow hx'.le hy.le,
      div_eq_mul_inv, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hx' s).ne']
  have hw : 0 ≤ term s n - term s (n + 1) := by
    rw [he]
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hx' (by linarith) (by linarith))
  have h1 : x ^ (-s) ≤ 1 / x := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hs)
  have h2 : (x / (x + 1)) ^ (2 : ℕ) ≤ (x / (x + 1)) ^ s := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one hy).mpr (by linarith)) ht
  have h3 : 1 - (x / (x + 1)) ^ s ≤ 2 / x := by
    calc
      _ ≤ 2 * (1 - x / (x + 1)) := by nlinarith [sq_nonneg (1 - x / (x + 1))]
      _ = 2 / (x + 1) := by field_simp; ring
      _ ≤ 2 / x := div_le_div_of_nonneg_left (by norm_num) hx' (by linarith)
  rw [abs_of_nonneg hw, he, hd]
  change x ^ (-s) - x ^ (-s) * _ ≤ 2 * (1 / x ^ 2)
  calc
    _ = x ^ (-s) * (1 - (x / (x + 1)) ^ s) := by ring
    _ ≤ (1 / x) * (2 / x) := mul_le_mul_of_nonneg_left h3 (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right h1 (by positivity))
    _ = 2 * (1 / x ^ 2) := by ring

/-- First difference of the series, absolutely summable even at order one. -/
def tail (z : ℂ) (s : ℝ) (n : ℕ) : ℂ :=
  z ^ (n + 2) * ((term s n - term s (n + 1) : ℝ) : ℂ)

/-- Telescoping in the region of absolute convergence. -/
theorem tail_eq {z r : ℂ} {s : ℝ}
    (h : HasSum (fun n : ℕ => z ^ (n + 1) * (term s n : ℂ)) r) :
    ∑' n, tail z s n = z - (1 - z) * r := by
  have hh := (h.mul_left z).sub ((hasSum_nat_add_iff' 1).mpr h)
  have hr : z * r - (r - ∑ i ∈ range 1, z ^ (i + 1) * (term s i : ℂ)) =
      z - (1 - z) * r := by
    simp [term]
    ring
  rw [← hr]
  apply HasSum.tsum_eq
  apply hh.congr_fun
  intro n
  rw [tail, Complex.ofReal_sub, mul_sub, pow_succ z (n + 1)]
  ring

/-- Tannery's theorem at the corner of the two parameters, order and radius. -/
theorem tail_limit {α : Type} {l : Filter α} {z : α → ℂ} {s : α → ℝ} {w : ℂ}
    (hz : Tendsto z l (𝓝 w)) (hs : Tendsto s l (𝓝 1))
    (hl : ∀ᶠ x in l, ‖z x‖ ≤ 1 ∧ 1 ≤ s x ∧ s x ≤ 2) :
    Tendsto (fun x => ∑' n, tail (z x) (s x) n) l (𝓝 (∑' n, tail w 1 n)) := by
  have hb : Summable (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1) ^ 2)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using h.mul_left 2
  refine tendsto_tsum_of_dominated_convergence (f := fun x n => tail (z x) (s x) n)
    (g := tail w 1) hb ?_ ?_
  · have ht (n : ℕ) : Tendsto (fun x => term (s x) n) l (𝓝 (term 1 n)) := by
      exact tendsto_const_nhds.rpow hs.neg (.inl (by positivity : (n : ℝ) + 1 ≠ 0))
    intro n
    exact (hz.pow (n + 2)).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((ht n).sub (ht (n + 1))))
  · filter_upwards [hl] with x hx n
    rw [tail, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hx.1)).trans
      (diff_bound hx.2.1 hx.2.2 n)

/-- Radius strictly inside the unit disk, at the logarithmic weight. -/
theorem tail_disk {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' n, tail z 1 n = z - (1 - z) * (-Complex.log (1 - z)) := by
  apply tail_eq
  apply (Complex.hasSum_taylorSeries_neg_log' hz).congr_fun
  intro n
  simp only [term, Real.rpow_neg_one, Complex.ofReal_inv, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, div_eq_mul_inv]

/-- At any point on the unit circle except 1, the principal logarithm
of the complementary argument is continuous. -/
theorem one_sub_slit {z : ℂ} (hz : ‖z‖ = 1) (hn : z ≠ 1) :
    1 - z ∈ Complex.slitPlane := by
  have hr : 0 ≤ (1 - z).re := by
    rw [Complex.sub_re, Complex.one_re]
    exact sub_nonneg.mpr ((Complex.re_le_norm z).trans_eq hz)
  exact Complex.mem_slitPlane_iff_arg.mpr
    ⟨fun h => (Complex.arg_eq_pi_iff.mp h).1.not_ge hr, sub_ne_zero.mpr hn.symm⟩

/-- Continuation of the absolutely convergent first difference to the unit circle. -/
theorem tail_circle {z : ℂ} (hz : ‖z‖ = 1) (hn : z ≠ 1) :
    ∑' n, tail z 1 n = z - (1 - z) * (-Complex.log (1 - z)) := by
  let l := 𝓝[<] (1 : ℝ)
  let f := fun t : ℝ => (t : ℂ) * z
  have hf : Tendsto f l (𝓝 z) := by
    have he : Tendsto (fun t : ℝ => (t : ℂ)) l (𝓝 ((1 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt.tendsto
    simpa only [Complex.ofReal_one, one_mul] using he.mul_const z
  have hlt : ∀ᶠ t in l, ‖f t‖ < 1 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with t ht ht'
    simpa only [f, norm_mul, Complex.norm_of_nonneg ht'.le, hz, mul_one] using
      (show t < 1 from ht)
  have hs : Tendsto (fun _ : ℝ => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have hlim := tail_limit hf hs (hlt.mono fun _ h => ⟨h.le, le_rfl, by norm_num⟩)
  have hc := tendsto_const_nhds (x := (1 : ℂ)) |>.sub hf
  have ht := hf.sub (hc.mul (hc.clog (one_sub_slit hz hn)).neg)
  exact tendsto_nhds_unique (hlim.congr' (hlt.mono fun _ h => tail_disk h)) ht

variable {f : ℕ} [NeZero f]

/-- The circular Dirichlet series in a real order above one, indexed from one. -/
theorem circle_series (a : ZMod f) {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => ZMod.stdAddChar a ^ (n + 1) * (term s n : ℂ))
      (expZeta (ZMod.toAddCircle a) s) := by
  have hs' : 1 < (s : ℂ).re := hs
  have hn : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'
  have h := (hasSum_nat_add_iff' 1).mpr
    (hasSum_expZeta_of_one_lt_re ((a.val : ℝ) / f) hs')
  simp only [sum_range_one, Nat.cast_zero, Complex.zero_cpow hn, div_zero, sub_zero] at h
  rw [ZMod.toAddCircle_apply]
  apply h.congr_fun
  intro n
  rw [term, Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1), Complex.ofReal_inv,
    Complex.ofReal_cpow (by positivity), ← div_eq_mul_inv, ZMod.stdAddChar_apply,
    ZMod.toCircle_apply, ← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

/-- Boundary value from the side of the Dirichlet series.
The pole index is explicitly excluded. -/
theorem tail_order {a : ZMod f} (ha : a ≠ 0) :
    ∑' n, tail (ZMod.stdAddChar a) 1 n =
      ZMod.stdAddChar a - (1 - ZMod.stdAddChar a) * expZeta (ZMod.toAddCircle a) 1 := by
  let l := 𝓝[>] (1 : ℝ)
  have hk : ZMod.toAddCircle a ≠ 0 := fun h => ha (ZMod.toAddCircle_eq_zero.mp h)
  have hz : Tendsto (fun _ : ℝ => ZMod.stdAddChar a) l (𝓝 (ZMod.stdAddChar a)) :=
    tendsto_const_nhds
  have hs : Tendsto (fun s : ℝ => s) l (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hgt : ∀ᶠ t in l, 1 < t := self_mem_nhdsWithin
  have hlim := tail_limit hz hs (by
    filter_upwards [hgt, (eventually_lt_nhds (one_lt_two : (1 : ℝ) < 2)).filter_mono
      nhdsWithin_le_nhds] with t ht ht'
    exact ⟨(Circle.norm_coe _).le, ht.le, ht'.le⟩)
  have hc : Tendsto (fun t : ℝ => (t : ℂ)) l (𝓝 1) := by
    simpa only [Complex.ofReal_one, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hs
  have hE := (differentiableAt_expZeta _ _ (.inr hk)).continuousAt.tendsto.comp hc
  have ht := hz.sub ((tendsto_const_nhds (x := (1 : ℂ)) |>.sub hz).mul hE)
  exact tendsto_nhds_unique (hlim.congr' (hgt.mono fun _ h => tail_eq (circle_series a h))) ht

/-- The complete weight-one identity, including its specified branch. -/
theorem expZeta_one {a : ZMod f} (ha : a ≠ 0) :
    expZeta (ZMod.toAddCircle a) 1 = -Complex.log (1 - ZMod.stdAddChar a) := by
  have hn : ZMod.stdAddChar a ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := f)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne ha
  have h := (tail_order ha).symm.trans (tail_circle (Circle.norm_coe _) hn)
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn.symm)
  linear_combination -h

end OddZeta.V3.Character

#lint+ docBlameThm

