module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSeriesOracle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixQuadrature · v3.0.0

A finite rational rule for the integral of a Lipschitz function.
The program only sees a bound and rational approximations at rational nodes.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Oracle

/-- Absolute error at a rational node t with precision request k. -/
def Nodes (f : ℝ → ℝ) (g : ℚ → ℕ → ℚ) : Prop :=
  ∀ t : ℚ, 0 ≤ t → t ≤ 1 → ∀ k : ℕ, 0 < k →
    |f t - g t k| ≤ 1/(k:ℝ)

/-- A one-sided ordering of the two arguments is enough for the left rule. -/
def Lipschitz (f : ℝ → ℝ) (L : ℕ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ L*(y-x)

/-- Use 4Ld left endpoints with requested absolute precision 1/(4d). -/
def quad (L : ℕ) (g : ℚ → ℕ → ℚ) : Enclosure :=
  around fun d =>
    let N := 4*L*d
    (∑ i ∈ range N, g ((i:ℚ)/N) (4*d))/N

variable {L d N : ℕ} {f : ℝ → ℝ} {g : ℚ → ℕ → ℚ}

/-- Uniform estimate on one interval of the finite partition. -/
theorem cell (hL : 0 < L) (hd : 0 < d) (hN : N = 4*L*d)
    (hc : Continuous f) (hl : Lipschitz f L) (hg : Nodes f g)
    {i : ℕ} (hi : i < N) :
    |(∫ t in (i:ℝ)/N..((i+1:ℕ):ℝ)/N, f t) - (g ((i:ℚ)/N) (4*d):ℝ)/N| ≤
      1/(2*d:ℝ)*(1/(N:ℝ)) := by
  have hNp : 0 < N := by omega
  let a := (i:ℝ)/N
  let b := ((i+1:ℕ):ℝ)/N
  let v := (g ((i:ℚ)/N) (4*d):ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : b ≤ 1 := by
    unfold b
    rw [div_le_iff₀ (by positivity : (0:ℝ)<N),one_mul]
    exact_mod_cast hi
  have hba : b-a = 1/(N:ℝ) := by
    unfold a b
    push_cast
    ring
  have hab : a ≤ b := sub_nonneg.mp (by rw [hba]; positivity)
  have hv : |f a - v| ≤ 1/(4*d:ℝ) := by
    have h := hg ((i:ℚ)/N) (by positivity) (by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast hi.le) (4*d) (by positivity)
    simpa only [Rat.cast_div,Rat.cast_natCast,Nat.cast_mul,Nat.cast_ofNat] using h
  have he (t : ℝ) (ht : t ∈ Set.uIoc a b) : ‖f t-v‖ ≤ 1/(2*d:ℝ) := by
    rw [Set.uIoc_of_le hab] at ht
    have ht' := ht.2.trans hb
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |f t - f a| + |f a-v| := abs_sub_le _ _ _
      _ ≤ L*(t-a) + 1/(4*d:ℝ) := add_le_add (hl a t ha ht.1.le ht') hv
      _ ≤ L*(b-a) + 1/(4*d:ℝ) := by gcongr; exact ht.2
      _ = 1/(2*d:ℝ) := by rw [hba,hN]; push_cast; field_simp; ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable a b) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,hba,
    abs_of_pos (by positivity : 0 < 1/(N:ℝ)),one_div,mul_comm _ v,← div_eq_mul_inv] at h
  simpa only [one_div] using h

/-- The Lipschitz and rational sampling errors are each at most one
quarter of the requested bracket width. -/
theorem quad_valid (hL : 0 < L) (hc : Continuous f)
    (hl : Lipschitz f L) (hg : Nodes f g) :
    Brackets (∫ t in (0:ℝ)..1, f t) (quad L g) := by
  apply around_valid
  intro d hd
  let N := 4*L*d
  have hN : 0 < N := by unfold N; positivity
  let a := fun i : ℕ => (i:ℝ)/N
  have he : (∑ i ∈ range N, ∫ t in a i..a (i+1), f t) =
      ∫ t in (0:ℝ)..1, f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hc.intervalIntegrable _ _)]
    simp [a,hN.ne']
  change |(∫ t in (0:ℝ)..1, f t) -
    (((∑ i ∈ range N, g ((i:ℚ)/N) (4*d))/N:ℚ):ℝ)| ≤ _
  rw [← he,Rat.cast_div,Rat.cast_natCast,Rat.cast_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range N, 1/(2*d:ℝ)*(1/(N:ℝ)) := by
      exact sum_le_sum fun _ hi => cell hL hd rfl hc hl hg (mem_range.mp hi)
    _ = 1/(2*d:ℝ) := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp

end Oracle

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
