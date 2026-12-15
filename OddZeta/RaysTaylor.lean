module

import Batteries.Tactic.Lint
public import OddZeta.RaysRegular
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.Calculus.Taylor

/-! # OddZeta.RaysTaylor · v0.3.1

Uniform Taylor bounds with a fixed loss polynomial in the delay.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Kernel Set Real

variable {A : ℕ} {f : ℕ → ℝ → ℝ}

/-- Taylor coefficient before restoring the exponential multiplier. -/
def coefficient (A : ℕ) (f : ℕ → ℝ → ℝ) (e i : ℕ) : ℝ :=
  iteratedDeriv i (f e) (point A) / i.factorial

/-- Taylor polynomial centered at the actual ray. -/
def approximation (A : ℕ) (f : ℕ → ℝ → ℝ) (e d : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (d+1), coefficient A f e i * (x-point A)^i

/-- The real exponential at the center restores the original ray normalization. -/
def multiplier (A e : ℕ) : ℝ := exp (e * point A)

namespace Regular

/-- The center belongs to the smooth domain of every member of the family. -/
theorem at_center (H : Regular A f) (e d : ℕ) : ContDiffAt ℝ d (f e) (point A) :=
  ((((H.smooth e).of_le le_top) (point A) (point_pos H.pos))).contDiffAt
    (isOpen_Ioi.mem_nhds (point_pos H.pos))

/-- The scaled Taylor coefficients have purely polynomial delay cost. -/
theorem coefficient_bound (H : Regular A f) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℕ, |multiplier A e * coefficient A f e i| ≤ C*(1+(e:ℝ))^(i+1) := by
  obtain ⟨C,hC,h⟩ := H.localBound i
  refine ⟨C,hC,fun e => ?_⟩
  have h0 := point_pos H.pos
  have he := h e (point A) (by rw [sub_self,abs_zero]; positivity)
  have hp : (1:ℝ) ≤ i.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos i)
  rw [coefficient, multiplier, abs_mul,abs_of_pos (exp_pos _),abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i.factorial)]
  apply (mul_le_mul_of_nonneg_left ((div_le_self (abs_nonneg _) hp).trans he)
    (exp_pos _).le).trans_eq
  rw [exp_neg]
  field_simp

/-- The same uniform bound applies before scaling. -/
theorem raw_bound (H : Regular A f) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℕ, |coefficient A f e i| ≤ C*(1+(e:ℝ))^(i+1) := by
  obtain ⟨C,hC,h⟩ := H.coefficient_bound i
  refine ⟨C,hC,fun e => le_trans ?_ (h e)⟩
  have hp := point_pos H.pos
  rw [abs_mul,multiplier,abs_of_pos (exp_pos _)]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_exp_iff.mpr (by positivity))

/-- The Taylor polynomial admits a fixed global bound for all delays and arguments. -/
theorem poly_bound (H : Regular A f) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : ℕ) (x : ℝ), |approximation A f e d x| ≤
      C*(1+(e:ℝ))^(d+1)*(max 1 |x-point A|)^d := by
  choose C hC hc using H.raw_bound
  refine ⟨∑ i ∈ range (d+1), C i,sum_nonneg (fun i _ => hC i),fun e x => ?_⟩
  rw [approximation, Finset.sum_mul,Finset.sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have hd : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [abs_mul,abs_pow]
  apply mul_le_mul ((hc i e).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) (by omega)) (hC i))) _ (by positivity)
    (mul_nonneg (hC _) (by positivity))
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hd)

/-- Taylor on either orientation of the real line uses the ordinary derivatives
at the center. -/
theorem on_segment (H : Regular A f) (e d : ℕ) {x : ℝ} (hx : point A ≠ x) :
    taylorWithinEval (f e) d (uIcc (point A) x) (point A) x = approximation A f e d x := by
  rw [taylor_within_apply, approximation]
  apply sum_congr rfl
  intro i _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
    (H.at_center e i) left_mem_uIcc, smul_eq_mul, coefficient]
  ring

/-- Lagrange's remainder estimate with constants uniform in the delay. -/
theorem local_remainder (H : Regular A f) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : ℕ) (x : ℝ), |x-point A| ≤ point A/2 →
      |f e x - approximation A f e d x| ≤ C*(1+(e:ℝ))^(d+2)*|x-point A|^(d+1) := by
  obtain ⟨C,hC,h⟩ := H.localBound (d+1)
  refine ⟨C,hC,fun e x hx => ?_⟩
  have hp := point_pos H.pos
  rw [abs_le] at hx
  by_cases he : point A = x
  · subst x
    have ht := taylorWithinEval_self (f e) d (Set.Ioi 0) (point A)
    rw [taylor_within_apply] at ht
    have heq : approximation A f e d (point A) = f e (point A) := by
      rw [← ht]
      apply sum_congr rfl
      intro i _
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioi (show point A ∈ Set.Ioi 0 from hp),
        smul_eq_mul, coefficient]
      ring
    rw [heq,sub_self,abs_zero]
    positivity
  have hb : uIcc (point A) x ⊆ Icc (point A/2) (point A + point A/2) := by
    apply Set.uIcc_subset_Icc <;> constructor <;> linarith
  have hd : uIcc (point A) x ⊆ Set.Ioi 0 :=
    fun y hy => lt_of_lt_of_le (by positivity) (hb hy).1
  have hf : ContDiffOn ℝ ((d:WithTop ℕ∞)+1) (f e) (uIcc (point A) x) :=
    ((H.smooth e).of_le le_top).mono hd
  obtain ⟨t,ht,hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := d) he hf
  have hmem : t ∈ uIcc (point A) x := Ioo_subset_Icc_self ht
  have hlocal : |t-point A| ≤ point A/2 := by
    have hm := hb hmem
    rw [abs_le]
    constructor <;> linarith [hm.1,hm.2]
  have htpos : 0 < t := hd hmem
  have hder := (h e t hlocal).trans
    (mul_le_of_le_one_right (mul_nonneg hC (by positivity))
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  rw [← H.on_segment e d he, hx',abs_div,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (d+1).factorial)]
  exact (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _))).trans
    (mul_le_mul_of_nonneg_right hder (by positivity))


end Regular

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
