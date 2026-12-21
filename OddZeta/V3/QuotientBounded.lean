module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientEscape
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientBounded · v3.0.0

Uniform quotients §5. Convert the two sequential contradictions into
a finite set of pairs. An even filter acts by one nonzero scalar on
the entire last circle layer.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

open Filter Topology

/-- Abstract origin bound, requiring a positive step but no bound on it. -/
theorem slope_bound (T : ℕ → ℕ → Prop) (hp : ∀ N h, T N h → 0 < h)
    (he : ∀ N h : ℕ → ℕ, (∀ n, T (N n) (h n)) → Tendsto N atTop atTop →
      Tendsto (fun n => (h n : ℂ) / N n) atTop (𝓝 0) → False) :
    ∃ C : ℕ, ∀ N h, T N h → N ≤ C * h := by
  by_contra! hbad
  have hpair : ∀ n : ℕ, ∃ p : ℕ × ℕ, T p.1 p.2 ∧ (n + 1) * p.2 < p.1 := by
    intro n
    obtain ⟨N, h, ht, hl⟩ := hbad (n + 1)
    exact ⟨(N, h), ht, hl⟩
  let p := fun n => Classical.choose (hpair n)
  let N := fun n => (p n).1
  let h := fun n => (p n).2
  have ht : ∀ n, T (N n) (h n) := fun n => (Classical.choose_spec (hpair n)).1
  have hl : ∀ n, (n + 1) * h n < N n := fun n => (Classical.choose_spec (hpair n)).2
  have hn : ∀ n, n < N n := by
    intro n
    have hv := Nat.mul_le_mul_left (n + 1) (hp _ _ (ht n))
    rw [Nat.mul_one] at hv
    exact (Nat.lt_succ_self n).trans (hv.trans_lt (hl n))
  apply he N h ht (tendsto_atTop_mono (fun n => (hn n).le) tendsto_id)
  have hy : Tendsto (fun n => (h n : ℝ) / N n) atTop (𝓝 0) := by
    have hv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hv
    intro n
    rw [← one_div, div_le_div_iff₀ (by exact_mod_cast (Nat.zero_le n).trans_lt (hn n))
      (by exact_mod_cast Nat.succ_pos n), one_mul, mul_comm]
    exact_mod_cast (hl n).le
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hy

/-- If unbounded ratios and unbounded steps at bounded ratios are both
excluded, there are only finitely many pairs. -/
theorem finite_pairs (T : ℕ → ℕ → Prop) (hp : ∀ N h, T N h → 0 < h)
    (he : ∀ N h : ℕ → ℕ, (∀ n, T (N n) (h n)) → Tendsto N atTop atTop →
      Tendsto (fun n => (h n : ℂ) / N n) atTop (𝓝 0) → False)
    (hf : ∀ N h : ℕ → ℕ, (∀ n, T (N n) (h n)) → Tendsto h atTop atTop →
      Slow h (fun n => N n) → False) :
    Set.Finite {p : ℕ × ℕ | T p.1 p.2} := by
  obtain ⟨C, hc⟩ := slope_bound T hp he
  have hbound : ∃ H : ℕ, ∀ N h, T N h → h ≤ H := by
    by_contra! hbad
    have hpair : ∀ n : ℕ, ∃ p : ℕ × ℕ, T p.1 p.2 ∧ n < p.2 := by
      intro n
      obtain ⟨N, h, ht, hl⟩ := hbad n
      exact ⟨(N, h), ht, hl⟩
    let p := fun n => Classical.choose (hpair n)
    let N := fun n => (p n).1
    let h := fun n => (p n).2
    have ht : ∀ n, T (N n) (h n) := fun n => (Classical.choose_spec (hpair n)).1
    have hl : ∀ n, n < h n := fun n => (Classical.choose_spec (hpair n)).2
    apply hf N h ht (tendsto_atTop_mono (fun n => (hl n).le) tendsto_id)
    exact Slow.param N C (Nat.cast_nonneg _) (Eventually.of_forall fun n => by
      exact_mod_cast hc _ _ (ht n))
  obtain ⟨H, hH⟩ := hbound
  apply (Set.finite_Iic (C * H, H)).subset
  rintro ⟨N, h⟩ ht
  have hh := hH N h ht
  exact ⟨(hc N h ht).trans (Nat.mul_le_mul_left C hh), hh⟩

variable {ι : Type*} [Fintype ι] {x : ι → ℚ} {r : ι → ℕ} {h : ℕ} {b : ℂ}

/-- No positive real interior radius meets either circle node after taking powers. -/
theorem product_nonzero (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1)
    (hh : 0 < h) (hb : b ^ 2 = -1) (r : ι → ℕ) :
    (product r (fun i => (x i : ℂ) ^ h)).eval b ≠ 0 := by
  have hn : ‖b‖ = 1 := by
    have he := congrArg norm hb
    rw [norm_pow, norm_neg, norm_one] at he
    exact (sq_eq_one_iff.mp he).resolve_right (by
      intro h
      have h0 := norm_nonneg b
      rw [h] at h0
      exact (by norm_num : ¬(0 : ℝ) ≤ -1) h0)
  rw [product, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  apply sub_ne_zero.mpr
  intro he
  have hz := congrArg norm he
  rw [norm_one, norm_mul, norm_pow, norm_pow, hn, one_pow, mul_one] at hz
  exact (pow_lt_one₀ (norm_nonneg _) (interior_norm (hx i) (hx' i)) hh.ne').ne hz.symm

/-- When all lengths are even the forward filter is a nonzero scalar
modulo the first circle factor. -/
theorem even_filter (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1)
    (hh : 0 < h) (hb : b ^ 2 = -1) (hr : ∀ i, Even (r i)) :
    ∃ e : ℂ, e ≠ 0 ∧ circle ℂ 1 ∣ product r (fun i => (x i : ℂ) ^ h) - C e := by
  refine ⟨_, product_nonzero hx hx' hh hb r, ?_⟩
  rw [one_dvd hb]
  intro t
  rw [eval_sub, eval_C, sub_eq_zero, product, eval_prod, eval_prod]
  apply prod_congr rfl
  intro i _
  rw [eval_sub, eval_sub, eval_one, eval_one, eval_mul, eval_mul, eval_C, eval_pow,
    eval_X, eval_pow, eval_X]
  cases t <;> simp [point, (hr i).neg_pow]

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
