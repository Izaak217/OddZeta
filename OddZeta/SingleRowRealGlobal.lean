module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowGlobal
public import OddZeta.SingleRowReal
/-! # OddZeta.SingleRowRealGlobal · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter Kernel

/-- A finite, explicit logarithmic bound on the ray grid. -/
theorem grid_log_bound {A n : ℕ} (hA : 0<A) (hn : 0<n) :
    |log (grid A n) - gridRate A * n| ≤ 6*log ((A+2)*n:ℕ) := by
  have h₁ := Witness.bin_finite (by omega : 2≤A+1) hn
  have h₂ := Witness.bin_finite (by decide : 2≤2) hn
  rw [binRate_two] at h₂
  have hy := Nat.mul_pos hA hn
  have h₀ : 0 ≤ log ((A*n:ℕ):ℝ) := log_nonneg (Nat.one_le_cast.mpr hy)
  have h₃ : ∀ m : ℕ, 0<m → m≤(A+2)*n → log m ≤ log ((A+2)*n:ℕ) :=
    fun m hm hlo => log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hlo)
  have h₄ := h₃ (2*n+1) (by omega) (by rw [Nat.add_mul]; omega)
  have h₅ := h₃ ((A+1)*n+1) (by omega) (by rw [Nat.add_mul,Nat.add_mul]; omega)
  have h₆ := h₃ (A*n) hy (by rw [Nat.add_mul]; omega)
  have h₇ := h₃ 2 (by decide) (by rw [Nat.add_mul]; omega)
  rw [Nat.cast_ofNat] at h₇
  have h₈ := log_nonneg (show (1:ℝ)≤2 by norm_num)
  have hb := Nat.choose_pos (show n ≤ (A+1)*n by rw [Nat.succ_mul]; omega)
  have hc := Nat.choose_pos (show n ≤ 2*n by omega)
  have hw := base_pos n hy
  rw [grid,log_div (Nat.cast_ne_zero.mpr hw.ne') (by norm_num),
    base,← two_mul,show n+A*n=(A+1)*n by rw [Nat.succ_mul]; omega,
    Nat.cast_mul ((2*n).choose n),Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,
    Nat.cast_mul (A*n),log_mul (by positivity) (by positivity),gridRate,Nat.cast_ofNat,abs_le]
  constructor <;> linarith only [h₀,h₁.1,h₁.2,h₂.1,h₂.2,h₄,h₅,h₆,h₇,h₈]

/-- The least absolute error is attained by signed rounding. -/
theorem nearest_error {A n : ℕ} (hA : 0<A) (hn : 0<n) (k e : ℕ) :
    ∃ b : ℤ, grid A n * |zetaReal (k+3) - (corrected k A e n b:ℝ)| =
      distZ (Witness.ray k A n e) ∧ ∀ a : ℤ,
      |zetaReal (k+3) - (corrected k A e n b:ℝ)| ≤
        |zetaReal (k+3) - (corrected k A e n a:ℝ)| := by
  let v := Witness.ray k A n e
  refine ⟨(-1)^n*round v,signed_distance hA hn k e _,fun a => ?_⟩
  apply le_of_mul_le_mul_left _ (grid_pos hA hn)
  rw [signed_distance hA hn,grid_distance hA hn]
  exact distZ_le v _

/-- Outside a bounded exceptional set, the unweighted minimum lies in
the manuscript's range, with X a real block endpoint. -/
theorem absolute_error_real {A k : ℕ} (hA : 0<A) (hk : 0<k) (e : ℕ) :
    ∃ T : ℕ, ∀ᶠ X : ℝ in atTop, ∃ I : Finset ℕ, I.card≤T ∧
      ∀ n ∈ realInterval X (2*X), n ∉ I → ∃ b : ℤ,
        (∀ a : ℤ, |zetaReal (k+3) - (corrected k A e n b:ℝ)| ≤
          |zetaReal (k+3) - (corrected k A e n a:ℝ)|) ∧
        (1/X^4)/grid A n ≤ |zetaReal (k+3) - (corrected k A e n b:ℝ)| ∧
        |zetaReal (k+3) - (corrected k A e n b:ℝ)| ≤ 1/(2*grid A n) := by
  obtain ⟨T,h⟩ := ray_sparse hA hk e
  refine ⟨T,?_⟩
  filter_upwards [eventually_ceiling h,eventually_ge_atTop (8:ℝ)] with X hX hx
  obtain ⟨I,hi,hl⟩ := hX
  refine ⟨I,hi,fun n hn hn' => ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_realInterval.mp hn
  have hp : 0<X := by linarith
  have hn₀ := Nat.cast_pos.mp (hp.trans_le h₁)
  obtain ⟨b,hb,hm⟩ := nearest_error hA hn₀ k e
  have hg := grid_pos hA hn₀
  have h₃ : (n:ℝ)^3 ≤ X^4 := calc
    _ ≤ (2*X)^3 := pow_le_pow_left₀ (by positivity) h₂.le _
    _ = 8*X^3 := by ring
    _ ≤ X*X^3 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by ring
  refine ⟨b,hm,?_,?_⟩
  · rw [div_le_iff₀ hg,mul_comm,hb]
    exact (one_div_le_one_div_of_le (by positivity) h₃).trans (hl n (real_cover X hn) hn')
  · rw [← div_div,le_div_iff₀ hg,mul_comm,hb]
    exact (distZ_bounds _).2

/-- The global logarithmic count, for real endpoints and every fixed delay. -/
theorem cost_global_real {k : ℕ} (hk : 0<k) (e : ℕ) (T : ℝ) :
    ∃ V : ℝ, ∀ X : ℝ, 2 ≤ X →
      (((Icc 1 ⌊X⌋₊).filter (fun n => least k 1 e n ≤ T)).card:ℝ) ≤ V*log X := by
  obtain ⟨V,h⟩ := cost_global hk e T
  refine ⟨|V|,fun X hx => ?_⟩
  have h₁ : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa only [Nat.cast_ofNat] using hx)
  have h₂ := Nat.floor_le (by linarith : 0≤X)
  have h₃ : (1:ℝ)≤⌊X⌋₊ := Nat.one_le_cast.mpr (by omega)
  refine (h _ h₁).trans ?_
  exact mul_le_mul (le_abs_self _) (log_le_log (zero_lt_one.trans_le h₃) h₂)
    (log_nonneg h₃) (abs_nonneg _)

end OddZeta.SingleRow

#lint+ docBlameThm

