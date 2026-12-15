module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeBudget
public import OddZeta.SearchPrimeShared
/-! # OddZeta.SearchPrimeUniform · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Filter

/-- The discarded-prime cost is uniformly negligible on the original
strip, measured against n rather than the total size. -/
theorem overlap_small {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N → N<3*n →
      0 ≤ (n:ℝ)*w n N - mass (centralLoss n N) ∧
      (n:ℝ)*w n N - mass (centralLoss n N) ≤ ε*n := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (cube_room (4*stripCost 4/ε))
  filter_upwards [eventually_ge_atTop Y,eventually_room,
    eventually_gt_atTop (0:ℕ)] with n hy hr hn
  intro N hl hu
  obtain ⟨h,h'⟩ := overlap_loss hn hl (hr N)
  have ht := hY (N+n) (by omega)
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at ht
  have hM : ((N+n:ℕ):ℝ) ≤ 4*n := by exact_mod_cast (show N+n≤4*n by omega)
  exact ⟨h,h'.trans (by linarith only [ht,mul_le_mul_of_nonneg_right hM he.le])⟩

/-- The three separate asymptotic height bounds of Appendix A, using
the full w, exact H and U, and the prescribed entropy rate. -/
theorem height_exponents {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N → N<3*n →
      let u := horizontalRate (N/(n:ℝ))
      7*u-5*w n N-ε ≤ log (H n N)/n ∧
      log (U n N)/n ≤ 10*log 2-5*w n N+ε ∧
      7*u-5*log 2-(5/2)*w n N-ε ≤ log ((H n N:ℝ)/√(U n N:ℝ))/n := by
  filter_upwards [overlap_small (show 0<ε/10 by positivity),eventually_room,
    Q_upper (show 0<ε/2 by positivity),persistent_lower (show 0<ε/56 by positivity),
    eventually_gt_atTop (0:ℕ)] with n hw hr hQ hh hn
  intro N hl hu
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have h₀ := hh N hl
  rw [Nat.cast_add] at h₀
  have h₁ := (horizontal_binomial hn (hn.trans_le hl)).1
  have h₂ := mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ 3*n by exact_mod_cast hu.le) he.le
  have h₃ := hw N hl hu
  have h₄ : (n:ℝ)*(N/(n:ℝ)) = N := mul_div_cancel₀ _ hn'.ne'
  dsimp only [horizontalRate]
  rw [le_div_iff₀ hn',div_le_iff₀ hn',le_div_iff₀ hn']
  refine ⟨?_,?_,?_⟩
  · linarith only [h₀,h₁,h₂,h₃.1,h₄,H_lower hn hl (hr N),mul_nonneg he.le hn'.le]
  · linarith only [h₃.2,hQ,U_upper hn hl (hr N)]
  · linarith only [h₀,h₁,h₂,h₃.1,h₄,hQ,HU_finite hn hl (hr N),mul_nonneg he.le hn'.le]

end OddZeta.Search

#lint+ docBlameThm

