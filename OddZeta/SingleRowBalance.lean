module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRow
/-! # OddZeta.SingleRowBalance · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- Balance the initial segment and quadratic seed loss at a general
height threshold. The complementary parameter range admits a trivial
cardinality bound with the same cubic exponent. -/
theorem choose_cut {X Δ K : ℝ} (hx : 0 < X) (hΔ : 0 < Δ) (hΔX : Δ ≤ X) (hK : 4 ≤ K)
    (hfit : K^4 * (X/Δ)^3 ≤ X) :
    ∃ M : ℕ, 0 < M ∧ K*(M:ℝ)^2 ≤ X ∧ K*(X/M + √X + (M:ℝ)^2) ≤ 3*Δ := by
  let R := X/Δ
  let M := ⌈K*R⌉₊
  have hR : 1 ≤ R := (one_le_div hΔ).mpr hΔX
  have hR' := zero_lt_one.trans_le hR
  have hK' : 0 < K := by linarith
  have hk1 : 1 ≤ K*R := one_le_mul_of_one_le_of_one_le (by linarith) hR
  have hl : K*R ≤ M := Nat.le_ceil _
  have hm : 0 < (M:ℝ) := (by linarith : 0 < K*R).trans_le hl
  have hu : (M:ℝ) ≤ 2*(K*R) := by
    have h : (M:ℝ) < K*R+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hd : Δ*R=X := mul_div_cancel₀ X hΔ.ne'
  have hmain : K^4*R^2 ≤ Δ := by
    apply le_of_mul_le_mul_right _ hR'
    rw [hd,mul_assoc,← pow_succ]
    exact hfit
  have hsmall : K*(M:ℝ)^2 ≤ Δ := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hu 2) hK'.le).trans
      (le_trans ?_ hmain)
    linarith only [mul_le_mul_of_nonneg_right hK
      (show 0 ≤ K^3*R^2 by positivity)]
  have hmid : K*√X ≤ Δ := by
    have h1 : K^2*R ≤ Δ :=
      (mul_le_mul (pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide : 2 ≤ 4))
        (by nlinarith : R ≤ R^2) hR'.le (by positivity)).trans hmain
    have h2 : (K*√X)^2 ≤ Δ^2 := by
      rw [mul_pow,sq_sqrt hx.le,← hd,← mul_assoc,sq Δ]
      linarith only [mul_le_mul_of_nonneg_right h1 hΔ.le]
    exact le_of_sq_le_sq h2 hΔ.le
  have hlarge : K*(X/M) ≤ Δ := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hΔ.le)
    rw [mul_left_comm,hd]
  exact ⟨M,Nat.cast_pos.mp hm,hsmall.trans hΔX,by linarith only [hlarge,hmid,hsmall]⟩

/-- A prime beyond the initial segment is large enough to have a single
digit in all relevant windows. Its smaller quotient is below M. -/
theorem beyond {p M X n N : ℕ} {K : ℝ} (hp : p.Prime) (hM : 0 < M)
    (hK : 0 < K) (hsize : K*(M:ℝ)^2 ≤ X) (hn : n < 2*X)
    (hN : (N:ℝ) ≤ K*X) (h : p ∉ (2*X/M).primesLE) :
    K < (p:ℝ) ∧ N < p*p ∧ n/p < M := by
  have h0 : 2*X/M < p := lt_of_not_ge fun h' => h (Nat.mem_primesLE.mpr ⟨h',hp⟩)
  have h1 := (Nat.div_lt_iff_lt_mul hM).mp h0
  have h2 : (X:ℝ) < (p:ℝ)*M := by exact_mod_cast (by omega : X < p*M)
  have h3 : K*M < (p:ℝ) := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg M)
    rw [mul_assoc,← sq]
    exact hsize.trans_lt h2
  refine ⟨(le_mul_of_one_le_right hK.le (by exact_mod_cast hM : 1 ≤ (M:ℝ))).trans_lt h3,
    ?_,(Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm]; exact hn.trans h1)⟩
  have ht : (N:ℝ) < (p:ℝ)*p := by
    refine (hN.trans_lt (mul_lt_mul_of_pos_left h2 hK)).trans ?_
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left h3 (Nat.cast_pos.mpr hp.pos)
  exact_mod_cast ht

end OddZeta.SingleRow

#lint+ docBlameThm

