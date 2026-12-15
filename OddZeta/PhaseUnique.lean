module

import Batteries.Tactic.Lint
public import OddZeta.PhaseAccuracy
public import OddZeta.PhaseCoefficients
public import OddZeta.PhaseOffset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseUnique · v0.3.1

One phase offset per sufficiently large order.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray SingleRow
open scoped Topology


private theorem first_cost :
    WindowErr 1 8 0 (fun n e => (n:ℝ)*(actual n e -
      (Ray.slope 1 4*n + Ray.lambda 1 e 4))) := by
  have h := (Ray.expansion (by decide : 0 < (1:ℕ)) (by decide : 0 < (4:ℕ)) 8)
  apply ((h.weaken (by decide : 1 ≤ 2)).mul_n.plus reciprocal_cost).eq
  intro n hn e
  unfold actual
  field_simp
  ring

private theorem affine {Z n k b a m : ℝ} (hn : 1 ≤ n) (hz : 2 ≤ Z)
    (h : |a - m| ≤ 2/n^3) (hg : |n*(a - (k*n+b))| ≤ Z) :
    |m-(k*n+b)| ≤ 2*Z/n := by
  have hp : 0 < n := by linarith
  have hd : 2/n^3 ≤ Z/n :=
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hp (le_self_pow₀ hn (by decide))).trans
      (div_le_div_of_nonneg_right hz hp.le)
  rw [abs_mul,abs_of_pos hp,mul_comm] at hg
  have ha := (le_div_iff₀ hp).mpr hg
  have hb := abs_sub_le m a (k*n+b)
  rw [abs_sub_comm m a] at hb
  rw [mul_div_assoc]
  linarith

private theorem small_difference {Z n k b c p q : ℝ} (hn : 1 ≤ n) (hz : 3 ≤ Z)
    (hb : |b| ≤ Z) (hc : |c| ≤ Z)
    (hp : |p-(k*n+b)| ≤ 2*Z/n) (hq : |q-(k*n+c)| ≤ 2*Z/n) :
    |q-p| ≤ Z^4 ∧ |q-p+b-c| ≤ Z^4/n := by
  have hpos : 0 < n := by linarith
  have h₀ : 6*Z ≤ Z^4 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hz 3
    nlinarith [mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ Z)]
  have h₁ : |q-p+b-c| ≤ 4*Z/n := by
    rw [show q-p+b-c = (q-(k*n+c))-(p-(k*n+b)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [show 4*Z/n = 2*Z/n + 2*Z/n by ring]
    exact add_le_add hq hp
  have h₂ : 4*Z/n ≤ 4*Z := by
    apply div_le_self (by linarith) hn
  rw [abs_le] at hb hc h₁
  exact ⟨abs_le.mpr (by constructor <;> linarith),
    (abs_le.mpr h₁).trans (div_le_div_of_nonneg_right (by linarith) hpos.le)⟩

private theorem unique_window (h : LogTwoMeasure) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ Z : ℝ in atTop, ∀ n : ℕ, (n:ℝ) = Z^M →
      ∀ e j : ℕ, Pass n e → Pass n j → e = j := by
  obtain ⟨M,hm,hc⟩ := ((eventually_gt_atTop (0:ℕ)).and (exclude_offsets h)).exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 pass_near
  refine ⟨M,hm,?_⟩
  filter_upwards [hc,in_window first_cost hm,in_window intercept_cost hm,
    in_window (monomial_cost 1) hm,eventually_ge_atTop (3:ℝ),
    eventually_ge_atTop (N:ℝ)] with Z he ha hb ho hz hN'
  intro n hn e j hp hq
  have h₀ : 1 ≤ Z := by linarith
  have hx : Z ≤ (n:ℝ) := (le_self_pow₀ h₀ hm.ne').trans_eq hn.symm
  have hl : (n:ℝ) ≤ Z^(M+1) := hn.le.trans (pow_le_pow_right₀ h₀ (by omega))
  have aux (i : ℕ) (hi : Pass n i) : (i:ℝ) ≤ Z ∧ |Ray.lambda 1 i 4| ≤ Z ∧
      ∃ m : ℤ, |(m:ℝ)-(Ray.slope 1 4*n + Ray.lambda 1 i 4)| ≤ 2*Z/n := by
    obtain ⟨m,hm'⟩ := hN n (Nat.cast_le.mp (hN'.trans hx)) i hi
    refine ⟨?_,?_,m,affine (h₀.trans hx) (by linarith) hm' ?_⟩
    · simpa using ho n hn.ge hl i hi.1
    · simpa using hb n hn.ge hl i hi.1
    · simpa using ha n hn.ge hl i hi.1
  obtain ⟨h₁,h₂,p,hp'⟩ := aux e hp
  obtain ⟨h₃,h₄,q,hq'⟩ := aux j hq
  have hv := small_difference (h₀.trans hx) hz h₂ h₄ hp' hq'
  apply he e j (q-p) h₁ h₃
  · rw [Int.cast_sub]
    exact hv.1
  · rw [Int.cast_sub,←hn]
    exact hv.2

/-- At fixed order the actual list has at most one delay, uniformly for all large orders. -/
theorem unique (h : LogTwoMeasure) :
    ∀ᶠ n : ℕ in atTop, ∀ e j : ℕ, Pass n e → Pass n j → e = j := by
  obtain ⟨M,hM,hh⟩ := unique_window h
  obtain ⟨T,hT⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop ⌈(max T 2)^M⌉₊] with n hn
  have hs : max T 2 ^ M ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  let Z := (n:ℝ)^((M:ℝ)⁻¹)
  have hz : Z^M = (n:ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hM.ne'
  have ht : T ≤ Z := by
    by_contra! h'
    have hz₀ : 0 ≤ Z := by unfold Z; positivity
    have hv := pow_lt_pow_left₀ (h'.trans_le (le_max_left T 2)) hz₀ hM.ne'
    exact hv.not_ge (hs.trans hz.ge)
  exact hT Z ht n hz.symm

end OddZeta.Search.Phase
end

#lint+ docBlameThm
