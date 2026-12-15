module

import Batteries.Tactic.Lint
public import OddZeta.PhaseAccuracy
public import OddZeta.SearchPrimeLate
public import OddZeta.SearchPrimeOuter
public import OddZeta.SearchAnchor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseMargin · v0.3.1

Every low-cost starting point occurs on one of the two rational lists.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real
open scoped Topology


/-- The binary cutoff controls the restoration of all early phases. -/
theorem binary_cut {n e : ℕ} (hn : 32 < n) (he : e ≤ E n) :
    2 * (n:ℝ)^4 * 16^e ≤ 2^Pstar n := by
  have hN : 5 < E n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn
  have hh : (n:ℝ) ≤ 2^E n := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  calc
    _ ≤ 2 * ((2:ℝ)^E n)^4 * 16^e := by gcongr
    _ = (2:ℝ)^(1+E n*4+4*e) := by
      rw [pow_add,pow_add,pow_one,pow_mul,pow_mul]; norm_num
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      unfold Pstar
      nlinarith

/-- Restore the integer ordinate before applying the rational test. -/
theorem restore {n e : ℕ} {a : ℤ} (hn : 32 < n) (he : e ≤ E n)
    (h : (2:ℝ)^Pstar n * |Search.phase n (n+e)-a| < 1) :
    ∃ m : ℤ, 2 * ((n:ℝ)^4 * |actual n e - m|) ≤ 1 := by
  refine ⟨16^e * (-1)^n * a,?_⟩
  rw [actual_eq]
  push_cast
  rw [←mul_sub,abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,mul_one,
    abs_of_pos (by norm_num : (0:ℝ)<16),←mul_assoc,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (binary_cut hn he) (abs_nonneg _)).trans h.le

/-- No order is omitted, including the outer and late strips. -/
theorem cover :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N → ∀ a : ℤ,
      cost n N a ≤ exp ((n:ℝ)/4) →
      N < 3*n ∧ a ∈ candidatesAt n N ∧
      ((qmin n N:ℚ) ≤ limit n N ∨ Pass n (N-n)) := by
  filter_upwards [eventually_gt_atTop (32:ℕ),outer_cost,candidatesAt_complete,
    late_list,include_near] with n hn h₀ h₁ h₂ h₃
  intro N hl a hc
  have hu : N < 3*n := lt_of_not_ge fun h => (h₀ N h a).not_ge hc
  refine ⟨hu,h₁ N hl hu a hc,?_⟩
  by_cases h : n+E n < N
  · exact Or.inl (h₂ N h hu a hc)
  by_cases hd : 1 ≤ (2:ℝ)^Pstar n * |Search.phase n N-a|
  · exact Or.inl (distance_list_simple (by omega) hl hd hc)
  have he : N-n ≤ E n := by omega
  have hp := lt_of_not_ge hd
  rw [show N = n + (N-n) by omega] at hp
  obtain ⟨m,hm⟩ := restore hn he hp
  exact Or.inr (h₃ _ he m hm)

end OddZeta.Search.Phase
end

#lint+ docBlameThm
