module

import Batteries.Tactic.Lint
public import OddZeta.SearchAnswers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.SearchTheorem · v0.3.1

Appendix A, Theorem A.1. Quantitative correctness and output size for the actual algorithm.
-/

@[expose] public section

section
namespace OddZeta.Search

open Filter Finset Asym
open scoped Topology


/-- The denominator portion of the computation has a uniform separation bound,
including any outputs of the finitely many initial blocks. -/
theorem denominator_spacing : ∃ δ : ℝ, 0 < δ ∧ ∀ Y, ∀ X : ℝ, 0 < X →
    ∀ n N m M, (n,N) ∈ allDen Y → (m,M) ∈ allDen Y →
      X ≤ n → (n:ℝ) < 2*X → X ≤ m → (m:ℝ) < 2*X →
      (n,N) ≠ (m,M) → δ*X < (Nat.dist n m:ℝ) + Nat.dist N M := by
  obtain ⟨c,hc,hd⟩ := true_separation_real
  obtain ⟨L,hL⟩ := eventually_atTop.1 allDen_spec
  refine ⟨min c (1/((L:ℝ)+1)),by positivity,?_⟩
  intro Y X hx n N m M hn hm hl hr hl' hr' hne
  by_cases h : (L:ℝ) ≤ X
  · obtain ⟨_,he,hu,hq⟩ := (hL n (Nat.cast_le.mp (h.trans hl)) _ _).mp hn
    obtain ⟨_,he',hu',hq'⟩ := (hL m (Nat.cast_le.mp (h.trans hl')) _ _).mp hm
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le).trans_lt
      (hd X hx _ _ _ _ hl hr he hu hq hl' hr' he' hu' hq' hne)
  have hh : 1 ≤ Nat.dist n m + Nat.dist N M := by
    by_contra! hz
    apply hne
    exact Prod.ext (Nat.eq_of_dist_eq_zero (by omega : Nat.dist n m = 0))
      (Nat.eq_of_dist_eq_zero (by omega : Nat.dist N M = 0))
  have hp : (1:ℝ) ≤ (Nat.dist n m:ℝ) + Nat.dist N M := by exact_mod_cast hh
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le).trans_lt
    (lt_of_lt_of_le ?_ hp)
  rw [one_div,inv_mul_lt_iff₀ (by positivity)]
  linarith

/-- A.1 apart from bit-operation costs. The witness is a finite search with
rational comparisons. The same procedure supplies individual slices and the
total output, without asserting that every candidate has small cost. -/
theorem bounded_list (h : LogTwoMeasure) :
    (∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ Y, n ≤ Y →
      (answers Y n).card ≤ K ∧
      (∀ N a, n ≤ N → cost n N a ≤ Real.exp ((n:ℝ)/4) → (N,a) ∈ answers Y n) ∧
      (∀ N a, (N,a) ∈ answers Y n → n ≤ N ∧ N < 3*n) ∧
      (∀ N, ((answers Y n).filter (fun z => z.1 = N)).card ≤ 2)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y → ((batch Y).card:ℝ) ≤ C*Real.log Y) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ Y, ∀ X : ℝ, 0 < X →
      ∀ n N m M, (n,N) ∈ allDen Y → (m,M) ∈ allDen Y →
        X ≤ n → (n:ℝ) < 2*X → X ≤ m → (m:ℝ) < 2*X →
        (n,N) ≠ (m,M) → δ*X < (Nat.dist n m:ℝ) + Nat.dist N M) := by
  obtain ⟨K,hK⟩ := answers_bound h
  refine ⟨⟨K,?_⟩,batch_card h,denominator_spacing⟩
  filter_upwards [hK,answers_complete] with n ht hc
  intro Y hy
  exact ⟨ht Y,fun N a hn => hc Y hy N hn a,fun _ _ ha => (answers_strip ha).2,
    answers_two Y n⟩

end OddZeta.Search
end

#lint+ docBlameThm
