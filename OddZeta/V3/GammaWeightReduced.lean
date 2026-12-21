module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eliminating the terminal Tate slot with identical Laurent coefficients · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


variable {N : ℕ}

/-- The actual Fermat periods leave out precisely the terminal slot. -/
def interior (N : ℕ) : Finset (Num N) := univ.filter (fun j ↦ j.val + 1 < N)

/-- Removing that slot is the strict inequality on the Fermat indices. -/
theorem interior_eq (hN : 2 ≤ N) :
    interior N = univ.erase (last hN) := by
  ext j
  simp only [interior,mem_filter,mem_univ,true_and,mem_erase,and_true,ne_eq,
    Subtype.ext_iff,last]
  have := lt j
  omega

/-- The terminal exponent is positive and does not involve an initial cut. -/
theorem exponent_last (hN : 2 ≤ N) (a : Num N) :
    exponent a (last hN) = ((2 * a.val : ℕ) : ℤ) := by
  have hn : ¬(last hN).val < a.val := by
    have := lt a
    change ¬N-1 < a.val
    omega
  simp [exponent,hn]

/-- A single algebraic factor at each level works for every numerator.
Only nonterminal Fermat periods occur in this monomial. -/
theorem Y_reduced (hN : 2 ≤ N) :
    ∃ c : AlgNumbers, c ≠ 0 ∧ ∀ a : Num N,
      Y a = (c : ℂ) ^ (2 * a.val) * tau ^ (2 * (a.val : ℤ) - N) *
        ∏ j ∈ interior N, beta j ^ exponent a j := by
  obtain ⟨c,hc,he⟩ := beta_last hN
  refine ⟨c,hc,fun a ↦ ?_⟩
  rw [Y_eq,interior_eq hN,← mul_prod_erase univ _ (mem_univ (last hN)),
    exponent_last,he,zpow_natCast,mul_pow,zpow_sub₀ tau_ne,
    show 2 * (a.val : ℤ) = ((2 * a.val : ℕ) : ℤ) by simp,zpow_natCast,zpow_natCast]
  ring

/-- The reduced Tate exponent and every remaining beta incidence agree
with the numerical formula, at all conjugates and for nonunit numerators. -/
theorem H_reduced [NeZero N] (hN : 2 ≤ N) (a : Num N) (u : (ZMod N)ˣ) :
    H a u = 2 * (a.val : ℤ) - N + ∑ j ∈ interior N, exponent a j * b j u := by
  rw [H_eq,interior_eq hN,← add_sum_erase univ _ (mem_univ (last hN)),
    exponent_last,b_last,mul_one]
  push_cast
  ring


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
