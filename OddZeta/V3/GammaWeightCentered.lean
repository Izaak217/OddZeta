module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightReduced
public import OddZeta.V3.GammaWeightOdd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The odd rank of the actual nonterminal beta slots · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


open Submodule

variable {N : ℕ} [NeZero N]

/-- The anti-invariant part of an actual nonterminal Fermat weight. -/
def centered (j : ↥(interior N)) (u : (ZMod N)ˣ) : ℚ := (b j.val u : ℚ) - b j.val (-u)

/-- Subtracting the conjugate identity removes the constant Tate exponent
and leaves twice the normalized Gamma weight. -/
theorem twice_weight (a : Num N) :
    (2 : ℚ) • weight a =
      ∑ j : ↥(interior N), (exponent a j.val : ℚ) • centered j := by
  have hn : 2 ≤ N := by have := pos a; have := lt a; omega
  funext u
  have he := H_reduced hn a u
  have he' := H_reduced hn a (-u)
  rw [H_neg] at he'
  have hi : (2 : ℤ) * H a u =
      ∑ j ∈ interior N,exponent a j * (b j u - b j (-u)) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib]
    linarith
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,centered,weight]
  rw [← sum_coe_sort (interior N) (fun j ↦ exponent a j * (b j u - b j (-u)))] at hi
  exact_mod_cast hi

/-- The anti-invariant weights of the nonterminal Fermat periods already
span the entire odd part. Both sides vanish at levels one and two. -/
theorem centered_span :
    span ℚ (Set.range (centered (N := N))) = oddSpace N := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩ u
    simp [centered]
  · rw [← span_eq_odd]
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    let S := span ℚ (Set.range (centered (N := N)))
    have h : (2 : ℚ) • weight a ∈ S := by
      rw [twice_weight]
      exact sum_mem fun j _ ↦ S.smul_mem _ (subset_span ⟨j,rfl⟩)
    have h' := S.smul_mem (2 : ℚ)⁻¹ h
    rw [inv_smul_smul₀ two_ne_zero] at h'
    exact h'

/-- Exact rank of the anti-invariant beta weights, including composite levels. -/
theorem centered_rank :
    Module.finrank ℚ (span ℚ (Set.range (centered (N := N)))) = N.totient / 2 := by
  rw [centered_span,← span_eq_odd,rank_all]


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
