module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightCentered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full rational beta rank and the single extra Tate direction · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


open Submodule

variable {N : ℕ} [NeZero N]

/-- The complete beta indicator as a rational weight. -/
def betaWeight (j : Num N) (u : (ZMod N)ˣ) : ℚ := b j u

/-- The terminal indicator is the constant vector. -/
theorem betaWeight_last (hN : 2 ≤ N) : betaWeight (last hN) = 1 := by
  funext u
  simp only [betaWeight,b_last,Int.cast_one,Pi.one_apply]

/-- Centering a genuine Fermat slot subtracts a single Tate weight. -/
theorem centered_eq (j : ↥(interior N)) :
    centered j = (2 : ℚ) • betaWeight j.val - 1 := by
  funext u
  have hs : j.val.val + 1 < N := (mem_filter.mp j.property).2
  have he := b_conjugate j.val u
  rw [ite_eq_right hs.ne] at he
  have he' : (b j.val u : ℚ) + b j.val (-u) = 1 := by exact_mod_cast he
  simp only [centered,betaWeight,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply]
  linarith

/-- The complete beta system, including the terminal slot, has exactly
the odd weight space and the Tate line. -/
theorem beta_span (hN : 2 ≤ N) :
    span ℚ (Set.range (betaWeight (N := N))) =
      oddSpace N ⊔ span ℚ {(1 : (ZMod N)ˣ → ℚ)} := by
  let S := span ℚ (Set.range (betaWeight (N := N)))
  let T := span ℚ {(1 : (ZMod N)ˣ → ℚ)}
  have hs : (1 : (ZMod N)ˣ → ℚ) ∈ S := subset_span ⟨last hN,betaWeight_last hN⟩
  have ht : (1 : (ZMod N)ˣ → ℚ) ∈ oddSpace N ⊔ T :=
    mem_sup_right (subset_span (Set.mem_singleton _))
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j.val + 1 < N
    · let i : ↥(interior N) := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      have hi : centered i ∈ oddSpace N := centered_span (N := N) ▸ subset_span ⟨i,rfl⟩
      have hh := (oddSpace N ⊔ T).add_mem (mem_sup_left hi) ht
      rw [centered_eq,sub_add_cancel] at hh
      have hh' := (oddSpace N ⊔ T).smul_mem (2 : ℚ)⁻¹ hh
      rw [inv_smul_smul₀ two_ne_zero] at hh'
      exact hh'
    · have he : j = last hN := Subtype.ext (show j.val = N-1 by have := lt j; omega)
      rw [he,betaWeight_last]
      exact ht
  · refine sup_le ?_ (span_le.mpr (Set.singleton_subset_iff.mpr hs))
    rw [← centered_span]
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [centered_eq]
    exact S.sub_mem (S.smul_mem _ (subset_span ⟨j.val,rfl⟩)) hs

/-- At every nonempty level the rational rank is the Gamma rank plus
exactly one constant weight. This includes the singleton level two. -/
theorem beta_rank (hN : 2 ≤ N) :
    Module.finrank ℚ (span ℚ (Set.range (betaWeight (N := N)))) = N.totient / 2 + 1 := by
  have he : (1 : (ZMod N)ˣ → ℚ) ∉ oddSpace N := by
    intro h
    have hh : (1 : ℚ) = -1 := h 1
    norm_num at hh
  have hd := Submodule.disjoint_span_singleton_of_notMem he
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (oddSpace N)
    (span ℚ {(1 : (ZMod N)ˣ → ℚ)})
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton one_ne_zero] at hr
  rw [beta_span hN,hr,← span_eq_odd,rank_all]


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
