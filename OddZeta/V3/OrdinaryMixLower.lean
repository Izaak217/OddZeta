module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixClose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixLower · v3.0.0

Uniform lower bound at the original primes.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open FreeStarts

variable {S : Finset Nat.Primes} {ι : Type} [Fintype ι] {l : ι → Coordinate}

/-- Uniform quantification over every delay vector and all nonzero corrections
for a finite set of places containing the supports of the rescaling factors. -/
theorem supported_bound (C : CoordinateSubspace)
    (hL : Periods l) (hi : InitialLI l) (hsup : ∀ i, support (l i) ⊆ S)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (e : ι → ℕ) (a : ι → ℤ), (∀ i, a i ≠ 0) →
      (n:ℝ)^(-1-ε) * (sPart S n:ℝ) * (∏ i, (sPart S (a i).natAbs:ℝ)) <
        ∏ i, |values l n i (e i) - a i| := by
  classical
  apply eventually_by_ultra
  intro v hu
  by_contra h
  have hh := Ultrafilter.eventually_not.mpr h
  simp only [not_forall, exists_prop, not_lt] at hh
  let F := fun n (e : ι → ℕ) (a : ι → ℤ) => (∀ i, a i ≠ 0) ∧
    (∏ i, |values l n i (e i) - a i|) ≤ (n:ℝ)^(-1-ε) * (sPart S n:ℝ) *
      (∏ i, (sPart S (a i).natAbs:ℝ))
  have choose_row (n : ℕ) : ∃ e a, (∃ e' a', F n e' a') → F n e a := by
    by_cases h' : ∃ e' a', F n e' a'
    · obtain ⟨e',a',h'⟩ := h'
      exact ⟨e',a',fun _ => h'⟩
    · exact ⟨0,0,fun he => (h' he).elim⟩
  choose e a he using choose_row
  have hb : ∀ᶠ n in (v:Filter ℕ), F n (e n) (a n) := hh.mono he
  apply no_saving_mix C hu hL hi hsup (fun i n => e n i) (fun i n => a n i)
    (fun i => hb.mono fun _ h' => h'.1 i)
  refine ⟨ε,hε,?_⟩
  filter_upwards [hb,(eventually_gt_atTop (0:ℕ)).filter_mono hu] with n hrow hn
  exact normalized_violation (t := fun i => values l n i (e n i)) hn hrow.1 hrow.2

/-- Uniform lower bound at the original finite set S. It includes every
nonzero signed correction and every choice of independent delays. -/
theorem free_product (C : CoordinateSubspace) (hL : Periods l) (hi : InitialLI l)
    (S : Finset Nat.Primes) : FreeProduct S (values l) := by
  intro ε hε
  let T := S ∪ univ.biUnion fun i => support (l i)
  have hst : S ⊆ T := subset_union_left
  have hsub (i : ι) : support (l i) ⊆ T := by
    intro p h
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  filter_upwards [supported_bound C hL hi hsub ε hε] with n hn
  intro e a ha
  apply lt_of_le_of_lt _ (hn e a ha)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (part_mono hst n) (by positivity))
    (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => part_mono hst (a i).natAbs))
    (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
