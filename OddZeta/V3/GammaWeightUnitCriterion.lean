module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitRank
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Euler criteria for arbitrary primitive sublists · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι]

/-- The surviving characters evaluated at a finite list of unit arguments.
The matrix keeps the order and repetitions of the original list. -/
def evaluations (x : ι → (ZMod N)ˣ) : Matrix (Alive N) ι ℂ :=
  Matrix.of (fun χ i ↦ line χ (x i))

/-- On any finite sublist, the rational rank is the complex rank of the
evaluation matrix on the surviving characters. -/
theorem evaluation_rank (hn : 3 ≤ N) (x : ι → (ZMod N)ˣ) :
    Module.finrank ℚ (span ℚ (Set.range (unitWeight ∘ x))) = (evaluations x).rank := by
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  let M : Matrix (ZMod N)ˣ ι ℂ := Matrix.of (fun u i ↦ algebraMap ℚ ℂ (unitWeight (x i) u))
  let L := LinearMap.funLeft ℂ ℂ x
  have he : M.row = L ∘ (fun v : (ZMod N)ˣ ↦ algebraMap ℚ ℂ ∘ unitWeight v) := by
    funext u i
    change algebraMap ℚ ℂ (unitWeight (x i) u) = algebraMap ℚ ℂ (unitWeight u (x i))
    rw [unitWeight,unitWeight,mul_comm u]
  have hf : (evaluations x).row = L ∘ line := rfl
  rw [← rational_rank]
  change Module.finrank ℂ (span ℂ (Set.range M.col)) = _
  rw [← M.rank_eq_finrank_span_cols,M.rank_eq_finrank_span_row,he,
    Set.range_comp,← Submodule.map_span,← wave_span,wave_space,
    (evaluations x).rank_eq_finrank_span_row,hf,Set.range_comp,← Submodule.map_span]

/-- Full rank for any list is equivalent to full column rank of the
surviving rows alone. -/
theorem evaluation_iff (hn : 3 ≤ N) (x : ι → (ZMod N)ˣ) :
    LinearIndependent ℚ (unitWeight ∘ x) ↔ LinearIndependent ℂ (evaluations x).col := by
  rw [linearIndependent_iff_card_eq_finrank_span,linearIndependent_iff_card_eq_finrank_span,
    Set.finrank,Set.finrank,evaluation_rank hn,← Matrix.rank_eq_finrank_span_cols]

/-- Canonical representatives of every sign pair give full rank precisely
when no odd character line is lost. -/
theorem half_iff (hn : 3 ≤ N) :
    LinearIndependent ℚ (unitWeight (N := N) ∘ rep) ↔ ∀ χ : Band N 2, Survives χ := by
  have : Fact (2 < N) := ⟨hn⟩
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,half_span hn,exact_rank hn,
    half_band (ZMod.neg_one_ne_one (n := N)) 2]
  refine ⟨fun he χ ↦ ?_,fun h ↦ ?_⟩
  · by_contra hx
    exact (Fintype.card_subtype_lt hx).ne he.symm
  · exact Fintype.card_congr
      (⟨fun χ ↦ ⟨χ,h χ⟩,Subtype.val,fun _ ↦ rfl,fun _ ↦ rfl⟩ : Band N 2 ≃ Alive N)
end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
