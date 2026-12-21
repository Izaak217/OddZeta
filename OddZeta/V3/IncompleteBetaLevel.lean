module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaCases
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed-level equality of incomplete beta and reduced Fermat fields · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


variable {q m n : ℕ} {t : ℝ} {B : IntermediateField ℚ ℂ}

/-- All positive numerators of a fixed denominator, with arbitrary integer
shifts and no coprimality requirements. -/
def level (q : ℕ) (t : ℝ) : Set ℂ :=
  {z | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ entry ((m : ℚ)/q) ((n : ℚ)/q) t = z}

/-- Only the finitely many Fermat directions with both numerators strictly
inside the level and their sum distinct from the level. -/
def reduced (q : ℕ) (t : ℝ) : Set ℂ :=
  {z | ∃ m n : ℕ, Interior q m n ∧ (fermat q m n (radical q t) : ℂ) = z}

/-- Each reduced Fermat entry is itself one of the original incomplete
beta periods. -/
theorem reduced_subset (hq : 0 < q) (ht : t ∈ Ioo (0 : ℝ) 1) :
    reduced q t ⊆ level q t := by
  rintro _ ⟨m,n,h,rfl⟩
  exact ⟨m,n,h.1,h.2.2.1,entry_fermat hq h.1 n ht⟩

/-- In a field containing the algebraic numbers and their principal logs
it suffices to test the reduced Fermat entries. -/
theorem level_subset (hB : algebraicClosure ℚ ℂ ≤ B)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (hq : 0 < q) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) (hr : reduced q t ⊆ B) :
    level q t ⊆ B := by
  rintro _ ⟨m,n,hm,hn,rfl⟩
  by_cases he : Interior q (residue q m) (residue q n)
  · exact ((to_fermat hm hn hq ht ht').mem_iff hB).mpr (hr ⟨_,_,he,rfl⟩)
  exact old_case hB hlog hm hn hq he ht ht'

/-- The original level and the reduced Fermat list generate exactly
the same field, without passing to an algebraic closure. -/
theorem level_eq (hB : algebraicClosure ℚ ℂ ≤ B)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (hq : 0 < q) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) :
    IntermediateField.adjoin B (level q t) = IntermediateField.adjoin B (reduced q t) := by
  let F := IntermediateField.adjoin B (reduced q t)
  have hb : B ≤ F.restrictScalars ℚ := fun _ h ↦ F.algebraMap_mem ⟨_,h⟩
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
    (IntermediateField.adjoin.mono _ _ _ (reduced_subset hq ht))
  exact level_subset (hB.trans hb) (fun z hz hn ↦ hb (hlog z hz hn))
    hq ht ht' (IntermediateField.subset_adjoin B _)

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
