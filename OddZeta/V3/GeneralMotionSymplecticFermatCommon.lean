module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatGlobal

/-! # One common level for a polynomial coefficient test · v3.0.0

Only finitely many generators are required for a coefficient in an
adjoined field, and only finitely many coefficients are required
for a polynomial relation. Both choices are made explicitly.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Fermat

open GammaWeight (Num gamma Nonpole)
open scoped Classical

variable {B : IntermediateField ℚ ℂ} {N M : ℕ} {z : ℂ}

/-- A common multiple works for any finite list of supported elements. -/
theorem common_level {A : Type*} (f : A → ℂ) (s : Finset A)
    (hs : ∀ a ∈ s, ∃ n : ℕ, 2 ≤ n ∧ f a ∈ full B n) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ a ∈ s, f a ∈ full B n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨2,le_rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨n,hn,hf⟩ := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
    obtain ⟨m,hm,ha⟩ := hs a (Finset.mem_insert_self _ _)
    have ht : 2 ≤ n*m := hn.trans (Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨n*m,ht,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact full_mono B hm ht (dvd_mul_left _ _) ha
    · exact full_mono B hn ht (dvd_mul_right _ _) (hf b hb)

/-- A single element of the field of all complete periods is in a
finite level. No condition on the number of elements of the base. -/
theorem supported (hz : z ∈ allPeriods B) :
    ∃ n : ℕ, 2 ≤ n ∧ z ∈ full B n := by
  obtain ⟨s,hs,hz'⟩ := IntermediateField.exists_finset_of_mem_adjoin hz
  have h (w : ℂ) (hw : w ∈ s) : ∃ n : ℕ, 2 ≤ n ∧ w ∈ full B n := by
    obtain ⟨n,hn,hw'⟩ := hs hw
    exact ⟨n,hn,IntermediateField.subset_adjoin B _ hw'⟩
  obtain ⟨n,hn,hf⟩ := common_level id s h
  exact ⟨n,hn,(IntermediateField.adjoin_le_iff.mpr
    (show (s : Set ℂ) ⊆ full B n from fun w hw => hf w hw)) hz'⟩

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
