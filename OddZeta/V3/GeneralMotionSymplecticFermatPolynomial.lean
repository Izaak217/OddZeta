module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatCommon

/-! # Descent of each relation to a finite level · v3.0.0

The polynomial can be pulled back along the actual inclusion of
coefficient fields. The same evaluation is then tested at a single
finite level.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Fermat

open GammaWeight (Num gamma Nonpole)
open scoped Classical

variable {B : IntermediateField ℚ ℂ} {N M : ℕ} {z : ℂ}

open MvPolynomial

/-- The union over levels preserves independence, with no bound on
the number of coordinates in the family. -/
theorem global_independent {A : Type*} {x : A → ℂ}
    (h : ∀ n : ℕ, 2 ≤ n → AlgebraicIndependent (full B n) x) :
    AlgebraicIndependent (allPeriods B) x := by
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨n,hn,hc⟩ := common_level (fun a : allPeriods B => (a : ℂ)) p.coeffs
    (fun a _ => supported a.property)
  let f : full B n →+* allPeriods B := (IntermediateField.inclusion (le_global B hn)).toRingHom
  have he : (p.coeffs : Set (allPeriods B)) ⊆ Set.range f :=
    fun a ha => ⟨⟨_,hc a ha⟩,rfl⟩
  obtain ⟨q,hq⟩ := mem_range_map_iff_coeffs_subset.mpr he
  rw [← hq,aeval_eq_eval₂Hom,eval₂Hom_map_hom] at hp
  have hz : q = 0 := (algebraicIndependent_iff.mp (h n hn)) q hp
  rw [← hq,hz,map_zero]

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
