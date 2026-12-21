module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatSupport

/-! # Pullback through a finite auxiliary coefficient field · v3.0.0

Compare the two polynomials inside the common complex polynomial
ring. Only the finitely many coefficients in the relation matter.
There is no inclusion assumption between the two old fields.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Fermat

open GammaWeight (Num gamma Nonpole)
open scoped Classical

variable {B : IntermediateField ℚ ℂ} {N M : ℕ} {z : ℂ}

open MvPolynomial

/-- Vary the old field even for a fixed level. The values of every
finite old list must lie in a common admissible field. -/
theorem pullback {A : Type*} {x : A → ℂ}
    (h : ∀ s : Finset ℂ, (s : Set ℂ) ⊆ B →
      ∃ L : IntermediateField ℚ ℂ, (s : Set ℂ) ⊆ L ∧ AlgebraicIndependent (full L N) x) :
    AlgebraicIndependent (full B N) x := by
  rw [algebraicIndependent_iff]
  intro p hp
  let f := algebraMap (full B N) ℂ
  let P := MvPolynomial.map f p
  have hs : (P.coeffs : Set ℂ) ⊆ Set.range f :=
    mem_range_map_iff_coeffs_subset.mp ⟨p,rfl⟩
  have hP : (P.coeffs : Set ℂ) ⊆ full B N := by
    intro w hw
    obtain ⟨a,rfl⟩ := hs hw
    exact a.property
  obtain ⟨s,hB,he⟩ := old_list hP
  obtain ⟨L,hL,hx⟩ := h s hB
  let g := algebraMap (full L N) ℂ
  have hc : (P.coeffs : Set ℂ) ⊆ Set.range g := fun a ha => ⟨⟨a,he L hL ha⟩,rfl⟩
  obtain ⟨q,hq⟩ := mem_range_map_iff_coeffs_subset.mpr hc
  have hz : MvPolynomial.eval x P = 0 := by
    rw [show P = MvPolynomial.map f p from rfl,eval_map]
    exact hp
  rw [← hq,eval_map] at hz
  have hq0 : q = 0 := algebraicIndependent_iff.mp hx q hz
  exact MvPolynomial.map_injective f f.injective (hq.symm.trans (by rw [hq0,map_zero,map_zero]))

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
