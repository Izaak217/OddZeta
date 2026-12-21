module

import Batteries.Tactic.Lint
public import OddZeta.V3.CompactSlide
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic



/-! # Moving a vector and fixing the preceding ones · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Compact

open Module Symplectic
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable {P : Form K V} {M : End K V} [FiniteDimensional K V]

omit [CharZero K] in
/-- Choose a vector orthogonal to everything fixed so far and
pairing nontrivially with both the source and target vectors. -/
theorem bridge (nd : Perfect P) (m : M ∈ Sp P) {v : V} (h : M v ≠ v) :
    ∃ w, (∀ z, M z = z → P.ψ w z = 0) ∧ P.ψ w (M v) ≠ 0 ∧ P.ψ w v ≠ 0 := by
  obtain ⟨b,hb⟩ := not_forall.mp (mt (nd (v-M v)) (sub_ne_zero.mpr h.symm))
  have hx : P.ψ (M b - b) (M v) ≠ 0 := by
    rw [map_sub,LinearMap.sub_apply,m]
    rwa [map_sub] at hb
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp (sp_injective nd m)) (M b - b)
  have hy' : P.ψ y v ≠ 0 := by rwa [← m,hy]
  have orth (z : V) (hz : M z = z) : P.ψ y z = 0 := by
    rw [← m,hy,hz,shift_orthogonal m b hz]
  by_cases ht : P.ψ (M b - b) v = 0
  · by_cases hu : P.ψ y (M v) = 0
    · refine ⟨M b - b + y,?_,?_,?_⟩
      · intro z hz
        rw [map_add,LinearMap.add_apply,orth z hz,shift_orthogonal m b hz,zero_add]
      · rwa [map_add,LinearMap.add_apply,hu,add_zero]
      · rwa [map_add,LinearMap.add_apply,ht,zero_add]
    · exact ⟨y,orth,hu,hy'⟩
  · exact ⟨_,fun _ => shift_orthogonal m b,hx,ht⟩

end OddZeta.V3.Compact

#lint+ docBlameThm
