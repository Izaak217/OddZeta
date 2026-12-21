module

import Batteries.Tactic.Lint
public import OddZeta.V3.CompactFrame
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Compact tangent frame from a perfect form · v3.0.0

The compact tangent comparison needs only a nondegenerate form and
the dimension. A basis and its dual vectors are constructed over the
current coefficient field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Perfect)

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {P : Form K V}

/-- A perfect form supplies a compact dual frame over the given field. -/
theorem dual_frame (nd : Perfect P) :
    Nonempty (Compact.Frame P (Fin (finrank K V))) := by
  let b := finBasis K V
  have hi : Function.Injective P.ψ.flip := by
    intro x y h
    apply sub_eq_zero.mp
    apply nd
    intro z
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun h z)
  have hs : Function.Surjective P.ψ.flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi
  choose u hu using fun j => hs (b.coord j)
  refine ⟨⟨b,u,fun i j => ?_⟩⟩
  change P.ψ.flip (u j) (b i) = _
  rw [hu]
  change b.repr (b i) j = _
  rw [b.repr_self,Finsupp.single_apply]
end OddZeta.V3.Symplectic

#lint+ docBlameThm
