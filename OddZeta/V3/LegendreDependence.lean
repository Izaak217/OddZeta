module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreVisible
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreDependence · v3.0.0

The actual marked points, their rational rank, and the recovery
theorem for arbitrary first- and second-kind paths.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


open TensorProduct WeierstrassCurve

/-- The marked displacement of the actual path terminating at t. -/
def marked (hm : m ∈ Ioo (0:ℝ) 1) (t : ℝ) : RealPoints m := disp hm (F m t)

/-- The positive square root used by the integral gives a point on
the curve with the ordinary unscaled coordinates. -/
theorem endpoint_sq (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (Forms.y m t)^2 = poly m t := by
  obtain ⟨hx,hy,_⟩ := at_F hm (Ioo_subset_Icc_self ht)
  simpa only [hx,hy] using ord_sq hm (F m t)

/-- Identification with the marked affine point P_t minus Q in the
actual group law, with coordinate scaling (X,Y)=(mt,my). -/
theorem marked_eq (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    marked hm t = affine hm (endpoint_sq hm ht) - origin hm := by
  obtain ⟨hx,hy,_⟩ := at_F hm (Ioo_subset_Icc_self ht)
  rw [marked,disp,sub_left_inj,position,affine,affine,Affine.Point.some.injEq]
  simp [hx,hy]

/-- The rationalized displacement in the actual elliptic curve. -/
def rationalPoint (hm : m ∈ Ioo (0:ℝ) 1) (t : ℝ) : ℚ ⊗[ℤ] RealPoints m :=
  (1:ℚ) ⊗ₜ[ℤ] marked hm t

variable {J : Type*}

/-- The rational rank of a finite list of marked displacements. -/
def pointRank (hm : m ∈ Ioo (0:ℝ) 1) (t : J → ℝ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range (rationalPoint hm ∘ t)))

/-- A basis can be selected among the labelled points, including when
the list has repeats and torsion points. -/
theorem basis_subset (hm : m ∈ Ioo (0:ℝ) 1) (t : J → ℝ) [Finite J] :
    ∃ S : Set J, LinearIndependent ℚ (fun j : S => rationalPoint hm (t j)) ∧
    (∀ j, rationalPoint hm (t j) ∈ Submodule.span ℚ
      (Set.range (fun k : S => rationalPoint hm (t k)))) ∧
    Nat.card S = pointRank hm t := by
  let f := rationalPoint hm ∘ t
  obtain ⟨S,_,_,hs,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ f) (Set.empty_subset Set.univ)
  rw [Set.image_univ,← Set.range_domRestrict] at hs
  refine ⟨S,hi,fun j => hs (Set.mem_range_self j),?_⟩
  let := Fintype.ofFinite S
  have he : Submodule.span ℚ (Set.range (S.domRestrict f)) = Submodule.span ℚ (Set.range f) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      exact Set.mem_range_self (f := f) j.val
    exact Submodule.span_le.mpr hs
  change Nat.card S = Module.finrank ℚ (Submodule.span ℚ (Set.range f))
  rw [← he,Nat.card_eq_fintype_card,finrank_span_eq_card (show LinearIndependent ℚ
    (S.domRestrict f) from hi)]

/-- A rational dependence recovers both complex coordinates in every
field containing the algebraic numbers and the two complete real
periods. No algebraic field extension is needed to undo denominators. -/
theorem dependent_mem {L : IntermediateField ℚ ℂ}
    (hm : m ∈ Ioo (0:ℝ) 1) (ha : (m:ℂ) ∈ algebraicClosure ℚ ℂ)
    (hL : algebraicClosure ℚ ℂ ≤ L) (hK : (K m:ℂ) ∈ L) (hE : (E m:ℂ) ∈ L)
    {v : J → ℝ} (hv : ∀ j, v j ∈ Ioo (0:ℝ) 1)
    (hb : ∀ j, (v j:ℂ) ∈ algebraicClosure ℚ ℂ)
    (hv' : ∀ j, (F m (v j):ℂ) ∈ L ∧ (G m (v j):ℂ) ∈ L)
    (ht : t ∈ Ioo (0:ℝ) 1) (hc : (t:ℂ) ∈ algebraicClosure ℚ ℂ)
    (hs : rationalPoint hm t ∈ Submodule.span ℚ (Set.range (rationalPoint hm ∘ v))) :
    (F m t:ℂ) ∈ L ∧ (G m t:ℂ) ∈ L := by
  let T := L.toSubfield.comap Complex.ofRealHom
  have hT : Alg ≤ T := fun _ hx => hL hx
  exact transfer hm ha hT hK hE (fun j => (F m (v j),G m (v j)))
    (fun j => adjusted_path hm ha (hv j) (hb j)) hv' (adjusted_path hm ha ht hc) hs


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
