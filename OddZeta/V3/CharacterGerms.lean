module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterSuspension

/-! # Open inverse images and stalks of the comparison cones · v3.0.0

The local calculation uses all points over an open polydisk. It does
not identify a stalk with cohomology of a closed fiber. The only facts
needed about a direct limit of groups of sections are existence of a
representative on an open neighborhood and compatibility with restriction.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

open scoped Topology

variable {z : ℂ} {n : ℕ} {K : Type} [Field K]

namespace Patch

variable {t : Base z n} (P : Patch z (atFace t) (center t))

/-- The actual base open subset of an adapted polydisk. -/
def neighborhood (t : Base z n) (P : Patch z (atFace t) (center t)) :
    Set (Base z n) := {x | oriented (atFace t) x.val ∈ Metric.ball (center t) P.r}

/-- It is open in the original base. -/
theorem neighborhood_open : IsOpen (P.neighborhood t) :=
  Metric.isOpen_ball.preimage ((continuous_oriented (atFace t)).comp continuous_subtype_val)

/-- The disk contains its center in the original coordinates. -/
theorem neighborhood_center : t ∈ P.neighborhood t :=
  Metric.mem_ball_self P.pos

/-- The local space appearing in the calculation is exactly the inverse
image of this open subset under the suspension projection. -/
theorem inverse_image : P.Over =
    {x : Space (face z n) // x.base ∈ P.neighborhood t} := rfl

/-- Every sufficiently small adapted disk lies in the prescribed neighborhood. -/
theorem cofinal (t : Base z n) (U : Set (Base z n)) (ht : U ∈ 𝓝 t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Patch z (atFace t) (center t),
      P.r ≤ δ → P.neighborhood t ⊆ U := by
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp ht
  have h := (continuous_oriented (atFace t)).continuousAt (x := center t)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ,hδ,fun P hP x hx => hU ?_⟩
  have hm : oriented (atFace t) x.val ∈ Metric.ball (center t) δ :=
    Metric.ball_subset_ball hP hx
  have hh := hd (Metric.mem_ball.mp hm)
  rw [center, oriented_twice, oriented_twice] at hh
  exact Metric.mem_ball.mpr hh

end Patch

/-- Data from the direct limit on open neighborhoods of a point,
including the restrictions to the actual adapted open inverse images. -/
structure Germs (G : ConeGroups z n K) (t : Base z n) (q : ℤ) where
  /-- The stalk in local degree q. -/
  stalk : ActionSpace (Label n) K
  /-- Cohomology of the cone over each open neighborhood. -/
  sections : ∀ U : Set (Base z n), IsOpen U → t ∈ U → ActionSpace (Label n) K
  /-- Map to the direct limit. -/
  germ : ∀ U ho ht, Arrow (sections U ho ht) stalk
  /-- Map to the same limit from an adapted open patch. -/
  adapted : ∀ P, Arrow (G t P q) stalk
  /-- Every germ has a representative on an open neighborhood. -/
  represents : ∀ x, ∃ U ho ht v, (germ U ho ht).map v = x
  /-- Restriction to a smaller open patch is compatible with formation of germs. -/
  restrict : ∀ U ho ht (P : Patch z (atFace t) (center t)), P.neighborhood t ⊆ U →
    ∃ f : Arrow (sections U ho ht) (G t P q),
      ∀ v, (adapted P).map (f.map v) = (germ U ho ht).map v

variable {G : ConeGroups z n K} {t : Base z n} {q : ℤ}

/-- A projector acting by zero on a cofinal family of open inverse
images acts by zero on the stalk of the derived direct image. -/
theorem Germs.vanish (D : Germs G t q) (l : List (Label n)) (h : LocalZero G l) :
    D.stalk.op.select l = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨U,ho,ht,v,hv⟩ := D.represents x
  obtain ⟨δ,hδ,hs⟩ := Patch.cofinal t U (ho.mem_nhds ht)
  obtain ⟨P,hP,hz⟩ := h t δ hδ
  obtain ⟨f,hf⟩ := D.restrict U ho ht P (hs P hP)
  rw [← hv, ← hf, ← (G t P q).op.natural D.stalk.op l (D.adapted P).map
    (D.adapted P).commute, hz q, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
