module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterContraction
import Mathlib.Tactic.FunProp

/-! # The local models are homeomorphic to the actual inverse images · v3.0.0

The suspension carries the subspace topology in the base times the
two affine spaces. The homeomorphisms transport the boundary and the
contracting resets, including at crossings.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

section

variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : I → Y → ℂ}

/-- The suspension has the topology induced from its ambient product. -/
instance : TopologicalSpace (Space f) :=
  TopologicalSpace.induced (fun x : Space f => (x.base, x.u, x.v)) inferInstance

/-- Continuity into the suspension can be checked on all its coordinates. -/
theorem continuous_space (g : X → Space f)
    (hb : Continuous (fun x => (g x).base))
    (hu : Continuous (fun x => (g x).u))
    (hv : Continuous (fun x => (g x).v)) : Continuous g :=
  continuous_induced_rng.mpr (hb.prodMk (hu.prodMk hv))

/-- The three coordinate projections of the suspension are continuous. -/
theorem continuous_coords :
    Continuous (fun x : Space f => (x.base, x.u, x.v)) := continuous_induced_dom

/-- A nonvanishing continuous complex function lifts continuously to the units. -/
theorem continuous_unit (g : X → ℂ) (h : ∀ x, g x ≠ 0) (hg : Continuous g) :
    Continuous (fun x => Units.mk0 (g x) (h x)) := by
  apply Units.continuous_iff.mpr
  refine ⟨hg, ?_⟩
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  exact hg.inv₀ h

end

namespace Patch

variable {n : ℕ} {z : ℂ} {e : Fin n → Bool} {c : Fin n → ℂ} (P : Patch z e c)

/-- Actual inverse image over the polydisk. -/
abbrev Over := {x : Space (face z n) // oriented e x.base.val ∈ Metric.ball c P.r}

/-- The open part of the inverse image. -/
abbrev OpenOver := {x : Open (face z n) // oriented e x.val.base.val ∈ Metric.ball c P.r}

/-- Continuity of the orientation coordinate change. -/
theorem continuous_oriented (e : Fin n → Bool) :
    Continuous (oriented (K := ℂ) e) := by
  apply continuous_pi
  intro i
  cases he : e i <;> simp [oriented, he, value] <;> fun_prop

/-- The full inverse image maps to the local model. -/
def coords (x : P.Over) : P.Total :=
  ⟨extract x.val (P.marked x.val x.property), by
    rw [← oriented_twice e (products (extract x.val (P.marked x.val x.property))), recover]
    exact x.property⟩

/-- Reinsert the complementary coordinates using their nonvanishing first factors. -/
def lift (p : P.Total) : P.Over :=
  ⟨assemble (P.domain p), by
    change oriented e (oriented e (products p.val)) ∈ Metric.ball c P.r
    rw [oriented_twice]
    exact p.property⟩

/-- The full chart is a homeomorphism over the polydisk. -/
def totalEquiv : P.Over ≃ₜ P.Total where
  toFun := P.coords
  invFun := P.lift
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun y : {x : Space (face z n) // Marked e x} => y.val)
      ((chartEquiv z e).left_inv
      ⟨x.val, P.marked x.val x.property⟩)
  right_inv p := by
    apply Subtype.ext
    exact congrArg (fun y : Domain z e => y.val) ((chartEquiv z e).right_inv (P.domain p))
  continuous_toFun := by
    have h : Continuous (fun x : P.Over => (x.val.base, x.val.u, x.val.v)) :=
      continuous_coords.comp continuous_subtype_val
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_apply (i, e i)).comp h.snd.fst).prodMk
      (((continuous_apply (i, e i)).comp h.snd.snd).prodMk
        (continuous_unit _ (fun x : P.Over => P.marked x.val x.property i)
          ((continuous_apply _).comp h.snd.fst)))
  continuous_invFun := by
    have h (i : Fin n) : Continuous (fun p : P.Total => p.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    have hb : Continuous (fun p : P.Total => oriented e (products p.val)) :=
      (continuous_oriented e).comp (continuous_pi fun i => (h i).fst.mul (h i).snd.fst)
    apply Continuous.subtype_mk
    apply continuous_space
    · exact hb.subtype_mk _
    · apply continuous_pi
      rintro ⟨i,b⟩
      by_cases he : b = e i
      · simpa only [assemble, domain, he, ite_true] using (h i).fst
      · simp only [assemble, domain, he, ite_false]
        exact Units.continuous_val.comp (h i).snd.snd
    · apply continuous_pi
      rintro ⟨i,b⟩
      by_cases he : b = e i
      · simpa only [assemble, domain, he, ite_true] using (h i).snd.fst
      · have hv : Continuous (fun p : P.Total => value b (oriented e (products p.val) i)) := by
          have hc := (continuous_apply i).comp hb
          cases b
          · exact hc
          · exact continuous_const.sub hc
        simp only [assemble, domain, he, ite_false]
        exact hv.div (Units.continuous_val.comp (h i).snd.snd)
          (fun p => (p.val i).2.2.ne_zero)

/-- Boundary under the homeomorphism. -/
theorem total_boundary (p : P.Total) :
    boundary (P.totalEquiv.symm p).val ↔ ∃ j, products p.val j = 0 :=
  P.boundary_iff p

/-- A reset restricted to the actual inverse image. -/
def overReset (b : Label n) (x : P.Over) : P.Over := ⟨reset b x.val, x.property⟩

/-- The polynomial reset in local coordinates agrees with the actual geometric map. -/
theorem total_reset (i : Fin n) (p : P.Total) :
    P.totalEquiv.symm (P.localReset i p) = P.overReset (i, e i) (P.totalEquiv.symm p) :=
  Subtype.ext (setOne_reset i (P.domain p))

/-- Open coordinates over the oriented polydisk. -/
def freeCoords (x : P.OpenOver) : P.Free :=
  (⟨oriented e x.val.val.base.val, x.property⟩, (openEquiv (face z n) x.val).2)

/-- Actual open point corresponding to the base and all torus factors. -/
def freeLift (p : P.Free) : P.OpenOver :=
  ⟨(openEquiv (face z n)).symm (⟨oriented e p.1.val, P.safe _ p.1.property⟩, p.2), by
    change oriented e (oriented e p.1.val) ∈ Metric.ball c P.r
    rw [oriented_twice]
    exact p.1.property⟩

/-- The open inverse image is a product over the entire polydisk. -/
def freeEquiv : P.OpenOver ≃ₜ P.Free where
  toFun := P.freeCoords
  invFun := P.freeLift
  left_inv x := by
    apply Subtype.ext
    apply (openEquiv _).injective
    simp only [freeLift, freeCoords, Equiv.apply_symm_apply]
    exact Prod.ext (Subtype.ext (oriented_twice e x.val.val.base.val)) rfl
  right_inv p := by
    refine Prod.ext (Subtype.ext (oriented_twice e p.1.val)) ?_
    simp only [freeCoords, freeLift, Equiv.apply_symm_apply]
  continuous_toFun := by
    have h : Continuous (fun x : P.OpenOver => (x.val.val.base, x.val.val.u, x.val.val.v)) :=
      continuous_coords.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (((continuous_oriented e).comp (continuous_subtype_val.comp h.fst)).subtype_mk _).prodMk
      (continuous_pi fun i => continuous_unit _ (fun x : P.OpenOver => x.val.property i)
        ((continuous_apply i).comp h.snd.fst))
  continuous_invFun := by
    have hb : Continuous (fun p : P.Free => oriented e p.1.val) :=
      (continuous_oriented e).comp (continuous_subtype_val.comp continuous_fst)
    have hu (b : Label n) : Continuous (fun p : P.Free => (p.2 b).val) :=
      Units.continuous_val.comp ((continuous_apply b).comp continuous_snd)
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_space
    · exact hb.subtype_mk _
    · exact continuous_pi hu
    · apply continuous_pi
      rintro ⟨i,b⟩
      have hv : Continuous (fun p : P.Free => value b (oriented e p.1.val i)) := by
        have hc := (continuous_apply i).comp hb
        cases b
        · exact hc
        · exact continuous_const.sub hc
      exact hv.div (hu (i,b)) (fun p => (p.2 (i,b)).ne_zero)

/-- Boundary in the open product coordinates. -/
theorem free_boundary (p : P.Free) :
    boundary (P.freeEquiv.symm p).val.val ↔ ∃ j, p.1.val j = 0 := by
  constructor
  · rintro ⟨⟨i,b⟩, hi⟩
    change value b (value (e i) (p.1.val i)) = 0 at hi
    by_cases he : b = e i
    · subst b
      exact ⟨i, (value_value _ _).symm.trans hi⟩
    · have hn : b = !(e i) := by cases b <;> cases h : e i <;> simp_all
      rw [hn, value_not, value_value, sub_eq_zero] at hi
      exact (P.opp _ p.1.property i hi.symm).elim
  · rintro ⟨i,hi⟩
    exact ⟨(i,e i), (value_value (e i) _).trans hi⟩

end Patch


end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
