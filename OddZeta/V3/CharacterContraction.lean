module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterTube
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Explicit contractions at boundary stalks · v3.0.0

On the full suspension both active coordinates are scaled by the same
real parameter. On the open suspension only their product is scaled
and every torus coordinate stays fixed. The two pair homotopies have
endpoints factoring through the boundary. For each active label the
absolute reset is homotopic to the identity on the full patch.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

open unitInterval

/-- A contraction through maps of pairs into the boundary, without requiring
the boundary to be fixed pointwise. -/
structure Contraction {X : Type} [TopologicalSpace X] (D : X → Prop) where
  /-- Final retraction into the indicated subspace. -/
  limit : C(X,X)
  /-- All points end on the boundary. -/
  lands : ∀ x, D (limit x)
  /-- Homotopy in the category of pairs. -/
  hom : ContinuousMap.HomotopyWith limit (ContinuousMap.id X)
    (fun f => ∀ x, D x → D (f x))

namespace Patch

variable {n : ℕ} {z : ℂ} {e : Fin n → Bool} {c : Fin n → ℂ} (P : Patch z e c)

/-- Base scale in the chosen coordinates. -/
def scale (c : Fin n → ℂ) (s : I) (p : Fin n → ℂ) (i : Fin n) : ℂ :=
  if c i = 0 then ((s.val : ℂ) ^ 2) * p i else p i

/-- Base scale fixes all zero coordinates. -/
theorem scale_zero {p : Fin n → ℂ} {i : Fin n} (s : I) (h : p i = 0) :
    scale c s p i = 0 := by simp [scale, h]

/-- Base scale preserves the entire open polydisk. -/
theorem scale_mem (s : I) {p : Fin n → ℂ} (h : p ∈ Metric.ball c P.r) :
    scale c s p ∈ Metric.ball c P.r := by
  rw [Metric.mem_ball, dist_pi_lt_iff P.pos] at h ⊢
  intro i
  specialize h i
  by_cases hi : c i = 0
  · have hs : ‖(s.val : ℂ)‖ ≤ 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.property.1] using s.property.2
    simp only [scale, hi, ite_true, dist_zero_right, norm_mul, norm_pow] at h ⊢
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
      (norm_nonneg _) hs)) h
  · simpa only [scale, hi, ite_false] using h

/-- Shrink both affine factors for every face passing through the center. -/
def shrink (c : Fin n → ℂ) (s : I) (p : Coord ℂ n) : Coord ℂ n :=
  fun i => if c i = 0 then
    ((s.val : ℂ) * (p i).1, (s.val : ℂ) * (p i).2.1, (p i).2.2) else p i

/-- The two affine factors give the quadratic scaling of the base. -/
theorem shrink_products (s : I) (p : Coord ℂ n) :
    products (shrink c s p) = scale c s (products p) := by
  funext i
  by_cases hi : c i = 0 <;> simp [products, shrink, scale, hi]
  ring

/-- Total-space version of the contraction. -/
def narrow (s : I) (p : P.Total) : P.Total :=
  ⟨shrink c s p.val, by rw [shrink_products]; exact P.scale_mem s p.property⟩

/-- The total-space contraction is jointly continuous. -/
theorem continuous_narrow : Continuous (fun a : I × P.Total => P.narrow a.1 a.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hp : Continuous (fun a : I × P.Total => a.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hs : Continuous (fun a : I × P.Total => (a.1.val : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  by_cases hi : c i = 0
  · simp only [shrink, hi, ite_true]
    exact (hs.mul hp.fst).prodMk ((hs.mul hp.snd.fst).prodMk hp.snd.snd)
  · simpa only [shrink, hi, ite_false] using hp

/-- The full inverse image has a homotopy into the boundary. -/
def totalContraction {i : Fin n} (hi : c i = 0) :
    Contraction (fun p : P.Total => ∃ j, products p.val j = 0) where
  limit := ⟨P.narrow 0, P.continuous_narrow.comp (f := fun p => (0, p)) (by fun_prop)⟩
  lands p := by
    refine ⟨i, ?_⟩
    change products (shrink c 0 p.val) i = 0
    rw [shrink_products]
    simp [scale, hi]
  hom :=
    { toFun := fun a => P.narrow a.1 a.2
      continuous_toFun := P.continuous_narrow
      map_zero_left _ := rfl
      map_one_left p := by
        apply Subtype.ext
        funext j
        change shrink c 1 p.val j = p.val j
        simp [shrink]
      prop' := by
        rintro s p ⟨j, hj⟩
        refine ⟨j, ?_⟩
        change products (shrink c s p.val) j = 0
        rw [shrink_products]
        exact scale_zero s hj }

/-- Polynomial reset restricted to the polydisk. -/
def localReset (i : Fin n) : C(P.Total,P.Total) where
  toFun p := ⟨setOne i p.val, by rw [setOne_products]; exact p.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    have hp : Continuous (fun a : P.Total => a.val j) :=
      (continuous_apply j).comp continuous_subtype_val
    by_cases h : j = i
    · subst j
      simp only [setOne, ite_true, products]
      exact continuous_const.prodMk ((hp.fst.mul hp.snd.fst).prodMk hp.snd.snd)
    · simpa only [setOne, h, ite_false] using hp

/-- The retraction forgets every active reset. -/
theorem forgets {i : Fin n} (hi : c i = 0) (p : P.Total) :
    P.narrow 0 (P.localReset i p) = P.narrow 0 p := by
  apply Subtype.ext
  funext j
  change shrink c 0 (setOne i p.val) j = shrink c 0 p.val j
  by_cases h : j = i
  · subst j
    simp [shrink, hi, setOne]
  · simp [shrink, setOne, h]

/-- An active reset is homotopic to the identity on the full inverse image. -/
theorem reset_homotopic {i : Fin n} (hi : c i = 0) :
    (P.localReset i).Homotopic (ContinuousMap.id P.Total) := by
  let R := P.totalContraction hi
  have h : R.limit.comp (P.localReset i) = R.limit :=
    ContinuousMap.ext (P.forgets hi)
  have h' := R.hom.toHomotopy.compContinuousMap (P.localReset i)
  rw [h] at h'
  exact ⟨h'.symm.trans R.hom.toHomotopy⟩

/-- Open inverse image, with one independent torus coordinate for each labelled face. -/
abbrev Free := (Metric.ball c P.r) × (Label n → ℂˣ)

/-- The open contraction acts only in the base. -/
def narrowFree (s : I) (p : P.Free) : P.Free :=
  (⟨scale c s p.1.val, P.scale_mem s p.1.property⟩, p.2)

/-- The open contraction is jointly continuous. -/
theorem continuous_narrowFree : Continuous (fun a : I × P.Free => P.narrowFree a.1 a.2) := by
  apply Continuous.prodMk _ (by fun_prop)
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hp : Continuous (fun a : I × P.Free => a.2.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd.fst)
  have hs : Continuous (fun a : I × P.Free => (a.1.val : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  by_cases hi : c i = 0
  · simp only [scale, hi, ite_true]
    exact (hs.pow 2).mul hp
  · simpa only [scale, hi, ite_false] using hp

/-- The open inverse image has a homotopy into its boundary with every
torus coordinate fixed. -/
def freeContraction {i : Fin n} (hi : c i = 0) :
    Contraction (fun p : P.Free => ∃ j, p.1.val j = 0) where
  limit := ⟨P.narrowFree 0, P.continuous_narrowFree.comp (f := fun p => (0, p)) (by fun_prop)⟩
  lands p := by
    refine ⟨i, ?_⟩
    change scale c 0 p.1.val i = 0
    simp [scale, hi]
  hom :=
    { toFun := fun a => P.narrowFree a.1 a.2
      continuous_toFun := P.continuous_narrowFree
      map_zero_left _ := rfl
      map_one_left p := by
        refine Prod.ext ?_ rfl
        apply Subtype.ext
        funext j
        change scale c 1 p.1.val j = p.1.val j
        simp [scale]
      prop' := by
        rintro s p ⟨j, hj⟩
        exact ⟨j, scale_zero s hj⟩ }

end Patch


end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
