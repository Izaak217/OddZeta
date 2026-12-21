module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreAlgebraic · v3.0.0

The actual real-analytic endpoints and their displacements descend
to the algebraic model, with unchanged rational rank.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


open WeierstrassCurve

/-- The same scaled model over the real algebraic numbers. -/
def algCurve (a : Alg) : WeierstrassCurve Alg := ⟨0,-(1+a),0,a,0⟩

/-- Algebraic points before extending scalars. -/
abbrev AlgPoints (a : Alg) := (algCurve a).toAffine.Point

/-- Evaluation in the real numbers. -/
def realMap (a : Alg) : AlgPoints a →+ RealPoints a :=
  Affine.Point.map (W' := (algCurve a).toAffine) (Algebra.ofId Alg ℝ)

/-- Simultaneous descent of an algebraic abscissa and ordinate to an
actual point over the real algebraic numbers. -/
theorem affine_descends (hm : m ∈ Ioo (0:ℝ) 1) (ha : m ∈ Alg)
    (hx : x ∈ Alg) (hy : y ∈ Alg) (he : y^2 = poly m x) :
    ∃ p : AlgPoints ⟨m,ha⟩, realMap _ p = affine hm he := by
  let a : Alg := ⟨m,ha⟩
  let X : Alg := ⟨m*x,Alg.mul_mem ha hx⟩
  let Y : Alg := ⟨m*y,Alg.mul_mem ha hy⟩
  have h : (algCurve a).toAffine.Nonsingular X Y :=
    ((algCurve a).toAffine.baseChange_nonsingular
      (Algebra.ofId Alg ℝ).injective X Y).mp (nonsingular hm he)
  exact ⟨.some X Y h,rfl⟩

/-- Each actual displacement descends to the algebraic model. -/
theorem marked_descends (hm : m ∈ Ioo (0:ℝ) 1) (ha : m ∈ Alg)
    (ht : t ∈ Ioo (0:ℝ) 1) (hb : t ∈ Alg) :
    ∃ p : AlgPoints ⟨m,ha⟩, realMap _ p = marked hm t := by
  have hc : Forms.y m t ∈ Alg := y_mem hm ht ha hb
  obtain ⟨p,hp⟩ := affine_descends hm ha hb hc (endpoint_sq hm ht)
  obtain ⟨q,hq⟩ := affine_descends hm ha Alg.zero_mem Alg.zero_mem
    (by simp [poly])
  refine ⟨p-q,?_⟩
  rw [map_sub,hp,hq,marked_eq hm ht]
  congr 1
  rw [affine,origin,Affine.Point.some.injEq]
  exact ⟨mul_zero _,mul_zero _⟩

/-- A simultaneous descent of a finite or infinite family. The rational
rank is exactly the same before and after descending. -/
theorem algebraic_rank {J : Type*} (hm : m ∈ Ioo (0:ℝ) 1) (ha : m ∈ Alg)
    {v : J → ℝ} (hv : ∀ j, v j ∈ Ioo (0:ℝ) 1) (hb : ∀ j, v j ∈ Alg) :
    ∃ p : J → AlgPoints ⟨m,ha⟩, (∀ j, realMap _ (p j) = marked hm (v j)) ∧
      groupRank p = pointRank hm v := by
  choose p hp using fun j => marked_descends hm ha (hv j) (hb j)
  refine ⟨p,hp,?_⟩
  have he : realMap ⟨m,ha⟩ ∘ p = marked hm ∘ v := funext hp
  rw [← rank_map (realMap ⟨m,ha⟩) (Affine.Point.map_injective _),he]
  rfl


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
