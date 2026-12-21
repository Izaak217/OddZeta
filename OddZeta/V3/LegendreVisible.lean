module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreAdjusted
public import OddZeta.V3.LegendreSaturation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreVisible · v3.0.0

Rational relations among marked displacements and exact recovery
of both primitive readings.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


open TensorProduct

/-- Pairs of readings expressible in the given real field. -/
def visible (T : Subfield ℝ) : AddSubgroup (ℝ × ℝ) :=
  T.toAddSubgroup.prod T.toAddSubgroup

/-- The displacement of the endpoint of a pair of readings. -/
def reading (hm : m ∈ Ioo (0:ℝ) 1) : (ℝ × ℝ) →+ RealPoints m :=
  (parameterHom hm).comp (AddMonoidHom.fst _ _)

/-- The subgroup of displacements recoverable with both readings in T. -/
def seen (hm : m ∈ Ioo (0:ℝ) 1) (ha : m ∈ Alg) (T : Subfield ℝ) :
    AddSubgroup (RealPoints m) :=
  ((adjusted hm ha) ⊓ visible T).map (reading hm)

variable {T : Subfield ℝ} {P : ℝ × ℝ}

/-- Both readings of a period belong to any field containing algebraic
numbers and the two complete real periods. -/
theorem visible_zero (hm : m ∈ Ioo (0:ℝ) 1) (ha : m ∈ Alg)
    (hT : Alg ≤ T) (hK : K m ∈ T) (hE : E m ∈ T)
    (hP : P ∈ adjusted hm ha) (hz : reading hm P = 0) : P ∈ visible T := by
  obtain ⟨n,hn,hn'⟩ := disp_period hm (u := P.1) hz
  have h2 : (2:ℝ) ∈ T := by rw [show (2:ℝ) = 1+1 by norm_num]; exact T.add_mem T.one_mem T.one_mem
  have he : second hm P.1 ∈ T := by
    rw [hn']
    exact T.mul_mem (T.intCast_mem n) (T.mul_mem h2 hE)
  change P.1 ∈ T ∧ P.2 ∈ T
  rw [hn]
  refine ⟨T.mul_mem (T.intCast_mem n) (T.mul_mem h2 hK),?_⟩
  have hdef : second hm P.1 - P.2 ∈ Alg := hP.2.2
  simpa using T.sub_mem he (hT hdef)

/-- The period ambiguity between two readings of the same displacement
does not change visibility. -/
theorem visible_of_seen (hm : m ∈ Ioo (0:ℝ) 1) (ha : m ∈ Alg)
    (hT : Alg ≤ T) (hK : K m ∈ T) (hE : E m ∈ T)
    (hP : P ∈ adjusted hm ha) (hz : reading hm P ∈ seen hm ha T) :
    P ∈ visible T := by
  obtain ⟨Q,⟨hQ,hQ'⟩,he⟩ := hz
  have h := visible_zero hm ha hT hK hE ((adjusted hm ha).sub_mem hP hQ)
    (by rw [map_sub,he,sub_self])
  simpa using (visible T).add_mem h hQ'

/-- Natural scaling by a nonzero factor does not lose field membership. -/
theorem unscale {n : ℕ} (hn : 0 < n) (hx : n • x ∈ T) : x ∈ T := by
  have hne : (n:ℝ) ≠ 0 := by positivity
  rw [nsmul_eq_mul] at hx
  simpa [mul_div_cancel_left₀ _ hne] using T.div_mem hx (natCast_mem T n)

/-- Dependence of displacements over the rationals gives simultaneous
recovery of the two primitive coordinates over the original field. -/
theorem transfer {J : Type*} (hm : m ∈ Ioo (0:ℝ) 1) (ha : m ∈ Alg)
    (hT : Alg ≤ T) (hK : K m ∈ T) (hE : E m ∈ T)
    (v : J → ℝ × ℝ) (hv : ∀ j, v j ∈ adjusted hm ha) (hv' : ∀ j, v j ∈ visible T)
    (hP : P ∈ adjusted hm ha)
    (hs : (1:ℚ) ⊗ₜ[ℤ] reading hm P ∈ Submodule.span ℚ
      (Set.range (fun j => (1:ℚ) ⊗ₜ[ℤ] reading hm (v j)))) :
    P ∈ visible T := by
  obtain ⟨n,hn,h⟩ := saturation (seen hm ha T) (fun j => reading hm (v j))
    (fun j => ⟨v j,⟨hv j,hv' j⟩,rfl⟩) hs
  rw [← map_nsmul] at h
  have hvn := visible_of_seen hm ha hT hK hE ((adjusted hm ha).nsmul_mem hP n) h
  exact ⟨unscale hn (x := P.1) hvn.1,unscale hn (x := P.2) hvn.2⟩


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
