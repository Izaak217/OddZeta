module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreLinearRelation · v3.0.0

All integral relations modulo torsion give the same rational period
coefficient for first and second integrals, up to algebraics.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


variable {P : ℝ × ℝ}

/-- An actual torsion displacement has a common rational period
coefficient in the two coordinates, up to the algebraic correction
to the second primitive. -/
theorem torsion_period (hm : m ∈ Ioo (0:ℝ) 1) (ha : m ∈ Alg)
    (hP : P ∈ adjusted hm ha) (ht : IsOfFinAddOrder (reading hm P)) :
    ∃ r : ℚ, P.1 = (r:ℝ)*K m ∧ P.2 - (r:ℝ)*E m ∈ Alg := by
  obtain ⟨n,hn,hz⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp ht
  have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hq := (adjusted hm ha).zsmul_mem hP n
  have he : second hm ((n:ℝ)*P.1) - (n:ℝ)*P.2 ∈ Alg := by
    have h : second hm (n • P.1) - n • P.2 ∈ Alg := hq.2.2
    simpa only [zsmul_eq_mul] using h
  rw [← map_zsmul] at hz
  obtain ⟨k,hk,hk'⟩ := disp_period hm (u := n • P.1) hz
  rw [zsmul_eq_mul] at hk hk'
  rw [hk'] at he
  refine ⟨2*(k:ℚ)/n,?_,?_⟩
  · push_cast
    field_simp
    nlinarith
  have hd := Alg.div_mem (Alg.neg_mem he) (Alg.intCast_mem n)
  convert hd using 1
  push_cast
  field_simp
  ring

/-- Every integral relation modulo torsion among marked points yields
a rational linear relation among the first primitives and the same
rational linear relation up to algebraics among the second primitives. -/
theorem linear_relation {J : Type*} (hm : m ∈ Ioo (0:ℝ) 1) (ha : m ∈ Alg)
    {v : J → ℝ} (hv : ∀ j, v j ∈ Ioo (0:ℝ) 1) (hb : ∀ j, v j ∈ Alg)
    (s : Finset J) (c : J → ℤ)
    (hc : IsOfFinAddOrder (∑ j ∈ s, c j • marked hm (v j))) :
    ∃ r : ℚ, (∑ j ∈ s, c j • F m (v j)) = (r:ℝ)*K m ∧
      (∑ j ∈ s, c j • G m (v j)) - (r:ℝ)*E m ∈ Alg := by
  let w := fun j => (F m (v j),G m (v j))
  have hw : (∑ j ∈ s, c j • w j) ∈ adjusted hm ha :=
    (adjusted hm ha).sum_mem (fun j _ =>
      (adjusted hm ha).zsmul_mem (adjusted_path hm ha (hv j) (hb j)) _)
  have ht : IsOfFinAddOrder (reading hm (∑ j ∈ s, c j • w j)) := by
    rw [map_sum]
    simp_rw [map_zsmul]
    exact hc
  simpa only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,w] using
    torsion_period hm ha hw ht


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
