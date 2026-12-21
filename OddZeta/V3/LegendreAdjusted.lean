module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreHom
public import OddZeta.V3.LegendreFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreAdjusted · v3.0.0

Algebraic endpoint pairs and the second-kind defect are closed
under the full analytic addition law.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


/-- The real algebraic scalars in the chosen realization of algebraic
numbers inside the complex field. -/
def Alg : Subfield ℝ := (algebraicClosure ℚ ℂ).toSubfield.comap Complex.ofRealHom

/-- Inclusion into the complex algebraic numbers. -/
theorem mem_alg : x ∈ Alg ↔ (x:ℂ) ∈ algebraicClosure ℚ ℂ := Iff.rfl

/-- All addition coordinates and the additive defect of the second
primitive are algebraic at algebraic input points. -/
theorem algebraic_add (hm : m ∈ Alg) (ha : a ∈ Alg) (hb : b ∈ Alg)
    (hx : x ∈ Alg) (hy : y ∈ Alg) :
    addX m a b x y ∈ Alg ∧ addY m a b x y ∈ Alg ∧ correctionTerm m a b x y ∈ Alg := by
  unfold addX addY correctionTerm topX topY base factor den poly'
  have h2 : (2:ℝ) ∈ Alg := by rw [show (2:ℝ) = 1+1 by norm_num]; exact Alg.add_mem Alg.one_mem Alg.one_mem
  have h3 : (3:ℝ) ∈ Alg := by rw [show (3:ℝ) = 2+1 by norm_num]; exact Alg.add_mem h2 Alg.one_mem
  constructor
  · repeat' first | assumption | apply Alg.div_mem | apply Alg.mul_mem | apply Alg.add_mem
                  | apply Alg.neg_mem | apply Alg.pow_mem | exact Alg.one_mem
  constructor <;>
    repeat' first | assumption | apply Alg.div_mem | apply Alg.mul_mem | apply Alg.add_mem
                  | apply Alg.neg_mem | apply Alg.pow_mem | exact Alg.one_mem

/-- Pairs of first- and second-kind readings with algebraic endpoint,
where the second primitive may differ by an algebraic correction. -/
def adjusted (hm : m ∈ Ioo (0:ℝ) 1) (ha : m ∈ Alg) : AddSubgroup (ℝ × ℝ) where
  carrier := {p | absc hm p.1 ∈ Alg ∧ ord hm p.1 ∈ Alg ∧ second hm p.1 - p.2 ∈ Alg}
  zero_mem' := by
    change absc hm 0 ∈ Alg ∧ ord hm 0 ∈ Alg ∧ second hm 0 - 0 ∈ Alg
    rw [(at_zero hm).1,(at_zero hm).2.1,(at_zero hm).2.2,sub_zero]
    exact ⟨Alg.zero_mem,Alg.zero_mem,Alg.zero_mem⟩
  add_mem' := by
    rintro ⟨u,x⟩ ⟨v,y⟩ ⟨hu,hu',hx⟩ ⟨hv,hv',hy⟩
    obtain ⟨h₁,h₂,h₃⟩ := algebraic_add ha hv hv' hu hu'
    change absc hm (u+v) ∈ Alg ∧ ord hm (u+v) ∈ Alg ∧ second hm (u+v) - (x+y) ∈ Alg
    rw [(addition hm u v).1,(addition hm u v).2,second_add hm u v]
    refine ⟨h₁,h₂,?_⟩
    rw [sub_right_comm,add_sub_add_comm]
    exact Alg.sub_mem (Alg.add_mem hx hy) h₃
  neg_mem' := by
    rintro ⟨u,x⟩ ⟨hu,hu',hx⟩
    change absc hm (-u) ∈ Alg ∧ ord hm (-u) ∈ Alg ∧ second hm (-u) - -x ∈ Alg
    rw [(reflected hm u).1,(reflected hm u).2,second_neg hm u,show -second hm u - -x = -(second hm u-x) by ring]
    exact ⟨hu,Alg.neg_mem hu',Alg.neg_mem hx⟩

/-- Actual path integrals at algebraic endpoints lie in this subgroup. -/
theorem adjusted_path (hm : m ∈ Ioo (0:ℝ) 1) (ha : m ∈ Alg)
    (ht : t ∈ Ioo (0:ℝ) 1) (hb : t ∈ Alg) :
    (F m t,G m t) ∈ adjusted hm ha := by
  obtain ⟨hx,hy,hz⟩ := at_F hm (Ioo_subset_Icc_self ht)
  change absc hm (F m t) ∈ Alg ∧ ord hm (F m t) ∈ Alg ∧ second hm (F m t) - G m t ∈ Alg
  rw [hx,hy,hz,sub_self]
  exact ⟨hb,y_mem hm ht ha hb,Alg.zero_mem⟩


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
