module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDisplacement
public import OddZeta.V3.LegendreSecond
public import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreHom · v3.0.0

The real displacement homomorphism, including the exceptional
chords via one auxiliary position.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


/-- The elliptic flow reflected in time changes only the sign of the
ordinate. -/
theorem reflected (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    absc hm (-u) = absc hm u ∧ ord hm (-u) = -ord hm u := by
  have hx (r : ℝ) : HasDerivAt (fun a => absc hm (-a)) (2*(-ord hm (-r))) r := by
    simpa using! (absc_deriv hm (-r)).comp (h := fun a => -a) r (hasDerivAt_id' r).neg
  have hy (r : ℝ) : HasDerivAt (fun a => -ord hm (-a)) (poly' m (absc hm (-r))) r := by
    simpa using! ((ord_deriv hm (-r)).comp (h := fun a => -a) r (hasDerivAt_id' r).neg).neg
  have he := translate hm 0 hx hy (by simp) (by simp [(at_zero hm).2.1]) u
  rw [add_zero] at he
  exact ⟨he.1.symm,by rw [he.2,neg_neg]⟩

/-- The second primitive is odd on the entire real parameter line. -/
theorem second_neg (hm : m ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    second hm (-u) = -second hm u := by
  have he := second_add hm u (-u)
  rw [add_neg_cancel,(at_zero hm).2.2,(reflected hm u).1,(reflected hm u).2,
    correctionTerm,mul_neg,neg_add_cancel,mul_zero,zero_div,sub_zero] at he
  linarith

/-- Equality of abscissae implies that the sum or the difference of the
parameters returns to the marked point. -/
theorem coincidence (hm : m ∈ Ioo (0:ℝ) 1) (h : absc hm u = absc hm v) :
    absc hm (u+v) = 0 ∨ absc hm (u-v) = 0 := by
  have he := conjugate_top (ord_sq hm u) (ord_sq hm v)
  have hz : topX m (absc hm v) (ord hm v) (absc hm u) (ord hm u) *
      topX m (absc hm v) (-ord hm v) (absc hm u) (ord hm u) = 0 :=
    he.trans (by rw [h,sub_self]; simp)
  rcases mul_eq_zero.mp hz with h₀|h₀
  · left
    rw [(addition hm u v).1,addX,h₀,zero_div]
  right
  rw [sub_eq_add_neg,(addition hm u (-v)).1,(reflected hm v).1,(reflected hm v).2,
    addX,h₀,zero_div]

/-- A single auxiliary point avoids all three exceptional chords. -/
theorem auxiliary (hm : m ∈ Ioo (0:ℝ) 1) (u v : ℝ) :
    ∃ z, absc hm (u+v) ≠ absc hm z ∧ absc hm v ≠ absc hm z ∧
      absc hm u ≠ absc hm (v+z) := by
  obtain ⟨t,ht,havoid⟩ := (Set.Ioo_infinite (zero_lt_one : (0:ℝ) < 1)).exists_notMem_finset
    {absc hm (u+v),absc hm v,absc hm (u-v)}
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at havoid
  let z := F m t
  have he : absc hm z = t := (at_F hm (Ioo_subset_Icc_self ht)).1
  refine ⟨z,by rw [he]; exact Ne.symm havoid.1,by rw [he]; exact Ne.symm havoid.2.1,?_⟩
  intro hh
  rcases coincidence hm hh with ha|ha
  · rw [← add_assoc] at ha
    exact havoid.1 (he.symm.trans (absc_eq_of_add_zero hm ha).symm)
  rw [show u-(v+z) = (u-v)+(-z) by ring] at ha
  have hz := absc_eq_of_add_zero hm ha
  rw [(reflected hm z).1,he] at hz
  exact havoid.2.2 hz.symm

/-- Additivity for every pair, including doubling, inverse chords and
the two-torsion cases. -/
theorem disp_add (hm : m ∈ Ioo (0:ℝ) 1) (u v : ℝ) :
    disp hm (u+v) = disp hm u + disp hm v := by
  obtain ⟨z,hz,hv,hu⟩ := auxiliary hm u v
  apply add_right_cancel (b := disp hm z)
  rw [← disp_chord hm hz,add_assoc,disp_chord hm hu,disp_chord hm hv,add_assoc]

/-- The analytic real parameter is a group homomorphism into the
actual elliptic curve over the reals. -/
def parameterHom (hm : m ∈ Ioo (0:ℝ) 1) : ℝ →+ RealPoints m where
  toFun := disp hm
  map_zero' := by rw [disp,position_zero,sub_self]
  map_add' := disp_add hm


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
