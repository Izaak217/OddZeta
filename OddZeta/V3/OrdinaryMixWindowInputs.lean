module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixWindowField
public import OddZeta.V3.OrdinaryMixSharp
public import OddZeta.V3.OrdinaryMixMonomials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixWindowInputs · v3.0.0

Ordinary real lists recovered from quotient windows, with the
optional additional binary grid at order seven. Its generator log 2
is already present and its fourth power gives a genuinely new slope.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace WindowValues

open Examples MvPolynomial

variable {ι : Type} [Fintype ι] {u : ι → ℂ}

/-- Read each complex entry as the actual real coefficient. -/
def labels (u : ι → ℂ) (i : ι) : Coordinate := .inr (u i).re

omit [Fintype ι] in
/-- Field membership is checked without using independence. -/
theorem periods (hm : ∀ i, RealPeriod (u i)) : Periods (labels u) := by
  intro i x he
  have hx : (u i).re = x := Sum.inr.inj he
  rw [← hx,(hm i).1]
  exact (hm i).2

/-- The precise initial test of the approximation theorem holds for
the whole real window list. -/
theorem initial (hm : ∀ i, RealPeriod (u i))
    (hi : AlgebraicIndependent ℚ u) : InitialLI (labels u) := by
  refine monomial_initial (hi.extendScalars AlgNumbers) id Function.injective_id
    (fun _ => 1) (fun _ => one_ne_zero) (fun _ => 1) (fun _ => one_pos) ?_
  intro i
  simpa only [labels,alpha_ordinary,id_eq,Rat.cast_one,one_mul,pow_one] using (hm i).1

/-- A fourth power with nonzero rational coefficient cannot be affine
in the old generators. Evaluate the asserted polynomial identity on
three constant vectors. -/
theorem fourth_not_affine (hi : AlgebraicIndependent ℚ u) (j : ι)
    (a : ℚ) (b : ι → ℚ) :
    (128/225:ℂ) * u j^4 ≠ (a:ℂ) + ∑ i, (b i:ℂ) * u i := by
  intro he
  let p : MvPolynomial ι ℚ :=
    C (128/225) * X j^4 - (C a + ∑ i, C (b i) * X i)
  have hp : p = 0 := by
    apply algebraicIndependent_iff.mp hi
    have hc (y : ℚ) : algebraMap ℚ ℂ y = (y:ℂ) := rfl
    simpa only [p,map_sub,map_add,map_mul,map_pow,map_sum,aeval_C,aeval_X,
      hc,Rat.cast_div,Rat.cast_ofNat] using sub_eq_zero.mpr he
  have hh (x : ℚ) : 128/225 * x^4 = a + (∑ i, b i)*x := by
    have hv := congrArg (aeval (R := ℚ) (fun _ : ι => x)) hp
    have hc (y : ℚ) : algebraMap ℚ ℚ y = y := rfl
    simp only [p,map_sub,map_add,map_mul,map_pow,map_sum,aeval_C,aeval_X,
      hc,map_zero,sub_eq_zero] at hv
    rw [Finset.sum_mul]
    exact hv
  linarith [hh 0,hh 1,hh 2]

/-- Adding the binary quartic grid retains initial rational independence
even though the ordinary conductor list already includes log 2. -/
theorem initial_with_grid (hm : ∀ i, RealPeriod (u i))
    (hi : AlgebraicIndependent ℚ u) {j : ι} (hj : u j = (Real.log 2:ℂ)) :
    InitialLI (extend two (labels u)) := by
  apply (initial hm hi).extend
  intro a b he
  apply fourth_not_affine hi j a b
  have h := congrArg Complex.ofReal he
  simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_ratCast,alpha_two,labels,alpha_ordinary] at h
  rw [hj]
  simpa only [show ∀ i, ((u i).re:ℂ) = u i from fun i => (hm i).1] using h

/-- One call gives both the ordinary list and its one-grid extension,
with dimensions d and d + 1 respectively. -/
theorem both [Nonempty ι] (C : CoordinateSubspace) {d : ℕ} (hd : Fintype.card ι = d)
    (hm : ∀ i, RealPeriod (u i)) (hi : AlgebraicIndependent ℚ u)
    {j : ι} (hj : u j = (Real.log 2:ℂ)) :
    Selected d (labels u) ∧ Selected (d+1) (extend two (labels u)) := by
  refine ⟨selected C hd (periods hm) (initial hm hi),selected C
    (by rw [Fintype.card_option,hd]) ?_ (initial_with_grid hm hi hj)⟩
  rintro (_|i) x he
  · cases he
  exact periods hm i x he

end WindowValues

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
