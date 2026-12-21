module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdWinding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

The normalized function can also be evaluated at the second branch
point. Integration of its logarithmic derivative across that entire arc
determines the holomorphic correction exactly.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

open Set MeasureTheory

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {C : ∀ i k, Clearing s i k} {f : Principal C}

/-- Data at the second branch point for the inversion-normalized
principal function. This extra condition is unnecessary for the ranks. -/
structure Principal.Closed (f : Principal C) : Prop where
  /-- The restriction extends continuously through the final branch point. -/
  continuous : ∀ i k, ContinuousOn (f.f i k) (Icc (0:ℝ) 1)
  /-- The two real branch points have the same normalized value. -/
  terminal : ∀ i k, f.f i k 1 = 1

/-- Complete polar term, with its factor of two removed. -/
def topPole (D : Samples J) (i : I) (k : J i) : ℂ :=
  offset D i k * (K (D.m i):ℂ) - (E (D.m i):ℂ) * first D i k

omit [∀ i, Fintype (J i)] in
/-- The complete pole integral follows from the symmetry of the two
variables and the vanishing of the ordinate at the branch point. -/
theorem top_integral (D : Samples J) (i : I) (k : J i) :
    (∫ x in (0:ℝ)..1, pole D i k x) = 2 * topPole D i k := by
  unfold pole
  rw [intervalIntegral.integral_ofReal]
  change (normalized (D.m i) 1 (D.t i k):ℂ) = _
  rw [(normalized_eq (D.hm i) (by simp : (1:ℝ) ∈ Icc 0 1)
    (Ioo_subset_Icc_self (D.ht i k))).2,complete_third (D.hm i) (D.ht i k),
    mul_assoc,mul_div_cancel₀ _ (A_pos (D.hm i) (D.ht i k)).ne']
  simp only [topPole,offset,scale,first,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_ofNat]

/-- The full arc has zero logarithmic change. Its two improper endpoints
are handled by continuity and interval integrability. -/
theorem Principal.Closed.integrate (hf : f.Closed) (i : I) (k : J i) :
    (0:ℂ) = ((C i k).N:ℂ) * (2 * topPole D i k -
      ∑ b : Fiber s i, (coord s i k b:ℂ) * (2 * topPole D i b)) -
      (f.corr i k:ℂ) * (K (D.m i):ℂ) := by
  have ho : (1:ℝ) ∈ Icc 0 1 := by simp
  have hi (a : J i) : IntervalIntegrable (pole D i a) volume 0 1 :=
    ofReal_integrable (normalized_eq (D.hm i) ho (Ioo_subset_Icc_self (D.ht i a))).1
  let p (b : Fiber s i) (x : ℝ) := (coord s i k b:ℂ) * pole D i b x
  have h (b : Fiber s i) (_ : b ∈ Finset.univ) :
      IntervalIntegrable (p b) volume 0 1 := (hi b).const_mul _
  have hu : IntervalIntegrable (fun x => ∑ b : Fiber s i, p b x) volume 0 1 := by
    convert IntervalIntegrable.sum Finset.univ h using 1
    funext x
    rw [Finset.sum_apply]
  have hd : IntervalIntegrable (defect s i k) volume 0 1 := (hi k).sub hu
  have hw := ofReal_integrable (F_eq (D.hm i) ho).1
  have hs (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (f.f i k x:ℂ) ∈ Complex.slitPlane := by
    rcases hx.2.eq_or_lt with h1|h1
    · rw [h1,hf.terminal,Complex.ofReal_one]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    exact f.slit i k ⟨hx.1,h1⟩
  have hc : ContinuousOn (f.differential.branch i k) (Icc (0:ℝ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (hf.continuous i k)).clog hs
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
    (fun x hx => f.differential.deriv i k x hx)
    ((hd.const_mul ((C i k).N:ℂ)).sub (hw.const_mul (f.corr i k:ℂ)))
  have hz : f.differential.branch i k 1 - f.differential.branch i k 0 = 0 := by
    change Complex.log (f.f i k 1) - Complex.log (f.f i k 0) = 0
    rw [hf.terminal,f.initial,sub_self]
  rw [← hz,← he]
  unfold logarithmic
  rw [intervalIntegral.integral_sub (hd.const_mul _) (hw.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]
  unfold defect
  rw [intervalIntegral.integral_sub (hi _) hu,intervalIntegral.integral_finsetSum (f := p) h]
  simp only [p,intervalIntegral.integral_const_mul,top_integral,Principal.differential,K,F]

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
