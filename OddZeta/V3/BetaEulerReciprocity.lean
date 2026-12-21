module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerRectangle
public import OddZeta.V3.BetaEulerCoefficients
public import OddZeta.V3.BetaEulerLog
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerReciprocity · v3.0.0

The reciprocal integral formula with its principal logarithm.
No singular limiting interchanges are needed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


/-- Continuity of a compact-coordinate differential at a point of the path. -/
theorem first_cont (a : Slot q) (hx : x ∈ Ico (0:ℝ) 1) : ContinuousAt (first a) x :=
  (continuousAt_id.pow _).div (Y_cont q).continuousAt (Y_pos (level_pos a) hx).ne'

/-- Each separated product is integrable on the real rectangle. -/
theorem product_integrable (k a : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (productTerm k a) (rect s t) (volume.prod volume) := by
  refine rect_integrable ?_ hs ht
  intro x hx y hy
  exact continuousAt_const.mul
    ((Complex.continuous_ofReal.continuousAt.comp ((first_cont (opposite a) hx).comp
       (f := Prod.fst) (x := (x,y)) continuous_fst.continuousAt)).mul
      (Complex.continuous_ofReal.continuousAt.comp ((first_cont a hy).comp
        (f := Prod.snd) (x := (x,y)) continuous_snd.continuousAt)))

/-- Exact separated integral for one term. -/
theorem product_integral (k a : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ z in rect s t, productTerm k a z ∂volume.prod volume) =
      weight k a * ((I (opposite a) s:ℂ)*I a t) := by
  unfold productTerm rect I
  rw [integral_const_mul,← intervalIntegral.integral_ofReal,← intervalIntegral.integral_ofReal,
    intervalIntegral.integral_of_le hs.1.le,intervalIntegral.integral_of_le ht.1.le]
  exact congrArg (weight k a * ·) (setIntegral_prod_mul
    (fun x => (first (opposite a) x:ℂ)) (fun y => (first a y:ℂ)) (Ioc 0 s) (Ioc 0 t))

/-- Integral of the antisymmetric mixed rate. -/
theorem mixed_bilinear (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ z in rect s t, mixed k z.1 z.2 - mixed (opposite k) z.2 z.1 ∂volume.prod volume) =
      bilinear k s t := by
  have he : EqOn (fun z : ℝ × ℝ => mixed k z.1 z.2 - mixed (opposite k) z.2 z.1)
      (fun z => ∑ a : Slot q, productTerm k a z) (rect s t) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact weighted_mixed k ⟨hx.1,hx.2.trans_lt hs.2⟩ ⟨hy.1,hy.2.trans_lt ht.2⟩
  have hr : MeasurableSet (rect s t) := measurableSet_Ioc.prod measurableSet_Ioc
  rw [setIntegral_congr_fun hr he,integral_finsetSum _ (fun a _ => product_integrable k a hs ht)]
  exact Finset.sum_congr rfl (fun a _ => product_integral k a hs ht)

/-- The smooth part has the elementary axis corrections and a finite bilinear term. -/
theorem smooth_difference (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    remainder k s t - remainder (opposite k) t s =
      (correction q s:ℂ) - correction q t + bilinear k s t := by
  have hi := rect_integrable (f := fun z => mixed k z.1 z.2)
    (fun _ hx _ hy => mixed_cont k hx hy) hs ht
  rw [← mixed_bilinear k hs ht,integral_sub hi (rect_reverse_integrable k hs ht),
    rect_integral k hs ht,rect_reverse k hs ht]
  ring

/-- Reciprocity (3) for the actual Euler integrals, including the
principal branch constant. The proof works without the oddness restriction. -/
theorem reciprocity (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    J k s t - J (opposite k) t s =
      (L q s:ℂ) - L q t - Complex.log (-root k) +
        ∑ a : Slot q, weight k a * ((I (opposite a) s:ℂ)*I a t) := by
  rw [split_integral k hs ht,split_integral (opposite k) ht hs,
    add_sub_add_comm,basic_difference k hs ht,smooth_difference k hs ht,L,L,
    Complex.ofReal_add,Complex.ofReal_add,bilinear]
  ring


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
