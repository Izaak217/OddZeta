module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterPair
import Mathlib.Tactic.Ring

/-! # The power map on the labelled pair and transversality · v3.0.0

The coordinate calculation is on the removed divisor, before the
localization twist. A free coordinate exhibits the nonzero differential
on every intersection of marked faces through a divisor point.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Pair

open Finset

variable {K : Type} [Field K] {d n N : ℕ} {z : K}

/-- The coordinatewise (N+1)-st power on the labelled torus divisor. -/
def power (hz : z ^ N = 1) (t : Divisor z d) : Divisor z d :=
  ⟨fun i => t.val i ^ (N+1), by
    change z * (∏ i, t.val i ^ (N+1)) = 1
    calc
      _ = z ^ (N+1) * (∏ i, t.val i) ^ (N+1) := by rw [prod_pow, pow_succ z, hz, one_mul]
      _ = 1 := by rw [← mul_pow, t.property, one_pow]⟩

/-- Every marked one face is mapped to itself, including the distinguished face. -/
theorem power_face (hz : z ^ N = 1) (t : Divisor z d) (i : Fin (d+1)) (h : t.val i = 1) :
    (power hz t).val i = 1 := by
  change t.val i ^ (N+1) = 1
  rw [h, one_pow]

/-- Under the product chart this is exactly the usual torus power map. -/
theorem power_chart (hz : z ^ N = 1) (hz' : z ≠ 0) (t : Divisor z d) (i : Fin d) :
    (sliceEquiv hz' one_ne_zero d (power hz t)).val i =
      (sliceEquiv hz' one_ne_zero d t).val i ^ (N+1) := rfl

/-- Intertwining on the designated face, giving the next lower pair. -/
theorem power_last (hz : z ^ N = 1) (t : Divisor z (d+1)) (ht : t.val (Fin.last (d+1)) = 1) :
    faceEquiv z d ⟨power hz t, power_face hz t _ ht⟩ =
      power hz (faceEquiv z d ⟨t, ht⟩) := rfl

/-- Coefficient of the one-variable normal equation. -/
def slope (z : K) (t : Fin n → K) (i : Fin n) : K :=
  -(z * ∏ j ∈ univ \ {i}, t j)

/-- The normal polynomial is affine in each coordinate. -/
theorem coordinate (z : K) (t : Fin n → K) (i : Fin n) (x : K) :
    normal z (Function.update t i x) = 1 + slope z t i * x := by
  rw [normal, prod_update_of_mem (mem_univ i), slope]
  ring

/-- Formula for the normal derivative times its coordinate. -/
theorem slope_mul (z : K) (t : Fin n → K) (i : Fin n) :
    slope z t i * t i = -(z * ∏ j, t j) := by
  have h := coordinate z t i (t i)
  rw [Function.update_eq_self, normal] at h
  exact add_left_cancel (h.symm.trans (sub_eq_add_neg _ _))

/-- The normal derivative at the last coordinate has no denominator. -/
theorem slope_last (z : K) (t : Fin (d+1) → K) :
    slope z t (Fin.last d) = -(z * ∏ i, Fin.init t i) := by
  have h := coordinate z t (Fin.last d) 1
  rw [normal, split, Fin.init_update_last, Function.update_self, mul_one, mul_one] at h
  exact add_left_cancel (h.symm.trans (sub_eq_add_neg _ _))

/-- The indicated partial derivative is nonzero on the whole divisor. -/
theorem slope_ne (t : Divisor z d) (i : Fin (d+1)) : slope z t.val i ≠ 0 := by
  apply left_ne_zero_of_mul (b := t.val i)
  rw [slope_mul, t.property, neg_ne_zero]
  exact one_ne_zero

/-- Restricting to any face stratum through the point leaves a free
direction with nonzero normal derivative. All faces through the point
stay fixed along this coordinate line. -/
theorem transverse (hz : z ≠ 1) (t : Divisor z d) :
    ∃ i : Fin (d+1), slope z t.val i ≠ 0 ∧
      ∀ j, t.val j = 0 ∨ t.val j = 1 → ∀ x, Function.update t.val i x j = t.val j := by
  obtain ⟨i, hi⟩ := free_coordinate hz t
  refine ⟨i, slope_ne t i, ?_⟩
  intro j hj x
  have he : j ≠ i := by
    rintro rfl
    exact hi (hj.resolve_left (divisor_ne t j))
  exact Function.update_of_ne he _ _

end OddZeta.V3.Character.Cube.Pair

#lint+ docBlameThm
