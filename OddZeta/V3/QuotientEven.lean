module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientShort
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientEven · v3.0.0

Shift windows §4.3. An even orbit reaches the last circle layer.
Modulo X²+1 the two constant jets are encoded by a constant polynomial
and the two opposite jets by X. Their incompatibility follows from
reflection. No choice of square root of −1 is required.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

variable {s r : ℕ}

/-- The basic circle equation is fixed by reflection. -/
theorem circle_one_reflect : (circle F 1).comp (-X) = circle F 1 := by
  rw [circle, pow_one, sub_comp, pow_comp, X_comp, neg_sq, C_comp]

/-- For r even and positive, X^r−(−1)^(r/2) has exactly one circle factor
and the remaining unit is even. -/
theorem factor_even [CharZero F] (hr : Even r) (hr0 : 0 < r) :
    ∃ W : F[X], X ^ r - C ((-1) ^ (r / 2)) = circle F 1 * W ∧
      IsCoprime (circle F 1) W ∧ W.comp (-X) = W := by
  obtain ⟨k, hk⟩ := hr
  have hk' : r / 2 = k := by omega
  obtain ⟨W, he, hc⟩ := orbit_factor (neg_ne_zero.mpr (one_ne_zero (α := F)))
    (by omega : 0 < k) 2
  rw [← pow_mul, show k * 2 = r by omega] at he
  have hw : X ^ r - C ((-1) ^ (r / 2)) = circle F 1 * W := by
    rw [hk', circle, pow_one]
    exact he
  refine ⟨W, hw, by simpa [circle] using hc, ?_⟩
  apply mul_left_cancel₀ (circle_monic 1).ne_zero
  have hcomp := congrArg (fun P : F[X] => P.comp (-X)) hw
  rw [sub_comp, pow_comp, X_comp, (show Even r from ⟨k, hk⟩).neg_pow,
    C_comp, mul_comp, circle_one_reflect, hw] at hcomp
  exact hcomp.symm

/-- A unit that is even in X cannot turn the opposite jets X into a scalar. -/
theorem opposite_ne_scalar [CharZero F] {W : F[X]} (hc : IsCoprime (circle F 1) W)
    (hw : W.comp (-X) = W) (a : F) : ¬circle F 1 ∣ W * X - C a := by
  intro he
  have hflip : (circle F 1).comp (-X) ∣ (W * X - C a).comp (-X) :=
    map_dvd (compRingHom (-X)) he
  rw [circle_one_reflect, sub_comp, mul_comp, hw, X_comp, C_comp] at hflip
  have h := dvd_sub he hflip
  rw [show W * X - C a - (W * -X - C a) = C (2 : F) * (W * X) by
    rw [map_ofNat]; ring] at h
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  have hmul := dvd_mul_of_dvd_right h (C (2 : F)⁻¹)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul] at hmul
  have hX := hc.dvd_of_dvd_mul_left hmul
  have hle := natDegree_le_of_dvd hX X_ne_zero
  rw [circle_degree, natDegree_X] at hle
  omega

/-- At the final circle layer the only short representatives are scalar
multiples of the optional vector. -/
theorem last_layer (hs : 4 ≤ s) {A B : F[X]}
    (h : circle F (s - 1) * A ∈ short s (circle F s) (circle F (s - 1) * B)) :
    ∃ c : F, circle F 1 ∣ A - C c * B := by
  obtain ⟨Q, c, hq, hd⟩ := h
  have hfac : circle F s = circle F (s - 1) * circle F 1 := by
    rw [circle, circle, circle, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hfac, show circle F (s - 1) * A - (Q + C c * (circle F (s - 1) * B)) =
      circle F (s - 1) * (A - C c * B) - Q by ring] at hd
  have hq0 : Q = 0 := by
    have hQ := dvd_sub (dvd_mul_right (circle F (s - 1)) (A - C c * B))
      ((dvd_mul_right _ _).trans hd)
    rw [sub_sub_cancel] at hQ
    exact zero_of_small hQ (by rw [circle_degree]; omega)
  rw [hq0, sub_zero, mul_dvd_mul_iff_left (circle_monic (s - 1)).ne_zero] at hd
  exact ⟨c, hd⟩

/-- Even-length obstruction. The common normalization L takes the unit U
to X and the generator B of the top layer to a scalar, modulo X²+1. -/
theorem even_impossible [CharZero F] (hr : Even r) (hr0 : 0 < r) (hs : 4 ≤ s)
    {L U B : F[X]} {a : F} (hu : circle F 1 ∣ L * U - X)
    (hb : circle F 1 ∣ L * B - C a) :
    ¬∀ j < s, X ^ (r * j) * U ∈ short s (circle F s) (circle F (s - 1) * B) := by
  intro h
  obtain ⟨W, he, hc, hw⟩ := factor_even (F := F) hr hr0
  let P : F[X] := (X - C ((-1) ^ (r / 2))) ^ (s - 1)
  have hp : P.natDegree < s := by
    unfold P
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    omega
  have hv := short_comp h hp
  unfold P at hv
  rw [pow_comp, sub_comp, X_comp, C_comp, he, mul_pow, mul_assoc,
    show circle F 1 ^ (s - 1) = circle F (s - 1) by rw [circle, pow_one, circle]] at hv
  obtain ⟨c, hd⟩ := last_layer hs hv
  apply opposite_ne_scalar (W := W ^ (s - 1)) hc.pow_right (by rw [pow_comp, hw]) (c * a)
  rw [map_mul, show W ^ (s - 1) * X - C c * C a =
    L * (W ^ (s - 1) * U - C c * B) - W ^ (s - 1) * (L * U - X) + C c * (L * B - C a) by ring]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hu _))
    (dvd_mul_of_dvd_right hb _)

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
