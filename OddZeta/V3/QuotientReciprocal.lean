module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientRow
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientReciprocal · v3.0.0

The involution X ↦ X⁻¹ of the circle quotient. It converts forward
row powers at X⁻ʰ to ordinary polynomial composition at Xʰ.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

open AdjoinRoot

variable {J T P Q : F[X]} {s m : ℕ}

/-- Substitution in a polynomial depends only on the residue class of the argument. -/
theorem same_argument (he : mk J P = mk J Q) (A : F[X]) :
    mk J (A.comp P) = mk J (A.comp Q) := by
  induction A using Polynomial.induction_on' with
  | add A B ha hb => rw [add_comp, add_comp, map_add, map_add, ha, hb]
  | monomial k c => rw [monomial_comp, monomial_comp, map_mul, map_mul, map_pow, map_pow, he]

/-- Substitution preserving the circle ideal descends to its residue classes. -/
theorem same_polynomial (ht : J ∣ J.comp T) (he : mk J P = mk J Q) :
    mk J (P.comp T) = mk J (Q.comp T) := by
  rw [mk_eq_mk, ← sub_comp]
  exact ht.trans (map_dvd (compRingHom T) (mk_eq_mk.mp he))

/-- Transformation of each power of the circle equation under inversion. -/
theorem circle_inverted (ht : J ∣ X * T - 1) (m : ℕ) :
    mk J ((circle F m).comp T) = mk J (T ^ (2*m) * circle F m) := by
  have h := mk_eq_mk.mpr ht
  rw [map_mul, map_one] at h
  rw [circle_eq, pow_comp, add_comp, one_comp, pow_comp, X_comp, pow_mul T, ← mul_pow,
    map_pow, map_pow]
  apply congrArg (· ^ m)
  rw [map_add, map_one, map_pow, map_mul, map_add, map_one, map_pow, map_pow,
    mul_add, mul_one, ← mul_pow, mul_comm (mk J T) (mk J X), h, one_pow, add_comm]

/-- Every polynomial inverse of X respects the entire circle modulus. -/
theorem circle_preserved (ht : circle F s ∣ X * T - 1) :
    circle F s ∣ (circle F s).comp T := by
  rw [← mk_eq_zero, circle_inverted ht, map_mul, mk_self, mul_zero]

/-- Inverting twice acts as the identity in the quotient. -/
theorem twice_inverse (ht : circle F s ∣ X * T - 1) :
    mk (circle F s) (T.comp T) = mk (circle F s) X := by
  let J := circle F s
  have h := mk_eq_mk.mpr ht
  have hc := same_polynomial (circle_preserved ht) h
  rw [mul_comp, X_comp, one_comp, map_mul, map_one] at hc
  rw [map_mul, map_one] at h
  calc
    _ = mk J X * mk J T * mk J (T.comp T) := by unfold J; rw [h, one_mul]
    _ = _ := by unfold J; rw [mul_assoc, hc, mul_one]

/-- Inversion of the row congruence. A forward row on powers of X⁻ʰ
is transformed into the ordinary substitution Xʰ. -/
theorem invert_row (ht : circle F s ∣ X * T - 1)
    {U A W : F[X]} {N h : ℕ}
    (he : circle F s ∣ T ^ N * W.comp (T ^ h) * U - A) :
    circle F s ∣ X ^ N * W.comp (X ^ h) * U.comp T - A.comp T := by
  have hc := same_polynomial (circle_preserved ht) (mk_eq_mk.mpr he)
  have hw := same_argument (J := circle F s) (P := (T.comp T) ^ h) (Q := X ^ h)
    (by rw [map_pow, map_pow, twice_inverse ht]) W
  rw [mul_comp, mul_comp, pow_comp, comp_assoc, pow_comp, map_mul, map_mul, map_pow,
    twice_inverse ht, hw] at hc
  rw [← mk_eq_mk, map_mul, map_mul, map_pow]
  exact hc

/-- Solving the inverted congruence after multiplying by a fixed inverse.
The free scalar remains confined to the last layer. -/
theorem solve_inverted (ht : circle F s ∣ X * T - 1)
    {U R A W : F[X]} {N h : ℕ} {c : F}
    (hr : circle F s ∣ R * U.comp T - 1)
    (he : circle F s ∣ T ^ N * W.comp (T ^ h) * U - (A + C c * circle F m)) :
    circle F s ∣ X ^ N * W.comp (X ^ h) -
      (R * A.comp T + C c * (circle F m * (R * T ^ (2*m)))) := by
  have hc := mk_eq_mk.mpr (invert_row ht he)
  have hi := mk_eq_mk.mpr hr
  rw [map_mul, map_one] at hi
  rw [add_comp, mul_comp, C_comp, map_add, map_mul _ (C c), circle_inverted ht, map_mul _ (T ^ (2*m))] at hc
  rw [← mk_eq_mk]
  let J := circle F s
  calc
    _ = mk J (X ^ N * W.comp (X ^ h)) * (mk J R * mk J (U.comp T)) := by
      unfold J
      rw [hi, mul_one]
    _ = mk J R * mk J (X ^ N * W.comp (X ^ h) * U.comp T) := by
      rw [map_mul _ _ (U.comp T)]
      ring
    _ = _ := by
      unfold J
      rw [hc, map_add, map_mul, map_mul, map_mul, map_mul]
      ring

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
