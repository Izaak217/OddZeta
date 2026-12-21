module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientFilter
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientOrbit · v3.0.0

Shift windows §§3,6. Polynomial proof of the exact divisibility condition on a
single orbit. In characteristic zero the substitution X ↦ X^h retains every
multiplicity at a nonzero point. No irreducibility of X^r−c is assumed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial

variable {F : Type*} [Field F]

/-- A nonzero constant in the ideal of two polynomials gives a Bézout certificate. -/
theorem coprime_of_constant {A B U V : F[X]} {c : F} (hc : c ≠ 0)
    (he : U * A - V * B = C c) : IsCoprime A B := by
  refine ⟨C c⁻¹ * U, -C c⁻¹ * V, ?_⟩
  calc
    _ = C c⁻¹ * (U * A - V * B) := by ring
    _ = 1 := by rw [he, ← map_mul, inv_mul_cancel₀ hc, map_one]

/-- Distinct cross-powers separate two orbits over the original coefficient field. -/
theorem orbit_coprime {c e : F} {r t : ℕ} (hne : e ^ r ≠ c ^ t) :
    IsCoprime (X ^ r - C c) (X ^ t - C e) := by
  obtain ⟨U, hU⟩ := sub_dvd_pow_sub_pow (X ^ r) (C c) t
  obtain ⟨V, hV⟩ := sub_dvd_pow_sub_pow (X ^ t) (C e) r
  apply coprime_of_constant (U := U) (V := V) (sub_ne_zero.mpr hne)
  rw [mul_comm U, mul_comm V, ← hU, ← hV, ← pow_mul, ← pow_mul,
    Nat.mul_comm r t, map_sub, map_pow, map_pow]
  ring

/-- A positive representative of an inverse exponent works also for orbit length one. -/
theorem inverse_exponent {h r : ℕ} (hh : 0 < h) (hr : 0 < r) (hc : h.Coprime r) :
    ∃ a b : ℕ, h * a = 1 + r * b := by
  by_cases he : r = 1
  · exact ⟨1, h - 1, by rw [he, mul_one, one_mul]; omega⟩
  obtain ⟨a, _, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  exact ⟨a, h * a / r, by simpa only [ha] using (Nat.mod_add_div (h * a) r).symm⟩

/-- The polynomial T giving the inverse substitution on the reduced orbit.
The two congruences are modulo X^r−c^h in the target variable. -/
theorem orbit_inverse {h r : ℕ} {c : F} (hc : c ≠ 0) (hh : 0 < h) (hr : 0 < r)
    (hcop : h.Coprime r) :
    ∃ T : F[X], X ^ r - C (c ^ h) ∣ T ^ r - C c ∧
      X ^ r - C (c ^ h) ∣ T ^ h - X := by
  obtain ⟨a, b, hab⟩ := inverse_exponent hh hr hcop
  let u := (c ^ b)⁻¹
  have hu : u * c ^ b = 1 := inv_mul_cancel₀ (pow_ne_zero _ hc)
  have h₁ : u ^ r * (c ^ h) ^ a = c := by
    rw [← pow_mul, hab, pow_add, pow_one, Nat.mul_comm r b, pow_mul, mul_left_comm,
      ← mul_pow, hu, one_pow, mul_one]
  have h₂ : u ^ h * (c ^ h) ^ b = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow, hu, one_pow]
  refine ⟨C u * X ^ a, ?_, ?_⟩
  · have he : (C u * X ^ a) ^ r - C c =
        C u ^ r * ((X ^ r) ^ a - C (c ^ h) ^ a) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm a r, pow_mul, mul_sub, ← map_pow, ← map_pow,
        ← map_mul, h₁]
    rw [he]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _
  · have he : (C u * X ^ a) ^ h - X =
        X * (C u ^ h * ((X ^ r) ^ b - C (c ^ h) ^ b)) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm a h, hab, pow_add, pow_one, pow_mul,
        mul_sub (C u ^ h), ← map_pow, ← map_pow, ← map_mul, h₂, map_one]
      ring
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _) _

/-- Divisibility descends from the original orbit to its image under an admissible step. -/
theorem orbit_descent {h r : ℕ} {c : F} (hc : c ≠ 0) (hh : 0 < h) (hr : 0 < r)
    (hcop : h.Coprime r) (P : F[X]) (hp : X ^ r - C c ∣ P.comp (X ^ h)) :
    X ^ r - C (c ^ h) ∣ P := by
  obtain ⟨T, hT, hinv⟩ := orbit_inverse hc hh hr hcop
  have hd : (X ^ r - C c).comp T ∣ (P.comp (X ^ h)).comp T :=
    map_dvd (compRingHom T) hp
  rw [sub_comp, X_pow_comp, C_comp, comp_assoc, X_pow_comp] at hd
  have he : T ^ h - X ∣ P.comp (T ^ h) - P := by
    have hx := sub_dvd_eval_sub (T ^ h) X (P.map C)
    rw [eval_map, eval_map] at hx
    change T ^ h - X ∣ P.comp (T ^ h) - P.comp X at hx
    rwa [comp_X] at hx
  simpa only [sub_sub_cancel] using dvd_sub (hT.trans hd) (hinv.trans he)

/-- The geometric difference quotient is coprime to the original orbit.
This prevents a spurious gain of multiplicity under the step map. -/
theorem orbit_factor [CharZero F] {h : ℕ} {c : F} (hc : c ≠ 0) (hh : 0 < h) (r : ℕ) :
    ∃ V : F[X], (X ^ h) ^ r - C (c ^ h) = (X ^ r - C c) * V ∧
      IsCoprime (X ^ r - C c) V := by
  obtain ⟨U, hU⟩ := sub_dvd_pow_sub_pow (X : F[X]) (C c) h
  rw [← map_pow] at hU
  have he := congrArg (fun p : F[X] => (derivative p).eval c) hU
  simp only [derivative_sub, derivative_X_pow, derivative_C, derivative_mul, derivative_X,
    sub_zero, one_mul, eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_C, sub_self,
    zero_mul, add_zero] at he
  have hne : U.eval c ≠ 0 := by
    rw [← he]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hh.ne') (pow_ne_zero _ hc)
  have huv : X - C c ∣ U - C (U.eval c) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨V, hV⟩ := huv
  have hco : IsCoprime (X - C c) U := by
    apply coprime_of_constant (U := -V) (V := -1) hne
    rw [neg_mul, mul_comm V, ← hV]
    ring
  refine ⟨U.comp (X ^ r), ?_, ?_⟩
  · have hcmp := congrArg (fun p : F[X] => p.comp (X ^ r)) hU
    simp only [sub_comp, X_pow_comp, C_comp, mul_comp, X_comp] at hcmp
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact hcmp
  · have hk : IsCoprime ((X - C c).comp (X ^ r)) (U.comp (X ^ r)) :=
      hco.map (compRingHom (X ^ r))
    rwa [sub_comp, X_comp, C_comp] at hk

/-- Exact multiplicity criterion on a full orbit at an admissible step. -/
theorem orbit_iff [CharZero F] {h r : ℕ} {c : F} (hc : c ≠ 0) (hh : 0 < h)
    (hr : 0 < r) (hcop : h.Coprime r) (d : ℕ) (P : F[X]) :
    (X ^ r - C c) ^ d ∣ P.comp (X ^ h) ↔ (X ^ r - C (c ^ h)) ^ d ∣ P := by
  obtain ⟨V, hV, hco⟩ := orbit_factor hc hh r
  constructor
  · induction d generalizing P with
    | zero => simp
    | succ d ih =>
      intro hp
      rw [pow_succ'] at hp ⊢
      obtain ⟨Q, rfl⟩ := orbit_descent hc hh hr hcop P ((dvd_mul_right _ _).trans hp)
      rw [mul_comp, sub_comp, X_pow_comp, C_comp, hV, mul_assoc,
        mul_dvd_mul_iff_left (X_pow_sub_C_ne_zero hr c)] at hp
      exact mul_dvd_mul_left _ (ih Q (hco.pow_left.dvd_of_dvd_mul_left hp))
  · intro hp
    have hd : ((X ^ r - C (c ^ h)) ^ d).comp (X ^ h) ∣ P.comp (X ^ h) :=
      map_dvd (compRingHom (X ^ h)) hp
    rw [pow_comp, sub_comp, X_pow_comp, C_comp, hV, mul_pow] at hd
    exact (dvd_mul_right _ _).trans hd

/-- Substitution by a positive power of X reflects polynomial divisibility.
The remainder keeps strictly smaller degree under this substitution. -/
theorem power_substitution_iff {g : ℕ} (hg : 0 < g) {D : F[X]} (hD : D.Monic)
    (P : F[X]) : D.comp (X ^ g) ∣ P.comp (X ^ g) ↔ D ∣ P := by
  refine ⟨fun hp => ?_, map_dvd (compRingHom (X ^ g))⟩
  by_contra hne
  have hR : P %ₘ D ≠ 0 := (modByMonic_eq_zero_iff_dvd hD).not.mpr hne
  have hr : D.comp (X ^ g) ∣ (P %ₘ D).comp (X ^ g) := by
    rw [modByMonic_eq_sub_mul_div, sub_comp, mul_comp]
    exact dvd_sub hp (dvd_mul_right _ _)
  have hr0 : (P %ₘ D).comp (X ^ g) ≠ 0 := by
    rw [← leadingCoeff_ne_zero, leadingCoeff_comp (by rwa [natDegree_X_pow, ← Nat.pos_iff_ne_zero])]
    simpa using hR
  have hle := natDegree_le_of_dvd hr hr0
  rw [natDegree_comp, natDegree_comp, natDegree_X_pow] at hle
  exact not_lt.mpr hle (Nat.mul_lt_mul_of_pos_right
    (natDegree_lt_natDegree hR (degree_modByMonic_lt P hD)) hg)

/-- A collision reduces an orbit by exactly gcd(h,r). The original multiplicity
survives, with the damping raised to h/gcd(h,r). -/
theorem orbit_iff_gcd [CharZero F] {h r : ℕ} {c : F} (hc : c ≠ 0) (hh : 0 < h)
    (hr : 0 < r) (d : ℕ) (P : F[X]) :
    (X ^ r - C c) ^ d ∣ P.comp (X ^ h) ↔
      (X ^ (r / h.gcd r) - C (c ^ (h / h.gcd r))) ^ d ∣ P := by
  have hg := Nat.gcd_pos_of_pos_left r hh
  have h₁ := Nat.gcd_dvd_left h r
  have h₂ := Nat.gcd_dvd_right h r
  have hh' := Nat.div_pos (Nat.le_of_dvd hh h₁) hg
  have hr' := Nat.div_pos (Nat.le_of_dvd hr h₂) hg
  rw [← orbit_iff hc hh' hr' (Nat.coprime_div_gcd_div_gcd hg),
    ← power_substitution_iff hg ((monic_X_pow_sub_C c hr'.ne').pow d),
    pow_comp, sub_comp, C_comp, X_pow_comp, comp_assoc, X_pow_comp,
    ← pow_mul, ← pow_mul, Nat.mul_div_cancel' h₁, Nat.mul_div_cancel' h₂]

end OddZeta.V3.Quotient

#lint+ docBlameThm
