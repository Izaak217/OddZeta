module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientDescartes · v3.0.0

Paired Descartes bound for two polynomials whose lower coefficients
are supported on the same exponents and have alternating relative sign.
The two free upper coefficients are handled separately.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset

variable {P Q : ℝ[X]}

/-- Matched exponents with alternating relative signs. -/
structure Paired (P Q : ℝ[X]) : Prop where
  /-- The supports coincide. -/
  same : ∀ n, P.coeff n = 0 ↔ Q.coeff n = 0
  /-- Two adjacent exponents cannot give sign changes in both polynomials. -/
  flip : ∀ n, (P.coeff n * P.coeff (n+1)) * (Q.coeff n * Q.coeff (n+1)) ≤ 0

/-- The matching condition detects the zero polynomial. -/
theorem Paired.zero (h : Paired P Q) : P = 0 ↔ Q = 0 := by
  constructor
  · intro hp
    ext n
    rw [coeff_zero, ← h.same, hp, coeff_zero]
  intro hq
  ext n
  rw [coeff_zero, h.same, hq, coeff_zero]

/-- Matched supports have equal degrees. -/
theorem Paired.degrees (h : Paired P Q) : P.natDegree = Q.natDegree := by
  by_cases hp : P = 0
  · rw [hp, h.zero.mp hp]
  have hq := mt h.zero.mpr hp
  apply Nat.le_antisymm
  · exact le_natDegree_of_ne_zero (mt (h.same _).mpr (leadingCoeff_ne_zero.mpr hp))
  exact le_natDegree_of_ne_zero (mt (h.same _).mp (leadingCoeff_ne_zero.mpr hq))

/-- Deleting the two leading terms preserves the pairing. -/
theorem Paired.erase (h : Paired P Q) : Paired P.eraseLead Q.eraseLead := by
  constructor
  · intro n
    simp only [eraseLead_coeff, h.degrees]
    split
    · exact iff_of_true rfl rfl
    exact h.same n
  intro n
  simp only [eraseLead_coeff, h.degrees]
  split_ifs <;> first | exact h.flip n | simp

/-- No variation disappears if the leading two coefficients have equal sign. -/
theorem keep (hp : 0 < P.leadingCoeff * P.nextCoeff) :
    P.eraseLead.signVariations = P.signVariations := by
  apply signVariations_eraseLead
  rcases mul_pos_iff.mp hp with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [sign_pos ha, sign_pos hb]
  rw [sign_neg ha, sign_neg hb]

/-- If the next degree is adjacent, at most one variation can be lost in
the simultaneous deletion of the leading pair. -/
theorem Paired.adjacent (h : Paired P Q) (hp : P ≠ 0) (he : P.eraseLead ≠ 0)
    (hn : P.eraseLead.natDegree + 1 = P.natDegree) :
    P.signVariations + Q.signVariations ≤
      P.eraseLead.signVariations + Q.eraseLead.signVariations + 1 := by
  have hq := mt h.zero.mpr hp
  have heq := mt h.erase.zero.mpr he
  have hp₁ : P.nextCoeff ≠ 0 := by
    intro hz
    have h₁ := natDegree_eraseLead_le_of_nextCoeff_eq_zero hz
    have h₂ := two_le_natDegree_of_nextCoeff_eraseLead he hz
    omega
  have hq₁ : Q.nextCoeff ≠ 0 := by
    intro hz
    have h₁ := natDegree_eraseLead_le_of_nextCoeff_eq_zero hz
    have h₂ := two_le_natDegree_of_nextCoeff_eraseLead heq hz
    rw [h.erase.degrees, h.degrees] at hn
    omega
  have ha := h.flip P.eraseLead.natDegree
  have hx : P.coeff P.eraseLead.natDegree = P.nextCoeff := by
    rw [← leadingCoeff_eraseLead_eq_nextCoeff hp₁, leadingCoeff,
      eraseLead_coeff_of_ne _ (by omega)]
  have hy : Q.coeff P.eraseLead.natDegree = Q.nextCoeff := by
    rw [h.erase.degrees, ← leadingCoeff_eraseLead_eq_nextCoeff hq₁, leadingCoeff,
      eraseLead_coeff_of_ne _ (by rw [← h.erase.degrees, ← h.degrees]; omega)]
  rw [hx, hy, hn, ← leadingCoeff, h.degrees, ← leadingCoeff, mul_comm P.nextCoeff,
    mul_comm Q.nextCoeff] at ha
  have hb : 0 < P.leadingCoeff * P.nextCoeff ∨ 0 < Q.leadingCoeff * Q.nextCoeff := by
    by_contra! hh
    exact (not_lt_of_ge ha) (mul_pos_of_neg_of_neg
      (lt_of_le_of_ne hh.1 (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hp₁))
      (lt_of_le_of_ne hh.2 (mul_ne_zero (leadingCoeff_ne_zero.mpr hq) hq₁)))
  have hP := signVariations_le_eraseLead_succ P
  have hQ := signVariations_le_eraseLead_succ Q
  rcases hb with hb|hb <;> have hh := keep hb <;> omega

/-- A single remaining monomial has no variations. -/
theorem mono_zero (he : P.eraseLead = 0) : P.signVariations = 0 := by
  have ha := P.eraseLead_add_monomial_natDegree_leadingCoeff
  rw [he, zero_add] at ha
  rw [← ha, signVariations_monomial]

/-- Paired variation bound, with one extra unit charged for a possible
zero at the origin. Positive roots are counted with multiplicity. -/
theorem Paired.bound {P Q : ℝ[X]} (h : Paired P Q) (hp : P ≠ 0) {e : ℕ} (he : e ≤ 1)
    (h0 : e = 1 → P.coeff 0 = 0) :
    P.signVariations + Q.signVariations + e ≤ P.natDegree := by
  by_cases hz : P.eraseLead = 0
  · rw [mono_zero hz, mono_zero (h.erase.zero.mp hz)]
    by_contra! hh
    have hc := h0 (by omega)
    exact (leadingCoeff_ne_zero.mpr hp)
      (by rw [leadingCoeff, show P.natDegree = 0 by omega]; exact hc)
  have hd : P.eraseLead.natDegree < P.natDegree :=
    (eraseLead_natDegree_lt_or_eraseLead_eq_zero P).resolve_right hz
  have ha := h.erase.bound hz he (fun ho => by
    rw [eraseLead_coeff_of_ne _ (by omega), h0 ho])
  by_cases heq : P.eraseLead.natDegree + 1 = P.natDegree
  · have h₁ := h.adjacent hp hz heq
    omega
  have h₁ := signVariations_le_eraseLead_succ P
  have h₂ := signVariations_le_eraseLead_succ Q
  omega
termination_by P.natDegree
decreasing_by exact hd


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
