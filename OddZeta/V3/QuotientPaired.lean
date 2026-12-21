module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientDescartes
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientPaired · v3.0.0

Two extra columns are available at the two highest powers.
Together with the paired bound, the s+2 roots force both rows to vanish.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset

variable {P Q : ℝ[X]} {s : ℕ}

/-- Remove one top coefficient if present. -/
theorem cut_one {n : ℕ} (hn : 0 < n) (h : P.natDegree ≤ n) :
    ∃ A : ℝ[X], A.natDegree < n ∧ (∀ k < n, A.coeff k = P.coeff k) ∧
      P.signVariations ≤ A.signVariations + 1 ∧ (A = 0 → P.signVariations = 0) := by
  rcases lt_or_eq_of_le h with hl|he
  · exact ⟨P, hl, fun _ _ => rfl, Nat.le_succ _, fun hz => by simp [hz]⟩
  have hd := eraseLead_natDegree_le P
  exact ⟨P.eraseLead, by omega, fun k hk => eraseLead_coeff_of_ne _ (by omega),
    signVariations_le_eraseLead_succ P, mono_zero⟩

/-- Cut away the two high coefficients, recording the maximum loss in variation. -/
theorem cut_two (hs : 4 ≤ s) (h : P.natDegree < s) :
    ∃ A : ℝ[X], A.natDegree < s-2 ∧ (∀ k < s-2, A.coeff k = P.coeff k) ∧
      P.signVariations ≤ A.signVariations + 2 ∧ (A = 0 → P.signVariations ≤ 1) := by
  obtain ⟨T, hd, hc, hv, _⟩ := cut_one (P := P) (n := s-1) (by omega) (by omega)
  obtain ⟨A, hd', hc', hv', hz⟩ := cut_one (P := T) (n := s-2) (by omega) (by omega)
  exact ⟨A, hd', fun k hk => (hc' k hk).trans (hc k (by omega)), by omega,
    fun he => by have := hz he; omega⟩

/-- Number of rows with even sample index. -/
def evens (s : ℕ) : ℕ := (s+3)/2

/-- Number of rows with odd sample index. -/
def odds (s : ℕ) : ℕ := (s+2)/2

/-- If the lower coefficients match and alternate in relative sign,
then s+2 roots of the prescribed signs leave only the zero pair.
The exceptional even row may be at the origin. -/
theorem paired_zero (hs : 4 ≤ s) (hp : P.natDegree < s) (hq : Q.natDegree < s)
    (hmatch : ∀ k < s-2, P.coeff k = 0 ↔ Q.coeff k = 0)
    (hflip : ∀ k, k+1 < s-2 →
      P.coeff k * P.coeff (k+1) * (Q.coeff k * Q.coeff (k+1)) ≤ 0)
    {e : ℕ} (he : e ≤ 1) (h0 : e = 1 → P.coeff 0 = 0)
    (hr : P ≠ 0 → evens s ≤ P.signVariations + e)
    (hr' : Q ≠ 0 → odds s ≤ Q.signVariations) : P = 0 ∧ Q = 0 := by
  obtain ⟨A, hA, hAc, hAv, hAz⟩ := cut_two hs hp
  obtain ⟨B, hB, hBc, hBv, hBz⟩ := cut_two hs hq
  have h : Paired A B := by
    constructor
    · intro k
      by_cases hk : k < s-2
      · rw [hAc k hk, hBc k hk]
        exact hmatch k hk
      rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < k by omega),
        coeff_eq_zero_of_natDegree_lt (show B.natDegree < k by omega)]
    intro k
    by_cases hk : k+1 < s-2
    · rw [hAc k (by omega), hAc _ hk, hBc k (by omega), hBc _ hk]
      exact hflip k hk
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < k+1 by omega)]
    simp
  unfold evens at hr
  unfold odds at hr'
  by_cases ha : A = 0
  · have hv := hAz ha
    have hv' := hBz (h.zero.mp ha)
    exact ⟨by by_contra hh; have := hr hh; omega, by by_contra hh; have := hr' hh; omega⟩
  have hb := mt h.zero.mpr ha
  have hne : P ≠ 0 := by
    intro hz
    exact (leadingCoeff_ne_zero.mpr ha)
      (by rw [leadingCoeff, hAc _ hA, hz, coeff_zero])
  have hne' : Q ≠ 0 := by
    intro hz
    exact (leadingCoeff_ne_zero.mpr hb)
      (by rw [leadingCoeff, hBc _ hB, hz, coeff_zero])
  have hd := h.bound ha he (fun h₁ => by rw [hAc _ (by omega), h0 h₁])
  have hroot := hr hne
  have hroot' := hr' hne'
  omega


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
