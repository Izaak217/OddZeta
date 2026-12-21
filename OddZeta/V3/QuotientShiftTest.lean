module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientDefect
public import OddZeta.V3.QuotientAdjusted
public import OddZeta.V3.QuotientProfile
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientShiftTest · v3.0.0

Three classes of origins are tested against a fixed pair of polynomials.
The two even classes supply opposite signs for the harmonic correction.
The odd class shifts a missing beta moment to the eta coordinates.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Origins

open Polynomial Finset

open Obstruction

variable {s m n h b : ℕ} {H U T P Q : ℂ[X]} {γ : ℂ}

/-- Delay the numerator and the observation by the same amount,
including the trivial quotient by the constant polynomial one. -/
theorem offset (hH : H.Monic) (h₀ : H.coeff 0 ≠ 0) (A P : ℂ[X]) (b j : ℕ) :
    residual H (A * (X^b * P)) (b+j) = residualLinear H j (A*P) := by
  rw [mul_left_comm, Nat.add_comm]
  by_cases hp : 0 < H.natDegree
  · exact residual_delay hH h₀ hp (A*P) j b
  have he : H = 1 := by
    have hd := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hp)
    have hl := hH.coeff_natDegree
    rw [Nat.eq_zero_of_not_pos hp] at hl
    rwa [hl, map_one] at hd
  rw [he]
  exact (residual_zero monic_one (one_dvd _) _).trans (residual_zero monic_one (one_dvd _) _).symm

/-- A kernel at origin zero also tests the shifted beta coordinate
when the adjusted harmonic weights coincide. -/
theorem shifted (hH : H.Monic) (h₀ : H.coeff 0 ≠ 0) (hb : Required H U T γ s n b h)
    {δ : ℂ} (hp : Tests H U T δ s n h P Q)
    (he : γ * moment 2 1 0 (-1) (X^b * P) = δ * moment 2 1 0 (-1) P) :
    moment 2 0 (s-1) (-1) (X^b * P) = 0 := by
  apply hb.2 _ (X^b * Q)
  intro j
  rw [offset (circle_monic s) (circle_zero s), offset hH h₀, he]
  exact hp j

/-- The two even classes annihilate all beta moments for their
respective signs of the harmonic term. -/
theorem even_moments (hH : H.Monic) (h₀ : H.coeff 0 ≠ 0)
    (r : ℕ) (hr : r = 0 ∨ r = 2)
    (hb : ∀ i : Fin (m+1), Required H U T γ (m+1) n (4*i.val+r) h)
    (hp : Tests H U T (if r = 0 then γ else -γ) (m+1) n h P Q) :
    ∀ k ≤ m, moment 2 0 k (-1) P = 0 := by
  apply profile_vanish (m := m) r 0 P
  intro i
  have he : (4*i.val+r)%2 = 0 := by omega
  have ht := zero_origin he 1 P
  change (-1 : ℂ)^((4*i.val+r)/2) * moment 2 1 0 (-1) (X^(4*i.val+r)*P) =
    moment 2 1 0 (-1) P at ht
  have hγ : γ * moment 2 1 0 (-1) (X^(4*i.val+r)*P) =
      (if r = 0 then γ else -γ) * moment 2 1 0 (-1) P := by
    rcases hr with rfl|rfl
    · rw [show (4*i.val+0)/2 = 2*i.val by omega, pow_mul, neg_one_sq, one_pow, one_mul] at ht
      rw [ht, ite_eq_left rfl]
    · rw [show (4*i.val+2)/2 = 2*i.val+1 by omega, pow_succ, pow_mul,
        neg_one_sq, one_pow, one_mul, neg_mul, one_mul] at ht
      rw [← ht, ite_eq_right (by decide : (2:ℕ) ≠ 0)]
      ring
  have hm := shifted hH h₀ (hb i) hp hγ
  rw [Nat.add_sub_cancel] at hm
  rw [← even_origin he, Fin.val_zero, hm, mul_zero]

/-- The odd class annihilates all eta moments on any unadjusted
kernel vector whose beta coordinates vanish. -/
theorem odd_moments (hH : H.Monic) (h₀ : H.coeff 0 ≠ 0)
    (hb : ∀ i : Fin (m+1), Required H U T γ (m+1) n (4*i.val+1) h)
    (hp : Tests H U T 0 (m+1) n h P Q)
    (hβ : moment 2 0 0 (-1) P = 0) :
    ∀ k ≤ m, moment 2 1 k (-1) P = 0 := by
  apply profile_vanish (m := m) 1 1 P
  intro i
  let b := 4*i.val+1
  have hne : b%2 ≠ 0 := by unfold b; omega
  have ht : (turn b 0).val = 1 := by rw [turn, ite_eq_right hne]; rfl
  have hu : (turn b 1).val = 0 := by rw [turn, ite_eq_right hne]; rfl
  have hz := profile_eval 0 b 0 P
  rw [ht, show (profile 0 0 P).eval (b : ℂ) = moment 2 0 0 (-1) P by simp [profile], hβ] at hz
  have hφ : phase ℂ b 0 ≠ 0 := by
    simp [phase]
  have ha : γ * moment 2 1 0 (-1) (X^b*P) = 0 * moment 2 1 0 (-1) P := by
    rw [(mul_eq_zero.mp hz).resolve_left hφ, mul_zero, zero_mul]
  have hm := shifted hH h₀ (hb i) hp ha
  rw [Nat.add_sub_cancel] at hm
  rw [← profile_eval m b, hu, hm, mul_zero]


end OddZeta.V3.Quotient.Window.Origins

#lint+ docBlameThm
