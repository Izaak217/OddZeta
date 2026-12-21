module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientShiftTest
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientOrigins · v3.0.0

Opposite harmonic signs cannot both rescue the dimension defect.
The proof uses only a finite set of origins and permits arbitrary steps.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Origins

open Polynomial Finset

variable {m n h : ℕ} {H U T P Q : ℂ[X]} {γ δ : ℂ}

/-- Once the beta slots vanish, every remaining nontrivial adjusted
kernel class must have nonzero constant eta moment. -/
theorem eta_ne (hH : H.Monic) (h₀ : H.coeff 0 ≠ 0)
    (hz : Required H U T γ (m+1) n 0 h)
    (ho : ∀ i : Fin (m+1), Required H U T γ (m+1) n (4*i.val+1) h)
    (hp : Tests H U T δ (m+1) n h P Q)
    (hne : ¬ (circle ℂ (m+1) ∣ P ∧ H ∣ Q))
    (hβ : ∀ k ≤ m, moment 2 0 k (-1) P = 0) :
    moment 2 1 0 (-1) P ≠ 0 := by
  intro he
  have htest : Tests H U T 0 (m+1) n h P Q := by
    intro j
    simpa only [he, mul_zero] using hp j
  have hη := odd_moments hH h₀ ho htest (hβ 0 (Nat.zero_le _))
  have hd : circle ℂ (m+1) ∣ P := by
    apply (moments_zero_iff (by decide : 0 < 2) (by norm_num : (-1 : ℂ) ≠ 0) _ _).mp
    intro t ht j hj
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · exact hβ _ (by omega)
    · exact hη _ (by omega)
  apply hne
  refine ⟨hd, hz.1 Q ?_⟩
  intro j
  have hr : residualLinear (circle ℂ (m+1)) (j.val*h) (U*P) = 0 :=
    residual_zero (circle_monic _) (dvd_mul_of_dvd_right hd U) _
  rw [Nat.zero_add]
  change residualLinear H (j.val*h) (T*Q) = 0
  simpa only [hr, zero_mul, add_zero, zero_add] using htest j

/-- A combination of the two signs cancels the correction and doubles
the product of the two constant eta moments. -/
theorem cancel {P' Q' : ℂ[X]}
    (hp : Tests H U T γ (m+1) n h P Q)
    (hq : Tests H U T (-γ) (m+1) n h P' Q') :
    Tests H U T 0 (m+1) n h
      (moment 2 1 0 (-1) P' • P + moment 2 1 0 (-1) P • P')
      (moment 2 1 0 (-1) P' • Q + moment 2 1 0 (-1) P • Q') := by
  intro j
  simp only [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul, zero_mul, add_zero]
  calc
    _ = moment 2 1 0 (-1) P' * (residualLinear (circle ℂ (m+1)) (j.val*h) (U*P) +
        γ * moment 2 1 0 (-1) P + residualLinear H (j.val*h) (T*Q)) +
        moment 2 1 0 (-1) P * (residualLinear (circle ℂ (m+1)) (j.val*h) (U*P') +
        -γ * moment 2 1 0 (-1) P' + residualLinear H (j.val*h) (T*Q')) := by ring
    _ = 0 := by rw [hp j, hq j, mul_zero, mul_zero, add_zero]

/-- At a width strictly below the full dimension, three residue
classes of origins cannot all satisfy the required tests. -/
theorem incompatible (hH : H.Monic) (h₀ : H.coeff 0 ≠ 0)
    (hn : n < 2*(m+1) + H.natDegree)
    (he : ∀ i : Fin (m+1), Required H U T γ (m+1) n (4*i.val+0) h)
    (ho : ∀ i : Fin (m+1), Required H U T γ (m+1) n (4*i.val+1) h)
    (hf : ∀ i : Fin (m+1), Required H U T γ (m+1) n (4*i.val+2) h) : False := by
  obtain ⟨P,Q,hne,hp⟩ := defect hH hn U T γ h
  obtain ⟨P',Q',hne',hq⟩ := defect hH hn U T (-γ) h
  have hβ := even_moments hH h₀ 0 (Or.inl rfl) he (P := P) (Q := Q) hp
  have hβ' := even_moments hH h₀ 2 (Or.inr rfl) hf (P := P') (Q := Q') hq
  have hη := eta_ne hH h₀ (he 0) ho hp hne hβ
  have hη' := eta_ne hH h₀ (he 0) ho hq hne' hβ'
  have hηsum := odd_moments hH h₀ ho (cancel hp hq)
    (by rw [map_add, map_smul, map_smul, hβ 0 (Nat.zero_le _), hβ' 0 (Nat.zero_le _),
      smul_zero, smul_zero, add_zero]) 0 (Nat.zero_le _)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
    ← two_mul] at hηsum
  exact mul_ne_zero (by norm_num) (mul_ne_zero hη hη') hηsum


end OddZeta.V3.Quotient.Window.Origins

#lint+ docBlameThm
