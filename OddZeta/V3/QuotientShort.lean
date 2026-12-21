module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientChannels
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientShort · v3.0.0

Shift windows §§4.1–4.3. In the truncated circle ring, the degree-s
subspace may be enlarged by a single prescribed vector V. All the
needed monomial membership conditions extend to polynomials, with
explicit exponents. The odd-orbit obstruction uses cyclicity.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

variable {s r m : ℕ} {J U V : F[X]}

/-- Inverse image of V_s + span(V) in the ring modulo J. -/
def short (s : ℕ) (J V : F[X]) : Submodule F F[X] where
  carrier := {P | ∃ A : F[X], ∃ c : F, A.natDegree ≤ s ∧ J ∣ P - (A + C c * V)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro P Q ⟨A, c, ha, hp⟩ ⟨B, d, hb, hq⟩
    refine ⟨A+B, c+d, natDegree_add_le _ _ |>.trans (max_le ha hb), ?_⟩
    rw [map_add, show P + Q - (A + B + (C c + C d) * V) =
      (P - (A + C c * V)) + (Q - (B + C d * V)) by ring]
    exact dvd_add hp hq
  smul_mem' := by
    rintro a P ⟨A, c, ha, hp⟩
    refine ⟨a • A, a * c, (natDegree_smul_le _ _).trans ha, ?_⟩
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, mul_assoc (C a) (C c), ← mul_add, ← mul_sub]
    exact dvd_mul_of_dvd_right hp _

/-- Membership is invariant under a change of representative. -/
theorem short_congr {P Q : F[X]} (he : J ∣ P - Q) (hp : P ∈ short s J V) :
    Q ∈ short s J V := by
  obtain ⟨A, c, ha, hdiv⟩ := hp
  refine ⟨A, c, ha, ?_⟩
  have h := dvd_sub hdiv he
  rwa [sub_sub_sub_cancel_left] at h

/-- The first m powers suffice to test arbitrary polynomial combinations of degree below m. -/
theorem short_comp (h : ∀ j < m, X ^ (r * j) * U ∈ short s J V)
    {P : F[X]} (hp : P.natDegree < m) : P.comp (X ^ r) * U ∈ short s J V := by
  rw [comp, eval₂_eq_sum_range, sum_mul]
  apply Submodule.sum_mem
  intro j hj
  rw [mul_assoc, C_mul', ← pow_mul]
  exact (short s J V).smul_mem _ (h j (by have := mem_range.mp hj; omega))

/-- Degree of the full circle quotient. -/
theorem circle_degree (m : ℕ) : (circle F m).natDegree = 2 * m := by
  rw [circle, natDegree_pow, natDegree_X_pow_sub_C, Nat.mul_comm]

/-- If a low-degree polynomial belongs to a strictly higher-degree principal ideal,
it vanishes. -/
theorem zero_of_small {P : F[X]} (hp : J ∣ P) (hlt : P.natDegree < J.natDegree) :
    P = 0 := by
  by_contra hne
  exact hlt.not_ge (natDegree_le_of_dvd hp hne)

/-- Multiplying the full odd orbit by a unit still spans every class. -/
theorem odd_span [CharZero F] (hr : Odd r) (hm : 0 < m)
    {L : F[X]} (hu : circle F m ∣ L * U - 1)
    (h : ∀ j < 2 * m, X ^ (r * j) * U ∈ short s (circle F m) V) (A : F[X]) :
    A ∈ short s (circle F m) V := by
  have hr' : 0 < r := by obtain ⟨k, hk⟩ := hr; omega
  have hfree : ∀ W : F[X], W ≠ 0 → circle F m ∣ W.comp (X ^ r) →
      (circle F m).natDegree ≤ W.natDegree := by
    intro W hw hd
    have he := (orbit_iff (neg_ne_zero.mpr (one_ne_zero (α := F))) hr'
      (by decide : 0 < 2) (Nat.coprime_two_right.mpr hr) m W).mp hd
    rw [hr.neg_one_pow] at he
    exact natDegree_le_of_dvd he hw
  obtain ⟨W, hw, hd⟩ := power_basis (circle_monic m) (by rw [circle_degree]; omega)
    hfree (L * A)
  rw [circle_degree] at hw
  apply short_congr _ (short_comp h hw)
  rw [show W.comp (X ^ r) * U - A = (W.comp (X ^ r) - L * A) * U + (L * U - 1) * A by ring]
  exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hu _)

/-- The odd-length contradiction from finitely many separated coefficients.
The explicit missing class is X^(s+1). -/
theorem odd_impossible [CharZero F] (hr : Odd r) (hs : 4 ≤ s)
    {L : F[X]} (hu : circle F (s - 1) ∣ L * U - 1) :
    ¬∀ j < 2 * (s - 1), X ^ (r * j) * U ∈ short s (circle F (s - 1)) 0 := by
  intro h
  obtain ⟨A, c, ha, hd⟩ := odd_span hr (by omega) hu h (X ^ (s + 1))
  rw [mul_zero, add_zero] at hd
  have hz : (X : F[X]) ^ (s + 1) - A = 0 := by
    apply zero_of_small hd
    apply natDegree_sub_le _ _ |>.trans_lt
    rw [natDegree_X_pow, circle_degree]
    omega
  rw [← sub_eq_zero.mp hz, natDegree_X_pow] at ha
  omega

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
