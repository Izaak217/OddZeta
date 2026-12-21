module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveFailure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two-sign determinant in a nontrivial rotation frequency · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {I : Type} [Fintype I] {Q e M : ℕ} [NeZero Q] [NeZero e]
  {q : Nat.Primes} {J : Finset Index} {x : I → Index} {c : I → ℂ}

/-- Transport of coefficients at opposite phases of an even order. The
equality of orders prevents introducing a different conductor. -/
theorem opposite (i : Index) (z : ℂ) (hm : Even (orderOf z))
    (he : orderOf (-z) = orderOf z) : packet i (-z) = -packet i z := by
  by_cases h : orderOf z = i.f
  · exact packet_opposite i (h ▸ hm) z (by rw [← h, pow_orderOf_eq_one])
  · rw [packet_support i _ (fun h' => h (he.symm.trans h')), packet_support _ _ h, neg_zero]

/-- Phases at which the same two unknowns occur up to a common sign. -/
def Related (z z' : ℂ) : Prop :=
  orderOf z' = orderOf z ∧ (z' = z ∨ (Even (orderOf z) ∧ z' = -z))

/-- One shifted character block. -/
def coordinate (x : I → Index) (c : I → ℂ) (s : ℕ) (z : ℂ) : ℂ :=
  ∑ i, if (x i).h = s then c i * packet (x i) z else 0

/-- Opposite phases negate the whole block when they have the same even order. -/
theorem coordinate_opposite (x : I → Index) (c : I → ℂ) (s : ℕ)
    (z : ℂ) (hm : Even (orderOf z)) (he : orderOf (-z) = orderOf z) :
    coordinate x c s (-z) = -coordinate x c s z := by
  rw [coordinate, coordinate, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [opposite _ _ hm he]
  split <;> simp

namespace Band

variable (B : Band J q e M Q x c)

include B in
/-- Exactly two shifts can occur in this frequency. -/
theorem shifts : ∃ s : ℕ, ∀ i, (x i).h = s ∨ (x i).h = s + e := by
  have hN : 2 * e = 2 * e := rfl
  obtain ⟨s, hs, hs', hu⟩ := Ordinary.representative hN (x B.u).h_pos
    ((x B.u).h_le.trans_eq (B.level _))
  refine ⟨s, fun i => Ordinary.pair_cases hN hs hs' (x i).h_pos
    ((x i).h_le.trans_eq (B.level i)) ?_⟩
  rw [hu, ← Ordinary.frequency_eq _ (B.level B.u), ← Ordinary.frequency_eq _ (B.level i),
    B.frequency i]

/-- Clear the two lift factors. Only the label and its square remain. -/
theorem evaluate (s : ℕ) (hs : ∀ i, (x i).h = s ∨ (x i).h = s + e)
    (b : ZMod Q) : stdAddChar b ^ (s + e) * B.w b =
      label e b * coordinate x c s (label (2 * e) b) +
        coordinate x c (s + e) (label (2 * e) b) := by
  have he := NeZero.pos e
  rw [w, total, mul_sum, coordinate, coordinate, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Primitive.weight, show label e b = stdAddChar b ^ e from rfl, pow_add]
  rcases hs i with h | h
  · rw [h, ite_eq_left rfl, ite_eq_right (by omega : s ≠ s + e), add_zero]
    have hn := phase_nonzero b
    field_simp
  · rw [h, ite_eq_left rfl, ite_eq_right (by omega : s + e ≠ s), mul_zero, zero_add,
      pow_add]
    have hn := phase_nonzero b
    field_simp

/-- At any related zero the cleared equation can be read back at the
initial phase. -/
theorem cleared (s : ℕ) (hs : ∀ i, (x i).h = s ∨ (x i).h = s + e)
    (b a : ZMod Q) (ha : Related (label (2 * e) b) (label (2 * e) a)) (hw : B.w a = 0) :
    label e a * coordinate x c s (label (2 * e) b) +
      coordinate x c (s + e) (label (2 * e) b) = 0 := by
  have ht := B.evaluate s hs a
  rw [hw, mul_zero] at ht
  obtain ⟨ho, hr | ⟨hm, hr⟩⟩ := ha
  · rw [hr] at ht
    exact ht.symm
  · rw [hr] at ho ht
    rw [coordinate_opposite _ _ _ _ hm ho, coordinate_opposite _ _ _ _ hm ho, mul_neg,
      ← neg_add] at ht
    exact neg_eq_zero.mp ht.symm

/-- Of any two distinct signs, including signs over a pair of opposite
even phases, at least one survives whenever the initial coefficient does. -/
theorem surviving (b a d : ZMod Q) (hb : B.w b ≠ 0)
    (ha : Related (label (2 * e) b) (label (2 * e) a))
    (hd : Related (label (2 * e) b) (label (2 * e) d)) (hne : label e a ≠ label e d) :
    B.w a ≠ 0 ∨ B.w d ≠ 0 := by
  by_contra! hz
  obtain ⟨s, hs⟩ := B.shifts
  obtain ⟨hu, hv⟩ := Boundary.separate hne
    (B.cleared s hs b a ha hz.1) (B.cleared s hs b d hd hz.2)
  have ht := B.evaluate s hs b
  rw [hu, hv, mul_zero, add_zero] at ht
  exact mul_ne_zero (pow_ne_zero _ (phase_nonzero b)) hb ht

end Band


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
