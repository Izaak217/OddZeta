module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientPaired
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientRoots · v3.0.0

Both boundary regimes of the normalized sampling problem. At zero spacing
all nodes coalesce at one. At maximum spacing the first node may be zero.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset

variable {P : ℝ[X]} {m ε e : ℕ} {u : ℝ}

/-- Normalized position in the progression, based at one. -/
def pos (u : ℝ) (j : ℕ) : ℝ := 1 + u * (j - 1 : ℝ)

/-- Row constraints on a parity block, including the limit at zero spacing. -/
def Hits (P : ℝ[X]) (m ε : ℕ) (u : ℝ) : Prop :=
  (u = 0 → ∀ k < m, (taylor 1 P).coeff k = 0) ∧
  (0 < u → ∀ k < m, P.eval (pos u (2*k + ε)) = 0)

/-- A repeated node at one counts with its entire multiplicity. -/
theorem confluent (hp : P ≠ 0) (h : ∀ k < m, (taylor 1 P).coeff k = 0) :
    m ≤ P.signVariations := by
  obtain ⟨T, hT⟩ := X_pow_dvd_iff.mpr h
  have hd : (X - C (1 : ℝ)) ^ m ∣ P := by
    refine ⟨taylor (-1) T, ?_⟩
    apply taylor_injective (1 : ℝ)
    rw [hT, taylor_mul, taylor_pow, taylor_X_sub_C, taylor_taylor,
      add_neg_cancel, taylor_zero]
  have hr := roots.le_of_dvd hp hd
  rw [roots_pow, roots_X_sub_C] at hr
  have hc := Multiset.countP_le_of_le (0 < ·) hr
  have hh : ∀ y ∈ m • ({1} : Multiset ℝ), 0 < y := by
    intro y hy
    have he : y = 1 := by
      rcases m with _|m
      · simp at hy
      simpa using hy
    exact he.symm ▸ one_pos
  rw [Multiset.countP_eq_card.mpr hh, Multiset.card_nsmul,
    Multiset.card_singleton, mul_one] at hc
  exact hc.trans P.roots_countP_pos_le_signVariations

/-- Distinct positive nodes also give a lower bound for the variation. -/
theorem distinct (hp : P ≠ 0) {f : ℕ → ℝ} (hf : Function.Injective f)
    (hpos : ∀ i < m, 0 < f i) (hroot : ∀ i < m, P.eval (f i) = 0) :
    m ≤ P.signVariations := by
  let T := (range m).image f
  have hT : T.val ≤ P.roots := by
    apply (Multiset.le_iff_subset T.nodup).mpr
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (show y ∈ T from hy)
    exact (mem_roots hp).mpr (hroot i (mem_range.mp hi))
  have hpos' : ∀ y ∈ T.val, 0 < y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (show y ∈ T from hy)
    exact hpos i (mem_range.mp hi)
  have hc := Multiset.countP_le_of_le (0 < ·) hT
  rw [Multiset.countP_eq_card.mpr hpos'] at hc
  have hcard : T.val.card = m := by
    change ((range m).image f).card = m
    rw [card_image_of_injective _ hf, card_range]
  rw [hcard] at hc
  exact hc.trans P.roots_countP_pos_le_signVariations

/-- Only the first row with zero parity can fail strict positivity. -/
theorem Hits.count (hh : Hits P m ε u) (hp : P ≠ 0) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (he : u = 1 → ε = 0 → 0 < e) : m ≤ P.signVariations + e := by
  rcases hu.eq_or_lt with h|h
  · exact (confluent hp (hh.1 h.symm)).trans (Nat.le_add_right _ _)
  apply Nat.sub_le_iff_le_add.mp
  apply distinct hp (f := fun i => pos u (2*(i+e) + ε))
  · intro i j heq
    simp only [pos, add_right_inj, mul_right_inj' h.ne', sub_left_inj,
      Nat.cast_inj] at heq
    omega
  · intro i hi
    let n := 2*(i+e)+ε
    change 0 < pos u n
    unfold pos
    by_cases hn : n = 0
    · have hlt : u < 1 := lt_of_le_of_ne hu' (by
        intro hz
        have := he hz (by unfold n at hn; omega)
        unfold n at hn
        omega)
      rw [hn, Nat.cast_zero]
      linarith
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu (sub_nonneg.mpr hn'))
  exact fun i hi => hh.2 h (i+e) (by omega)

/-- The missing positive node at maximum spacing really is a zero at the origin. -/
theorem Hits.zero (hh : Hits P m 0 1) (hm : 0 < m) : P.coeff 0 = 0 := by
  simpa [pos, coeff_zero_eq_eval_zero] using hh.2 one_pos 0 hm


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
