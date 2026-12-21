module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The faithful Fourier test at one unramified prime · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical


variable {e c a : ℕ} [NeZero e]

/-- The values at the e lifts of one phase and at the corresponding differences
of roots of unity. The two totals are the valuation of the original factor and
the valuation of the derivative of Xᵉ - 1 at one. -/
structure LocalValues (e c a : ℕ) [NeZero e] where
  /-- Values of 1 - xω. -/
  f : ZMod e → ℝ
  /-- Values of 1 - ω away from the identity. -/
  u : ZMod e → ℝ
  /-- Factorization of the whole phase. -/
  total : ∑ j, f j = c
  /-- Derivative identity. -/
  derivative : ∑ j ∈ univ.erase 0, u j = a
  /-- The local bound at unramified odd residue characteristic. -/
  small : ∀ j, j ≠ 0 → u j < 1
  /-- First side of the ultrametric inequality. -/
  distance : ∀ i j, j ≠ 0 → min (f i) (f (i + j)) ≤ u j
  /-- The other two sides of the same triangle. -/
  triangle : ∀ i j, j ≠ 0 →
    min (f i) (u j) ≤ f (i + j) ∧ min (f (i + j)) (u j) ≤ f i

namespace LocalValues

variable (D : LocalValues e c a)

/-- Away from a largest valuation, every other valuation is bounded by the
difference of the corresponding roots. -/
theorem off_peak {b : ZMod e} (hb : ∀ j, D.f j ≤ D.f b) {j : ZMod e} (hj : j ≠ 0) :
    D.f (b + j) ≤ D.u j := by
  simpa only [min_eq_right (hb _)] using D.distance b j hj

/-- If c is larger than a, the maximal valuation is at least one, using the
integrality of the difference of the two totals. -/
theorem peak {b : ZMod e} (hb : ∀ j, D.f j ≤ D.f b) (ha : a < c) : 1 ≤ D.f b := by
  have hs : (∑ j ∈ univ.erase 0, D.f (b + j)) ≤ (a : ℝ) := by
    rw [← D.derivative]
    exact sum_le_sum fun j hj => D.off_peak hb (mem_erase.mp hj).1
  have ht : (∑ j, D.f (b + j)) = c := (Equiv.sum_comp (Equiv.addLeft b) D.f).trans D.total
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod e)), add_zero] at ht
  have h1 : (a : ℝ) + 1 ≤ c := by exact_mod_cast ha
  linarith

/-- Every nonidentity translate of the maximum has the exact difference value.
The equality case of the ultrametric inequality causes no ambiguity. -/
theorem exact_off_peak {b : ZMod e} (hb : ∀ j, D.f j ≤ D.f b) (ha : a < c)
    {j : ZMod e} (hj : j ≠ 0) : D.f (b + j) = D.u j := by
  refine le_antisymm (D.off_peak hb hj) ?_
  have hle : D.u j ≤ D.f b := (D.small j hj).le.trans (D.peak hb ha)
  simpa only [min_eq_right hle] using (D.triangle b j hj).1

/-- Subtract the translate by a maximizer among the nonidentity root differences.
All entries except two cancel. -/
theorem translate_eq {b τ : ZMod e} (hb : ∀ j, D.f j ≤ D.f b)
    (hτ : τ ≠ 0) (hm : ∀ j, j ≠ 0 → D.u j ≤ D.u τ)
    {i : ZMod e} (hi : i ≠ b) (hi' : i ≠ b - τ) : D.f i = D.f (i + τ) := by
  have h (j : ZMod e) (hj : j ≠ b) : D.f j ≤ D.u τ := by
    have hn := sub_ne_zero.mpr hj
    have ht := (D.off_peak hb hn).trans (hm _ hn)
    rwa [add_sub_cancel] at ht
  have he : i + τ ≠ b := fun he => hi' (eq_sub_of_add_eq he)
  exact le_antisymm
    (by simpa only [min_eq_left (h i hi)] using (D.triangle i τ hτ).1)
    (by simpa only [min_eq_left (h _ he)] using (D.triangle i τ hτ).2)

/-- Vanishing of the valuation pairing implies vanishing after any cyclic shift. -/
theorem shifted (χ : AddChar (ZMod e) ℂ)
    (h : (∑ j, χ j * (D.f j : ℂ)) = 0) (τ : ZMod e) :
    (∑ j, χ j * (D.f (j + τ) : ℂ)) = 0 := by
  have ht : (∑ j, χ (j + τ) * (D.f (j + τ) : ℂ)) = 0 :=
    (Equiv.sum_comp (Equiv.addRight τ) (fun j => χ j * (D.f j : ℂ))).trans h
  calc
    _ = χ (-τ) * ∑ j, χ (j + τ) * (D.f (j + τ) : ℂ) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_comm j τ, neg_add_cancel_left]
    _ = _ := by rw [ht, mul_zero]

/-- A faithful character detects the excess c - a at an unramified odd prime.
The order-one case is included and needs no choice of a nonidentity rotation. -/
theorem bound (χ : AddChar (ZMod e) ℂ) (hi : Function.Injective χ)
    (h : (∑ j, χ j * (D.f j : ℂ)) = 0) : c ≤ a := by
  by_contra! ha
  obtain ⟨b, _, hb⟩ := exists_max_image univ D.f univ_nonempty
  have hb' (j) := hb j (mem_univ _)
  have hpeak := D.peak hb' ha
  by_cases ht : (univ.erase (0 : ZMod e)).Nonempty
  · obtain ⟨τ, hτ, hm⟩ := exists_max_image _ D.u ht
    have hn := (mem_erase.mp hτ).1
    have hm' (j) (hj : j ≠ 0) := hm j (mem_erase.mpr ⟨hj, mem_univ _⟩)
    have he : b ≠ b - τ := fun he => hn (by
      apply add_left_cancel (a := b)
      rw [add_zero]
      exact (eq_sub_iff_add_eq.mp he))
    have h1 := D.exact_off_peak hb' ha hn
    have h2 : D.f (b - τ) = D.u τ := by
      have hs := (D.off_peak hb' (neg_ne_zero.mpr hn)).trans
        (hm' _ (neg_ne_zero.mpr hn))
      rw [← sub_eq_add_neg] at hs
      have hu := (D.triangle (b - τ) τ hn).2
      rw [sub_add_cancel, min_eq_right ((D.small τ hn).le.trans hpeak)] at hu
      exact le_antisymm hs hu
    have hz := congrArg₂ (· - ·) h (D.shifted χ h τ)
    rw [← sum_sub_distrib, sub_zero] at hz
    have hout (i : ZMod e) (_ : i ∈ univ) (ho : i ∉ ({b, b - τ} : Finset _)) :
        χ i * (D.f i : ℂ) - χ i * (D.f (i + τ) : ℂ) = 0 := by
      simp only [mem_insert, mem_singleton, not_or] at ho
      rw [D.translate_eq hb' hn hm' ho.1 ho.2, sub_self]
    rw [← sum_subset (subset_univ _) hout, sum_pair he, sub_add_cancel, h1, h2] at hz
    have hne : (D.f b : ℂ) - D.u τ ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne ((D.small τ hn).trans_le hpeak).ne')
    exact mul_ne_zero (sub_ne_zero.mpr (hi.ne he)) hne (by
      rw [← hz]
      ring)
  · have hs (i : ZMod e) : i = 0 := by
      by_contra hi
      exact ht ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩⟩
    rw [sum_eq_single (0 : ZMod e)] at h
    · rw [AddChar.map_zero_eq_one, one_mul, Complex.ofReal_eq_zero] at h
      rw [hs b, h] at hpeak
      linarith
    · exact fun j _ hj => (hj (hs j)).elim
    · simp

end LocalValues

end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
