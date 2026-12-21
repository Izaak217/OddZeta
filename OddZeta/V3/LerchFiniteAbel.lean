module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingOrbit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite estimates uniform up to the unit circle · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Lerch.Damping


open Finset
open scoped Classical

variable {a : ℕ → ℂ} {B : ℝ} {y : ℕ → ℝ}

/-- Finite summation by parts with an explicit bound for every partial sum. -/
theorem abel_bound (ha : ∀ n, ‖∑ j ∈ range n, a j‖ ≤ B)
    (hy : Antitone y) (hp : ∀ j, 0 ≤ y j) (n : ℕ) :
    ‖∑ j ∈ range n, y j • a j‖ ≤ y 0 * B := by
  have hh (m : ℕ) : ‖(∑ j ∈ range m, y j • a j) - y m • (∑ j ∈ range m, a j)‖ ≤
      (y 0 - y m) * B := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hnn : 0 ≤ y m - y (m+1) := sub_nonneg.mpr (hy (Nat.le_succ _))
      rw [sum_range_succ, sum_range_succ]
      set A := ∑ j ∈ range m, y j • a j
      set P := ∑ j ∈ range m, a j
      rw [show A + y m • a m - y (m+1) • (P + a m) =
          (A - y m • P) + (y m - y (m+1)) • (P + a m) by
            rw [sub_smul, smul_add (y m)]
            abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hnn]
      have hi : ‖P + a m‖ ≤ B := by simpa only [sum_range_succ] using ha (m+1)
      exact (add_le_add ih (mul_le_mul_of_nonneg_left hi hnn)).trans (by linarith)
  refine (norm_le_norm_sub_add _ (y n • (∑ j ∈ range n, a j))).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (hp n)]
  exact (add_le_add (hh n) (mul_le_mul_of_nonneg_left (ha n) (hp n))).trans (by linarith)

/-- A shift by M multiplies every term by z. The first and last blocks bound
every partial sum, even when z has norm one. -/
theorem rotation_sum_bound {z : ℂ} {M L : ℕ} {A : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ A) (hs : ∀ n, a (n+M) = z * a n)
    (hL : (M : ℝ) ≤ ‖1-z‖ * (2:ℝ)^L) (hM : 0 < M) (n : ℕ) :
    ‖∑ j ∈ range n, a j‖ ≤ 2 * 2^L * A := by
  have hp : 0 < ‖1-z‖ := by
    by_contra! h
    have hz := mul_nonpos_of_nonpos_of_nonneg h (by positivity : 0 ≤ (2:ℝ)^L)
    have hM' : (0:ℝ) < M := by exact_mod_cast hM
    linarith
  have hm (k : ℕ) : ‖∑ j ∈ range M, a (k+j)‖ ≤ M * A :=
    (norm_sum_le _ _).trans ((sum_le_sum fun j _ => ha (k+j)).trans (by simp))
  have ht : (1-z) * (∑ j ∈ range n, a j) =
      (∑ j ∈ range M, a (0+j)) - (∑ j ∈ range M, a (n+j)) := by
    have H := sum_range_add a M n
    rw [Nat.add_comm M n, sum_range_add a n M] at H
    rw [sub_mul, one_mul, Finset.mul_sum]
    simp_rw [← hs, Nat.zero_add]
    simp_rw [Nat.add_comm M] at H
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm, add_left_comm, add_assoc] using H)
  apply le_of_mul_le_mul_left _ hp
  rw [← norm_mul, ht]
  have hA := (norm_nonneg _).trans (ha 0)
  refine (norm_sub_le _ _).trans ((add_le_add (hm 0) (hm n)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right hL hA]


/-- Bound the head by grouping dyadic intervals. -/
theorem dyadic_head (x : ℕ → ℂ) {C : ℝ}
    (hx : ∀ k, ‖x k‖ * (k+1:ℝ) ≤ C) (L : ℕ) :
    ∑ j ∈ range (2^L), ‖x j‖ ≤ (L+1:ℝ) * C := by
  induction L with
  | zero => simpa using hx 0
  | succ L ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add]
    have hm (j : ℕ) : ‖x (2^L+j)‖ ≤ C / 2^L := by
      apply (le_div_iff₀ (by positivity)).mpr
      refine le_trans ?_ (hx (2^L+j))
      gcongr
      push_cast
      linarith [(by positivity : (0:ℝ) ≤ j)]
    have hh : ∑ j ∈ range (2^L), ‖x (2^L+j)‖ ≤ C := by
      refine (sum_le_sum (fun j _ => hm j)).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      exact (mul_div_cancel₀ C (show (2:ℝ)^L ≠ 0 by positivity)).le
    push_cast
    linarith

/-- The bound is logarithmic in the reciprocal separation, not its reciprocal. -/
theorem uniform_sum {z : ℂ} {M L : ℕ} {A D : ℝ} (ha : ∀ n, ‖a n‖ ≤ A)
    (hs : ∀ n, a (n+M) = z * a n)
    (hL : (M : ℝ) ≤ ‖1-z‖ * (2:ℝ)^L) (hM : 0 < M)
    (hy : Antitone y) (hp : ∀ j, 0 ≤ y j) (hd : ∀ j, y j * (j+1:ℝ) ≤ D) (n : ℕ) :
    ‖∑ j ∈ range n, y j • a j‖ ≤ (L+3:ℝ) * D * A := by
  have hA := (norm_nonneg _).trans (ha 0)
  have hD : 0 ≤ D := le_trans (mul_nonneg (hp 0) (by positivity)) (hd 0)
  have hh (j : ℕ) : ‖y j • a j‖ * (j+1:ℝ) ≤ D*A := by
    rw [norm_smul, Real.norm_of_nonneg (hp j), mul_right_comm]
    exact mul_le_mul (hd j) (ha j) (norm_nonneg _) hD
  have hhead := dyadic_head _ hh L
  rcases le_total n (2^L) with hn|hn
  · refine (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg (range_mono hn)
      (fun _ _ _ => norm_nonneg _)).trans (hhead.trans ?_))
    rw [mul_assoc]
    gcongr
    linarith
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sum_range_add]
  refine (norm_add_le _ _).trans ?_
  have ht := abel_bound
    (rotation_sum_bound (a:=fun j => a (2^L+j)) (fun j => ha (2^L+j))
      (fun j => by simpa only [Nat.add_assoc] using hs (2^L+j)) hL hM)
    (y:=fun j => y (2^L+j)) (fun _ _ h => hy (Nat.add_le_add_left h _))
    (fun j => hp _) m
  simp only [Nat.add_zero] at ht
  have hh' : y (2^L) * 2^L ≤ D := by
    refine le_trans ?_ (hd (2^L))
    exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (hp _)
  refine (add_le_add ((norm_sum_le _ _).trans hhead) ht).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hh' hA]


end OddZeta.V3.Lerch.Damping

#lint+ docBlameThm
