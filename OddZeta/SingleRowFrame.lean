module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowBinomial

/-! # OddZeta.SingleRowFrame · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- Add the left endpoint to the triangular clearing factor. -/
def closed (a M : ℕ) : ℕ := a * binCover a M

/-- Positivity of the endpoint-inclusive clearing. -/
theorem closed_pos {a : ℕ} (ha : 0 < a) (M : ℕ) : 0 < closed a M :=
  mul_pos ha (binCover_pos _ _)

/-- Every possible crossing prime in the closed interval is covered. -/
theorem closed_dvd {a M j : ℕ} (hl : a ≤ j) (hu : j ≤ a+M) : j ∣ closed a M := by
  rcases hl.eq_or_lt with rfl | h
  · exact dvd_mul_right _ _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (interval_dvd h hu) _) _

/-- One common factor for the four closed intervals, each extended to the
same length M. At n the parameter A denotes B-1. -/
def frame (A n M : ℕ) : ℕ :=
  (closed n M * closed (2*n) M) * (closed (A*n) M * closed (n+A*n) M)

/-- Positivity of the four-interval clearing. -/
theorem frame_pos {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (M : ℕ) : 0 < frame A n M :=
  mul_pos (mul_pos (closed_pos hn M) (closed_pos (by positivity) M))
    (mul_pos (closed_pos (by positivity) M) (closed_pos (by positivity) M))

/-- Membership of one of the four initial endpoints. -/
def Endpoint (A n x : ℕ) : Prop := x = n ∨ x = 2*n ∨ x = A*n ∨ x = n+A*n

/-- All four factors divide the common frame. -/
theorem closed_frame {A n x : ℕ} (h : Endpoint A n x) (M : ℕ) : closed x M ∣ frame A n M := by
  rcases h with rfl | rfl | rfl | rfl
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

/-- A prime crossing any of the four ranges divides the frame. -/
theorem crossing_dvd {A n x M p j : ℕ} (h : Endpoint A n x)
    (hl : x ≤ j) (hu : j ≤ x+M) (hp : p ∣ j) : p ∣ frame A n M :=
  hp.trans ((closed_dvd hl hu).trans (closed_frame h M))

/-- The binomial increment with any of the four initial endpoints. -/
theorem frame_choose {A n x y a b M : ℕ} (he : Endpoint A n (x+y)) (hm : a+b ≤ M) :
    (x+y+(a+b)).choose (x+a) ∣ frame A n M * (x+y).choose x := by
  have hd : binCover (x+y) M ∣ frame A n M := (dvd_mul_left _ _).trans (closed_frame he M)
  exact (bin_increment x y a b M hm).trans (Nat.mul_dvd_mul hd dvd_rfl)

/-- Twice the grid denominator for the initial row, also defined for later
starts. The shifted arguments use the same unnormalized central binomial. -/
def base (j y : ℕ) : ℕ := (j+j).choose j * (y * (j+y).choose j)^4

/-- Positive when the start is positive. -/
theorem base_pos (j : ℕ) {y : ℕ} (hy : 0 < y) : 0 < base j y :=
  mul_pos (Nat.choose_pos (by omega)) (pow_pos (mul_pos hy (Nat.choose_pos (by omega))) _)

/-- A single divisibility covers both the start and order contributions,
including the factor 4j+2 in the order contribution. -/
theorem base_dvd {A n M i v : ℕ} (h1 : 2*i+1 ≤ M) (h2 : i+v ≤ M) :
    base (n+i) (A*n+v) * (4*(n+i)+2) ∣ 2 * frame A n M^10 * base n (A*n) := by
  let L := frame A n M
  have hc : (n+i+(n+i)).choose (n+i) ∣ L * (n+n).choose n := by
    rw [show n+i+(n+i) = n+n+(i+i) by omega]
    exact frame_choose (Or.inr (Or.inl (by omega))) (by omega)
  have hb : (n+i+(A*n+v)).choose (n+i) ∣ L * (n+A*n).choose n := by
    rw [show n+i+(A*n+v) = n+A*n+(i+v) by omega]
    exact frame_choose (Or.inr (Or.inr (Or.inr rfl))) h2
  have hy : A*n+v ∣ L :=
    crossing_dvd (x := A*n) (Or.inr (Or.inr (Or.inl rfl))) (by omega) (by omega) dvd_rfl
  have hj : 2*(n+i)+1 ∣ L :=
    crossing_dvd (x := 2*n) (Or.inr (Or.inl rfl)) (by omega) (by omega) dvd_rfl
  have he : 4*(n+i)+2 ∣ 2*L := by
    rw [show 4*(n+i)+2 = 2*(2*(n+i)+1) by omega]
    exact Nat.mul_dvd_mul dvd_rfl hj
  have hd := Nat.mul_dvd_mul (Nat.mul_dvd_mul hc (pow_dvd_pow_of_dvd (Nat.mul_dvd_mul (dvd_mul_of_dvd_left hy (A*n)) hb) 4)) he
  exact hd.trans (dvd_of_eq (by unfold base L; ring))

/-- The length used for a difference across h orders with fixed delay e. -/
def span (A h e : ℕ) : ℕ := (A+1)*h + e

/-- The common integer multiplier before the short sum is reduced. -/
def clearing (A n h e : ℕ) : ℕ := 2 * frame A n (span A h e)^10

/-- The clearing multiplier never vanishes for the intended orders. -/
theorem clearing_pos {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (h e : ℕ) :
    0 < clearing A n h e := mul_pos (by decide) (pow_pos (frame_pos hA hn _) _)

/-- The actual shifted abscissas fit in the two increment triangles. -/
theorem shifted_dvd {A n h i t : ℕ} (hA : 0 < A) (hi : i < h) (ht : t ≤ A) (e : ℕ) :
    base (n+i) (A*(n+i)+e+t) * (4*(n+i)+2) ∣ clearing A n h e * base n (A*n) := by
  have h1 : h ≤ A*h := Nat.le_mul_of_pos_left _ hA
  have h2 := Nat.mul_le_mul_left A hi
  rw [Nat.mul_add A n i, add_assoc (A*n), add_assoc (A*n)]
  apply base_dvd
  · rw [span, Nat.add_mul, one_mul]
    omega
  · rw [span, Nat.add_mul, one_mul]
    rw [Nat.mul_succ] at h2
    omega

end OddZeta.SingleRow

#lint+ docBlameThm

