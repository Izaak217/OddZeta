module

import Batteries.Tactic.Lint
public import OddZeta.SearchEuclid
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchCandidates · v0.3.1

A computable two-element list from an anchored congruence.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- Return the anchor and, for an integral slope, the second candidate. -/
def candidates (L β m : ℤ) : Finset ℤ :=
  let w := euclid L 1 (-β-m)
  if 1 < L ∧ w.1 ≠ 0 ∧ w.1 ∣ w.2 then {m, m + w.2 / w.1} else {m}

/-- The anchor is always tested. -/
theorem anchor_mem (L β m : ℤ) : m ∈ candidates L β m := by
  simp only [candidates]
  split <;> simp

/-- No more than two corrections are returned. -/
theorem candidates_card (L β m : ℤ) : (candidates L β m).card ≤ 2 := by
  simp only [candidates]
  split
  · exact card_le_two
  · simp

/-- A short integral slope and a Euclidean vector are necessarily collinear. -/
theorem det_short {L r t z u v : ℤ} (hL : 0 < L)
    (hd : L ∣ t*r-z) (hu : L ∣ u*r-v) (ht : 4*t^2 < L) (hz : 4*z^2 < L)
    (hu' : u^2 ≤ L) (hv' : v^2 ≤ L) : u*z-v*t = 0 := by
  have hdiv : L ∣ u*z-v*t := by
    convert dvd_sub (dvd_mul_of_dvd_left hu t) (dvd_mul_of_dvd_left hd u) using 1
    ring
  have h₁ : 4 * (u*z)^2 < L^2 := by
    calc
      _ = u^2 * (4*z^2) := by ring
      _ ≤ L * (4*z^2) := mul_le_mul_of_nonneg_right hu' (by positivity)
      _ < L^2 := by rw [sq L]; exact mul_lt_mul_of_pos_left hz hL
  have h₂ : 4 * (v*t)^2 < L^2 := by
    calc
      _ = v^2 * (4*t^2) := by ring
      _ ≤ L * (4*t^2) := mul_le_mul_of_nonneg_right hv' (by positivity)
      _ < L^2 := by rw [sq L]; exact mul_lt_mul_of_pos_left ht hL
  have hs : (u*z-v*t)^2 < L^2 := by
    nlinarith only [sq_nonneg (u*z+v*t), h₁, h₂]
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
  exact sq_lt_sq.mp hs

/-- Every other correction with a short lattice vector is recovered by the
actual Euclidean procedure, including the test on divisibility. -/
theorem candidates_complete {L β m a t : ℤ} (ht : 0 < t)
    (hd : L ∣ t*(-β-m)-t*(a-m)) (hb : 4*t^2 < L) (hz : 4*(t*(a-m))^2 < L) :
    a ∈ candidates L β m := by
  have hL : 1 < L := by nlinarith
  let w := euclid L 1 (-β-m)
  have hw : w.1 ≠ 0 ∧ L ∣ w.1*(-β-m)-w.2 ∧ w.1^2 * 1 < L ∧ w.2^2 ≤ L*1 :=
    euclid_spec zero_lt_one hL _
  simp only [mul_one] at hw
  have he : w.2 = w.1 * (a-m) := by
    have h := det_short (zero_lt_one.trans hL) hd hw.2.1 hb hz hw.2.2.1.le hw.2.2.2
    apply mul_right_cancel₀ ht.ne'
    linear_combination -h
  have hh : 1 < L ∧ w.1 ≠ 0 ∧ w.1 ∣ w.2 := ⟨hL, hw.1, ⟨_, he⟩⟩
  change a ∈ (if 1 < L ∧ w.1 ≠ 0 ∧ w.1 ∣ w.2 then {m, m + w.2 / w.1} else {m} : Finset ℤ)
  rw [ite_eq_left hh, he, Int.mul_ediv_cancel_left _ hw.1]
  exact mem_insert.mpr (.inr (mem_singleton.mpr (by ring)))

end OddZeta.Search

#lint+ docBlameThm
