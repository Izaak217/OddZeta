module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowVanish
public import OddZeta.SingleRowMissing
import Mathlib.Tactic.IntervalCases
/-! # OddZeta.SingleRowDiagScale · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den PowerSeries

/-- Diagonal denominator after clearing both native steps. -/
def diagDen (j : ℕ) : ℕ := 32*(2*j+1)^5

/-- Diagonal numerator of the grid ratio, before the alternating sign. -/
def diagNum (j : ℕ) : ℕ := j^4*(j+1)

/-- Multipliers for the three possible pole offsets 0, 1, 2. -/
def diagWeight (j t : ℕ) : ℕ := if t=0 then 16*(2*j+1)^4
  else if t=1 then 16*j^4 else j^4

/-- The exact binomial grid ratio Q_j / Q_{j+1}. -/
theorem grid_ratio (j : ℕ) :
    diagNum j * base (j+1) (j+1) = diagDen j * base j j := by
  rw [diagNum,diagDen,base,base,← two_mul,← two_mul j,
    ← Nat.centralBinom_eq_two_mul_choose,← Nat.centralBinom_eq_two_mul_choose]
  calc
    _ = j^4*((j+1)*(j+1).centralBinom)^5 := by ring
    _ = _ := by rw [Nat.succ_mul_centralBinom_succ]; ring

/-- Moving the start by two exposes a factor 16, since
2j+2 is twice j+1. -/
theorem twice_shift (j : ℕ) : base j (j+2) = 16*base j (j+1) := by
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<(j+1)^4)
  rw [show j+2=j+1+1 by omega,base_shift]
  ring

/-- All three pole offsets have the same integral clearing. -/
theorem diagonal_weight (j : ℕ) {t : ℕ} (ht : t ≤ 2) :
    diagWeight j t * base j (j+t) * (4*j+2) = diagDen j * base j j := by
  have h := base_shift j j
  interval_cases t
  · simp [diagWeight,diagDen]
    ring
  · simp only [diagWeight,one_ne_zero,↓reduceIte,diagDen]
    rw [mul_assoc 16,mul_comm (j^4),h]
    ring
  · norm_num [diagWeight,diagDen,twice_shift]
    rw [mul_left_comm,mul_comm (j^4),h]
    ring

/-- Signed version of the ratio on the genuine native reading scale. -/
theorem read_ratio (p k j : ℕ) :
    -(diagNum j:ℚ)*readScale p k (j+1) (j+1) = diagDen j * readScale p k j j := by
  have h := congrArg (Nat.cast (R:=ℚ)) (grid_ratio j)
  rw [Nat.cast_mul,Nat.cast_mul] at h
  unfold readScale signedBase
  rw [pow_succ]
  calc
    _ = ((diagNum j:ℚ)*base (j+1) (j+1))*((-1)^j/2*p^k*scale k) := by ring
    _ = _ := by rw [h]; ring

/-- Clear a native scale at any of the three offsets. -/
theorem read_weight (p k j : ℕ) {t : ℕ} (ht : t ≤ 2) :
    (diagWeight j t:ℚ)*readScale p k j (j+t)*((4*j+2:ℕ):ℚ) =
      diagDen j*readScale p k j j := by
  have h := congrArg (Nat.cast (R:=ℚ)) (diagonal_weight j ht)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h
  unfold readScale signedBase
  push_cast
  calc
    _ = ((diagWeight j t:ℚ)*base j (j+t)*(4*j+2))*((-1)^j/2*p^k*scale k) := by ring
    _ = _ := by rw [h]; ring

/-- At the one-pole cut and order s = 4 the shorter coefficient is four. -/
theorem seed_four : seed 1 0 1 = 4 := by
  norm_num [seed,band,coeff_one_pow,geom,coeff_mk,constantCoeff_mk]

end OddZeta.SingleRow

#lint+ docBlameThm

