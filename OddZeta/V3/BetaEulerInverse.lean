module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerFields
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerInverse · v3.0.0

Explicit left inverse of the finite Fourier matrix of the
reciprocity differences on all nonmiddle bilinear terms.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


open Finset

/-- A full Fourier row with the identity rotation deleted. -/
theorem root_sum (hq : 0 < q) (j : ℕ) :
    ∑ k : Slot q, root k ^ j = (if q ∣ j then (q:ℂ) else 0)-1 := by
  let ζ := Complex.exp (2*π*Complex.I/q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  have he : ∑ i ∈ range q, (ζ^j)^i = if q ∣ j then (q:ℂ) else 0 := by
    by_cases hd : q ∣ j
    · obtain ⟨m,hm⟩ := hd
      rw [ite_eq_left (show q ∣ j from ⟨m,hm⟩),hm,pow_mul,hζ.pow_eq_one,one_pow]
      simp
    rw [ite_eq_right hd]
    have hn : ζ^j ≠ 1 := fun h => hd (hζ.dvd_of_pow_eq_one j h)
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    rw [mul_geom_sum,← pow_mul,mul_comm j q,pow_mul,hζ.pow_eq_one,one_pow,sub_self,mul_zero]
  rw [← he,show (∑ i ∈ range q, (ζ^j)^i) =
      (∑ i ∈ range (q-1), (ζ^j)^(i+1))+1 from by
        simpa only [Nat.sub_add_cancel hq,pow_zero] using
          sum_range_succ' (fun i => (ζ^j)^i) (q-1),
    add_sub_cancel_right,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [root,← pow_mul,mul_comm (index k) j,pow_mul]
  rfl

/-- The zero-frequency column supplies the missing unit-rotation
observation in the inverse transform. -/
def inverseRow (a k : Slot q) : ℂ := root k ^ index (opposite a) - 1

/-- Orthogonality on precisely the observed list of rotations. -/
theorem inverse_row (a b : Slot q) :
    ∑ k : Slot q, inverseRow a k * root k ^ index b =
      if a = b then (q:ℂ) else 0 := by
  simp only [inverseRow,sub_mul,one_mul,← pow_add,sum_sub_distrib]
  have hq := level_pos b
  have hb := index_bounds b
  have hu := index_bounds (opposite a)
  have ha := index_opposite a
  rw [root_sum hq,root_sum hq,ite_eq_right (Nat.not_dvd_of_pos_of_lt hb.1 hb.2)]
  by_cases h : a = b
  · subst b
    rw [ha,ite_eq_left (dvd_refl q),ite_eq_left rfl]
    ring
  have hn : ¬ q ∣ index (opposite a) + index b := by
    rintro ⟨m,hm⟩
    have hne : index a ≠ index b := fun he => h (Fin.ext (Nat.add_right_cancel he))
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl|rfl|hm'
    · simp only [mul_zero] at hm
      omega
    · simp only [mul_one] at hm
      omega
    have : q * 2 ≤ q*m := Nat.mul_le_mul_left _ hm'
    omega
  rw [ite_eq_right h,ite_eq_right hn,sub_self]

/-- Exact inversion of the quadratic coefficient matrix. This formula
is valid before identifying duplicate diagonal products. -/
theorem inverse_weight (a : Slot q) (v : Slot q → ℂ) :
    ∑ k : Slot q, inverseRow a k * (∑ b : Slot q, weight k b * v b) =
      ((q:ℂ) * ((index a:ℂ) - q/2)) * v a := by
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ b : Slot q, ((∑ k : Slot q, inverseRow a k * root k ^ index b) *
        ((index b:ℂ)-q/2)) * v b := by
      apply sum_congr rfl
      intro b _
      rw [sum_mul,sum_mul]
      apply sum_congr rfl
      intro k _
      rw [weight]
      ring
    _ = _ := by
      simp_rw [inverse_row]
      simp

/-- No nonmiddle column has zero diagonal factor. -/
theorem column_ne_zero (a : Slot q) (ha : 2*index a ≠ q) :
    (q:ℂ) * ((index a:ℂ) - q/2) ≠ 0 := by
  have hq := level_pos a
  apply mul_ne_zero (by exact_mod_cast hq.ne')
  rw [sub_ne_zero]
  intro h
  apply ha
  have he : (2:ℂ)*index a = q := by rw [mul_comm]; exact (eq_div_iff two_ne_zero).mp h
  exact_mod_cast he


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
