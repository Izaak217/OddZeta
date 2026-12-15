module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowShort
public import OddZeta.Residues
import Mathlib.Tactic.LinearCombination

/-! # OddZeta.SingleRowSteps · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den PowerSeries

/-- The shorter coefficient Λ, using the number of multiples as b. -/
noncomputable def seed (k ℓ b : ℕ) : ℚ := coeff k (band 1 (ℓ+1) b)

/-- The actual uncorrected row with B=A+1 and order s=k+3. -/
noncomputable def row (k A e n : ℕ) : ℚ := R k (A*n+e) n

/-- The signed normalizer equals (-1)^j Q when y=Aj. -/
def signedBase (j y : ℕ) : ℚ := (-1 : ℚ)^j * base j y / 2

/-- Native normalization of the start and order step at the marked prime. -/
def readScale (p k j y : ℕ) : ℚ := signedBase j y * (p : ℚ)^k * scale k

/-- The native signed factor cancels the fourth power from rescaling F. -/
theorem base_factor (j : ℕ) {y : ℕ} (hy : 0 < y) :
    signedBase j y * factor j y ^ 4 = Z j := by
  have hc : 0 < (y+j).choose j := Nat.choose_pos (by omega)
  rw [signedBase, base, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose, add_comm j y, factor, Z]
  simp only [Nat.cast_mul, Nat.cast_pow]
  field_simp

/-- One genuine start or order step before changing the native multiplier. -/
noncomputable def delta (k A e j t : ℕ) : ℚ :=
  let y := A*j+e+t
  if t = A then R k y (j+1) - R k y j else R k (y+1) j - R k y j

/-- The A start steps followed by one order step telescope to the correct row. -/
theorem sum_delta (k A e j : ℕ) :
    ∑ t ∈ range (A+1), delta k A e j t = row k A e (j+1) - row k A e j := by
  rw [sum_range_succ]
  have he : (∑ t ∈ range A, delta k A e j t) = R k (A*j+e+A) j - R k (A*j+e) j := by
    have h := sum_range_sub (fun t => R k (A*j+e+t) j) A
    rw [Nat.add_zero] at h
    refine Eq.trans (sum_congr rfl ?_) h
    intro t ht
    simp only [delta, ite_eq_right (mem_range.mp ht).ne, ← add_assoc]
  rw [he, delta, ite_eq_left rfl, row, row, show A*(j+1)+e = A*j+e+A by ring]
  ring

variable {p : ℕ} [hp : Fact p.Prime]

/-- At a cut, clearing the native normalization leaves only the constant
of the polynomial multiplier times the shorter band coefficient. -/
theorem normalized_step {k j y ℓ b : ℕ} {H : ℚ⟦X⟧} {x z : ℚ}
    (hy : 0 < y) (hc : Cut p y (j+1) ℓ b) (hs : ℓ+b < p)
    (hm : Match p (rescale (p : ℚ) H) (C z))
    (hx : scale k * Z j * x = coeff k (H * F j y)) :
    Agree p (readScale p k j y * x) (z * seed k ℓ b) := by
  have hr := hm.mul (band_reduction hc hs) k
  rw [coeff_C_mul] at hr
  have he : (p : ℚ)^k * coeff k (H * F j y) =
      factor j y ^ 4 * coeff k (rescale (p : ℚ) H * band p y (j+1)) := by
    rw [← coeff_rescale, map_mul, F_rescale _ _ hy, mul_left_comm, coeff_C_mul]
  have ht : readScale p k j y * x = coeff k (rescale (p : ℚ) H * band p y (j+1)) := by
    apply mul_left_cancel₀ (Z_ne j)
    calc
      _ = signedBase j y * ((p : ℚ)^k * (scale k * Z j * x)) := by unfold readScale; ring
      _ = _ := by rw [hx, he, ← mul_assoc, base_factor j hy]
  rw [ht]
  exact hr

/-- The scaled linear multiplier reduces to j+2y. -/
theorem linear_match (j y : ℕ) :
    Match p (rescale (p : ℚ) (2*D y+j)) (C ((j+2*y : ℕ) : ℚ)) := by
  have ht : Match p 2 2 := by simpa only [Nat.cast_ofNat] using Match.nat (p := p) 2
  rw [map_add, map_mul, map_ofNat, map_natCast, rescale_D, map_natCast C (j+2*y),
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_comm (j : ℚ⟦X⟧)]
  have hy := (Match.nat (p := p) y).sub Match.scaledX
  rw [sub_zero] at hy
  exact (ht.mul hy).add (Match.nat _)

/-- The scaled quadratic multiplier reduces to its constant term. -/
theorem quadratic_match (j y : ℕ) :
    Match p (rescale (p : ℚ) (cert ((j+1 : ℕ) : ℚ⟦X⟧) (D y)))
      (C (cert ((j:ℚ)+1) y)) := by
  have he : ∀ q x : ℚ⟦X⟧, rescale (p : ℚ) (cert q x) =
      cert (rescale (p : ℚ) q) (rescale (p : ℚ) x) := by
    intros
    simp only [cert, map_add, map_mul, map_pow, map_ofNat, map_sub]
  have hc : ∀ q x : ℚ, C (cert q x) = cert (C q) (C x) := by
    intros
    simp only [cert, map_add, map_mul, map_pow, map_ofNat, map_sub]
  rw [he, map_natCast, rescale_D, hc, ← Nat.cast_succ, map_natCast, map_natCast]
  have hy := (Match.nat (p := p) y).sub Match.scaledX
  rw [sub_zero] at hy
  exact (Match.nat _).cert_match hy

/-- The order step has a positive sign after multiplying by 4j+2. -/
theorem order_identity (k j y : ℕ) :
    scale k * Z j * (((4*j+2 : ℕ) : ℚ) * (R k y (j+1)-R k y j)) =
      coeff k (cert ((j+1 : ℕ) : ℚ⟦X⟧) (D y) * F j y) := by
  have hf := step_order k y (q := j+1) (by omega)
  rw [Nat.add_sub_cancel, stepSeries, Nat.add_sub_cancel, mul_assoc (scale k), Z_rec] at hf
  rw [show ((4*j+2 : ℕ) : ℚ) = 4*((j+1 : ℕ) : ℚ)-2 by push_cast; ring]
  linear_combination -hf

/-- The native congruence applies uniformly to every summand at every k. -/
theorem native_delta {k A e j t ℓ b : ℕ}
    (hy : 0 < A*j+e+t) (hc : Cut p (A*j+e+t) (j+1) ℓ b) (hs : ℓ+b < p) :
    Agree p (readScale p k j (A*j+e+t) * (((4*j+2 : ℕ) : ℚ) * delta k A e j t))
      ((coefficient A t j (A*j+e+t) : ℚ) * seed k ℓ b) := by
  by_cases ht : t = A
  · subst t
    rw [delta, ite_eq_left rfl, coefficient_order hy]
    exact normalized_step hy hc hs (quadratic_match j _) (order_identity k j _)
  · have hr := normalized_step hy hc hs (linear_match j _) (step_start k j hy)
    rw [delta, ite_eq_right ht, coefficient, ite_eq_right ht, Nat.cast_mul, mul_left_comm, mul_assoc]
    exact (Agree.nat _).mul hr

end OddZeta.SingleRow

#lint+ docBlameThm

