module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterHalfTurn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Common denominator for all higher-weight arguments · v3.0.0

Rational rescaling of an individual extension is accompanied by the
same change of all marked readings. Multiplying each integral class
by its own numerator and the common denominator by the positive
degree factor achieves the correction without divisibility assumptions.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open IntegralExtension

variable {I X : Type} {H : Subgroup Gamma} {w : ℕ}
  {b : I → H → ℚ_[2]} {v : I → X → ℂ}

/-- Reduction commutes with an integral multiple on the ambient cochains. -/
theorem reduced_int (z : H → ℤ_[2]) (w a : ℕ) (k : ℤ) :
    reduced H w a (fun g => k • z g) = k • reduced H w a z := by
  unfold reduced
  rw [← map_zsmul]
  congr 1
  funext g
  rw [map_zsmul]
  rfl

/-- The regulator normalization is unchanged by rescaling with a rational. -/
theorem hodgePart_rat (w : ℕ) (q : ℚ) (z : ℂ) :
    hodgePart w ((q : ℂ) * z) = (q : ℂ) * hodgePart w z := by
  rw [hodgePart, hodgePart, mul_div_assoc, ← Complex.ofReal_ratCast,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  push_cast
  ring

/-- Change a list of rational coefficients in both realizations using
a common positive denominator. -/
def IntegralSource.rescale (D : IntegralSource H w b v) (k : I → ℤ) (d : ℕ) (hd : 0 < d) :
    IntegralSource H w (fun i g => ((k i : ℚ) / d : ℚ) • b i g)
      (fun i x => ((k i : ℚ) / d : ℚ) • v i x) where
  B := D.B
  c i := k i • D.c i
  m := d * D.m
  positive := Nat.mul_pos hd D.positive
  reg := D.reg
  hodge i x := by
    rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, D.hodge, Nat.cast_mul, Rat.smul_def,
      Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp
  z i g := k i • D.z i g
  offset i := (k i : ℚ_[2]) * D.offset i
  twist i g := by
    rw [zsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_intCast, D.twist, Nat.cast_mul,
      Rat.smul_def, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    have : (d : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp
  red := D.red
  injective := D.injective
  compatible a ha i := by
    rw [map_zsmul, D.compatible a ha, reduced_int]

variable {R : RowTheory H ℚ_[2]}

namespace Extensions

variable (A : Extensions H R)

/-- An integral multiple is a Baer sum with the same marked class. -/
theorem integer {z : ℂ} {u : H → ℚ_[2]} (h : A.realized w u z) (k : ℤ) :
    A.realized w (fun g => (k : ℚ_[2]) * u g) ((k : ℂ) * z) := by
  convert A.baer h h (k-1) using 1
  · funext g
    push_cast
    ring
  · push_cast
    ring

/-- Uniformly divide the marked systems in one family by a positive
integer. The class is still closed under Baer sum. -/
def divide (scale : Kummer.ScaleRule R) (d : ℕ) (hd : 0 < d) : Extensions H R where
  realized w u z := A.realized w (fun g => (d : ℚ_[2]) * u g) ((d : ℂ) * z)
  comp := by
    intro w u z hu g l
    have h := A.comp hu g l
    apply mul_left_cancel₀ (show (d : ℚ_[2]) ≠ 0 from Nat.cast_ne_zero.mpr hd.ne')
    rw [mul_add, ← mul_assoc]
    exact h
  row := by
    intro w u z hu
    have hn : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hk : (d : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simpa only [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ hk,
      inv_mul_cancel_left₀ hc] using scale _ _ (A.row hu) (d : ℚ)⁻¹ (inv_ne_zero hn)
  baer := by
    intro w u c z t hu hc k
    convert A.baer hu hc k using 1
    · funext g
      ring
    · ring

/-- Rational rescaling with a common denominator in the graded family. -/
theorem rescaled (scale : Kummer.ScaleRule R) {z : ℂ} {u : H → ℚ_[2]}
    (h : A.realized w u z) (k : ℤ) {d : ℕ} (hd : 0 < d) :
    (A.divide scale d hd).realized w (fun g => ((k : ℚ) / d : ℚ) • u g)
      (((k : ℚ) / d : ℚ) • z) := by
  change A.realized w (fun g => (d : ℚ_[2]) * _) ((d : ℂ) * _)
  convert A.integer h k using 1
  · funext g
    rw [Rat.smul_def, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
      ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  · rw [Rat.smul_def, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
      ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]

end Extensions

namespace Cube

variable {p : Finset Nat.Primes} {s : Finset Index}

/-- The correction brings the unscaled geometric value back to the
original conductor at every embedding. -/
theorem normalized (hw : 1 < w) (i : Grade p s w) (x : (ZMod (level s))ˣ) :
    ((correction i : ℚ) / denominator w : ℚ) • (point i).value w x = raw i x := by
  have hn : (denominator w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_pos hw).ne'
  rw [Rat.smul_def, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  apply mul_left_cancel₀ hn
  rw [← mul_assoc, mul_div_cancel₀ _ hn, recover hw]

/-- The same formula for the normalized Hodge reading. -/
theorem normalized_hodge (hw : 1 < w) (i : Grade p s w) (x : (ZMod (level s))ˣ) :
    ((correction i : ℚ) / denominator w : ℚ) • hodgePart w ((point i).value w x) =
      hodgePart w (raw i x) := by
  rw [Rat.smul_def, ← hodgePart_rat, ← Rat.smul_def, normalized hw]

/-- A higher-weight comparison using no singular cube. -/
structure Nonsingular (p : Finset Nat.Primes) (s : Finset Index) (w : ℕ)
    (H : Subgroup Gamma) (R : RowTheory H ℚ_[2]) (A : Extensions H R) where
  /-- Upper arithmetic entries attached to the nontrivial phases. -/
  b : Grade p s w → H → ℚ_[2]
  /-- Geometric compatibility of the marked cube rows. -/
  realized : ∀ i, A.realized w (b i) ((point i).value w 1)
  /-- Integral comparison for the actual rows. -/
  source : IntegralSource H w b (fun i x => hodgePart w ((point i).value w x))

/-- Recover the original conductor, including the ordinary zeta point. -/
def Nonsingular.rawDegree {A : Extensions H R} (D : Nonsingular p s w H R A)
    (hw : 1 < w) (scale : Kummer.ScaleRule R) :
    RawDegree p s w H R (A.divide scale (denominator w) (denominator_pos hw)) where
  b i g := ((correction i : ℚ) / denominator w : ℚ) • D.b i g
  realized i := by
    rw [← normalized hw i 1]
    exact A.rescaled scale (D.realized i) _ _
  source := by
    have he : (fun (i : Grade p s w) x => hodgePart w (raw i x)) =
         fun i x => ((correction i : ℚ) / denominator w : ℚ) •
           hodgePart w ((point i).value w x) :=
      funext fun i => funext fun x => (normalized_hodge hw i x).symm
    rw [he]
    exact D.source.rescale correction _ (denominator_pos hw)

end Cube

end OddZeta.V3.Character

#lint+ docBlameThm

