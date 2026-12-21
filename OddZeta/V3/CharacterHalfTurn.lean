module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterResidue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # Avoiding the singular cube at conductor one · v3.0.0

A nontrivial phase is used at every higher weight. At conductor one
the alternating series gives a rational rescaling from the phase -1.
The common denominator is cleared in both comparison realizations.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

open HurwitzZeta Kummer

/-- The numerator series at the half-turn is alternating. -/
theorem phase_two : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have h : phase (1 : ZMod 2) = -1 := phase_primitive.eq_neg_one_of_two_right
  exact congrArg Subtype.val h

/-- The half-turn integral is the rational multiple of the Riemann zeta
function dictated by the even-denominator subsum. -/
theorem half_turn {w : ℕ} (hw : 1 < w) :
    -(2 : ℂ) ^ w * period w (-1) = ((2 : ℂ) ^ w - 2) * riemannZeta w := by
  have h1 : period w 1 = riemannZeta w := by
    simpa only [AddChar.map_zero_eq_one, map_zero, expZeta_zero] using
      period_eq (0 : ZMod 2) hw
  let f := fun n : ℕ => ((-1 : ℂ) ^ (n+1) + 1) * (1 / ((n : ℂ) + 1) ^ w)
  have hz := period_series hw (norm_one (α := ℂ))
  rw [h1] at hz
  have ht : HasSum f (period w (-1) + riemannZeta w) := by
    apply ((period_series hw (by simp : ‖(-1 : ℂ)‖ = 1)).add hz).congr_fun
    intro n
    simp only [f, add_mul, one_pow, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast]
  have he : HasSum (fun k : ℕ => f (2*k)) 0 := by
    apply hasSum_zero.congr_fun
    intro k
    simp [f, pow_succ, pow_mul]
  have ho : HasSum (fun k : ℕ => f (2*k+1)) (2 / (2 : ℂ) ^ w * riemannZeta w) := by
    apply (hz.mul_left _).congr_fun
    intro k
    simp only [f, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul,
      neg_sq, one_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat]
    rw [show 2 * (k : ℂ) + 1 + 1 = 2 * (k + 1 : ℂ) by ring, mul_pow]
    ring
  have h := (he.even_add_odd ho).unique ht
  rw [zero_add] at h
  have hx : (2 : ℂ) ^ w * (2 / (2 : ℂ) ^ w) = 2 := by
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))]
  linear_combination (2 : ℂ) ^ w * h - riemannZeta w * hx

/-- The common positive integer denominator for the change of argument. -/
def denominator (w : ℕ) : ℕ := 2 ^ w - 2

/-- This denominator would vanish at weight one. -/
theorem denominator_pos {w : ℕ} (hw : 1 < w) : 0 < denominator w := by
  have h : 2 ^ 1 < (2 : ℕ) ^ w := pow_right_strictMono₀ (by decide) hw
  rw [pow_one] at h
  exact Nat.sub_pos_of_lt h

variable {N : ℕ}

/-- An actual root-of-unity argument of order dividing the common level.
The zero angle is forbidden. -/
structure Point (N : ℕ) where
  /-- Denominator of the angle. -/
  f : ℕ
  /-- Positive denominator. -/
  pos : 0 < f
  /-- Common field inclusion. -/
  dvd : f ∣ N
  /-- The marked angle. -/
  a : ZMod f
  /-- No singular point. -/
  ne : a ≠ 0

/-- The additive circle and phases at the denominator are available. -/
instance (u : Point N) : NeZero u.f := ⟨u.pos.ne'⟩

namespace Point

/-- Transport of the angle by a common embedding. -/
def angle (u : Point N) (x : (ZMod N)ˣ) : ZMod u.f := u.a * (ZMod.unitsMap u.dvd x).val

/-- No conjugate point has zero angle. -/
theorem angle_ne (u : Point N) (x : (ZMod N)ˣ) : u.angle x ≠ 0 := by
  rw [angle]
  intro h
  exact u.ne ((ZMod.unitsMap u.dvd x).isUnit.mul_right_cancel (h.trans (zero_mul _).symm))

/-- The value calculated by the common automorphism is the conjugate phase. -/
theorem transport [NeZero N] (u : Point N) (x : (ZMod N)ˣ) :
    embedding x (phase u.a) = phase (u.angle x) :=
  embedding_phase u.dvd x u.a

/-- The rational-point phase lies on the designated level. -/
theorem order (u : Point N) : phase u.a ^ N = 1 := by
  obtain ⟨m, hm⟩ := u.dvd
  calc
    _ = phase u.a ^ (u.f * m) := congrArg (fun n => phase u.a ^ n) hm
    _ = 1 := by rw [pow_mul, phase_order, one_pow]

/-- The power operation on the torus preserves the constraint. -/
theorem power (u : Point N) : phase u.a ^ (N+1) = phase u.a := by
  rw [pow_succ, u.order, one_mul]

/-- The numerical period at a common embedding. -/
def value (u : Point N) (w : ℕ) (x : (ZMod N)ˣ) : ℂ :=
  period w (ZMod.stdAddChar (u.angle x))

end Point

variable {p : Finset Nat.Primes} {s : Finset Index} {w : ℕ}

/-- The half-turn always belongs to the comparison level. -/
def half (s : Finset Index) : Point (level s) :=
  ⟨2, by decide, dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _, 1, one_ne_zero⟩

/-- Every embedding fixes the half-turn. -/
theorem half_value (s : Finset Index) (w : ℕ) (x : (ZMod (level s))ˣ) :
    (half s).value w x = period w (-1) := by
  have he : ∀ b : (ZMod 2)ˣ, b.val = 1 := by decide
  have h : 2 ∣ level s := dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _
  change period w (ZMod.stdAddChar ((1 : ZMod 2) * (ZMod.unitsMap h x).val)) = _
  rw [he, mul_one, phase_two]

/-- Replace the sole conductor-one point by the half-turn. All other
points are used at their original primitive conductor. -/
def point (i : Grade p s w) : Point (level s) :=
  match i.val with
  | .inl _ => half s
  | .inr ⟨k, a⟩ =>
    if h : k.val.f = 1 then half s
    else
      letI : Nontrivial (ZMod k.val.f) := ZMod.nontrivial_iff.mpr h
      ⟨k.val.f, k.val.hf, divides k, a.val, a.isUnit.ne_zero⟩

/-- Integer numerator of the correction at each listed argument. -/
def correction (i : Grade p s w) : ℤ :=
  match i.val with
  | .inl _ => denominator w
  | .inr ⟨k, _⟩ => if k.val.f = 1 then -(2 : ℤ) ^ w else denominator w

/-- Each numerical column is recovered by the correction in every embedding. -/
theorem recover (hw : 1 < w) (i : Grade p s w) (x : (ZMod (level s))ˣ) :
    (correction i : ℂ) * (point i).value w x = (denominator w : ℂ) * raw i x := by
  rcases i with ⟨q | ⟨k, a⟩, hi⟩
  · exact (hw.ne hi).elim
  by_cases h : k.val.f = 1
  · have hz : a.val * (ZMod.unitsMap (divides k) x).val = 0 := by
      have : Subsingleton (ZMod k.val.f) := by rw [h]; infer_instance
      exact Subsingleton.elim _ _
    have hd : 2 ≤ (2 : ℕ) ^ w := by
      have he := denominator_pos hw
      unfold denominator at he
      omega
    simp only [correction, point, h, dite_true, ite_true, Int.cast_neg, Int.cast_pow,
      Int.cast_ofNat, half_value, raw, hz, map_zero, expZeta_zero,
      denominator, Nat.cast_sub hd, Nat.cast_pow, Nat.cast_ofNat]
    exact half_turn hw
  · simp only [correction, point, h, dite_false, ite_false, Int.cast_natCast, raw]
    exact congrArg ((denominator w : ℂ) * ·) (period_eq _ hw)

end OddZeta.V3.Character.Cube

#lint+ docBlameThm

