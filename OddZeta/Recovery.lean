module

import Batteries.Tactic.Lint
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.Recovery · v0.3.0

A rational row with an arbitrary integral correction gives a vector in an
integer lattice. If two such vectors lie in a sufficiently small box, the
corrections coincide. No hypothesis on the Diophantine type of the target
is needed.
-/

@[expose] public section

namespace OddZeta.Recovery

/-- Translation of the numerator by a multiple of the denominator
preserves coprimality. -/
theorem translate {A H : ℤ} (h : IsCoprime A H) (m : ℤ) :
    IsCoprime (A + m * H) H := by
  obtain ⟨u, w, hu⟩ := h
  refine ⟨u, w - u * m, ?_⟩
  linear_combination hu

/-- The determinant of two solutions of the same primitive linear
congruence is divisible by the modulus. -/
theorem dvd_det {B H Q t z t' z' : ℤ} (h : IsCoprime B H)
    (ht : Q ∣ B * t + H * z) (ht' : Q ∣ B * t' + H * z') :
    Q ∣ t * z' - t' * z := by
  obtain ⟨u, w, hu⟩ := h
  obtain ⟨i, hi⟩ := ht
  obtain ⟨j, hj⟩ := ht'
  refine ⟨u * (i * z' - j * z) + w * (j * t - i * t'), ?_⟩
  linear_combination (u * z' - w * t') * hi + (w * t - u * z) * hj
    - (t * z' - t' * z) * hu

/-- The lattice vectors in a box with twice the squared radius below the
modulus have pairwise zero determinants. -/
theorem small_det {B H Q t z t' z' : ℤ} {T : ℝ} (h : IsCoprime B H)
    (ht : Q ∣ B * t + H * z) (ht' : Q ∣ B * t' + H * z')
    (bt : |(t : ℝ)| ≤ T) (bz : |(z : ℝ)| ≤ T)
    (bt' : |(t' : ℝ)| ≤ T) (bz' : |(z' : ℝ)| ≤ T)
    (hT : 2 * T ^ 2 < Q) : t * z' - t' * z = 0 := by
  have h0 : 0 ≤ T := (abs_nonneg _).trans bt
  have hlt : |((t * z' - t' * z : ℤ) : ℝ)| < Q := by
    push_cast
    refine lt_of_le_of_lt ((abs_sub _ _).trans ?_) hT
    rw [abs_mul, abs_mul, two_mul, sq]
    exact add_le_add (mul_le_mul bt bz' (abs_nonneg _) h0)
      (mul_le_mul bt' bz (abs_nonneg _) h0)
  have hlt' : |t * z' - t' * z| < Q := by exact_mod_cast hlt
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_det h ht ht')
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
  exact hlt'.trans_le (le_abs_self _)

/-- In the small box all nonvertical solutions with integral slope give the
same correction relative to the chosen integer anchor. -/
theorem slope_unique {B H Q t t' a a' m : ℤ} {T : ℝ} (h : IsCoprime B H)
    (ht : Q ∣ B * t + H * (t * (a - m)))
    (ht' : Q ∣ B * t' + H * (t' * (a' - m)))
    (pt : 0 < t) (pt' : 0 < t')
    (bt : |(t : ℝ)| ≤ T) (bz : |((t * (a - m) : ℤ) : ℝ)| ≤ T)
    (bt' : |(t' : ℝ)| ≤ T) (bz' : |((t' * (a' - m) : ℤ) : ℝ)| ≤ T)
    (hT : 2 * T ^ 2 < Q) : a = a' := by
  have he := small_det h ht ht' bt bz bt' bz' hT
  have hmul : t * t' * (a' - a) = 0 := by linear_combination he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
    (mul_pos pt pt').ne')).symm

/-- For QR = A/H in lowest terms, the reduced denominator of R + a/Q is
a positive multiple Ht. The lattice vector has coordinates t and t(a−m). -/
theorem denominator_vector {A H Q : ℤ} {R : ℚ} (hc : IsCoprime A H)
    (hp : 0 < H) (hq : 0 < Q) (hR : Q * R = (A : ℚ) / H) (a m : ℤ) :
    ∃ t : ℤ, 0 < t ∧ ((R + (a : ℚ) / Q).den : ℤ) = H * t ∧
      Q ∣ (A + m * H) * t + H * (t * (a - m)) := by
  let x : ℚ := R + (a : ℚ) / Q
  have hQ : (Q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hH : (H : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hx : x * (Q * H : ℚ) = A + a * H := by
    dsimp [x]
    rw [eq_div_iff hH] at hR
    rw [add_mul, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hQ, mul_comm R]
    rw [hR]
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have he : x.num * (Q * H) = (A + a * H) * (x.den : ℤ) := by
    have hy := hx
    conv_lhs at hy => lhs; rw [← x.num_div_den]
    rw [div_mul_eq_mul_div, div_eq_iff hden] at hy
    exact_mod_cast hy
  have hd : H ∣ (A + a * H) * (x.den : ℤ) := by
    rw [← he]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨t, ht⟩ := (translate hc a).symm.dvd_of_dvd_mul_left hd
  refine ⟨t, ?_, ht, x.num, ?_⟩
  · have hxpos : 0 < (x.den : ℤ) := by exact_mod_cast x.den_pos
    rw [ht] at hxpos
    exact pos_of_mul_pos_right hxpos hp.le
  · rw [ht] at he
    apply mul_right_cancel₀ hp.ne'
    linear_combination -he

/-- A small cleared error at a non-anchor correction places both coordinates
inside the box of radius √Q/2. Here v is the signed real correction in
units of the grid spacing. -/
theorem small_vector {A H Q : ℤ} {R : ℚ} {v : ℝ} {a m : ℤ} (hc : IsCoprime A H)
    (hp : 0 < H) (hq : 0 < Q) (hR : Q * R = (A : ℚ) / H)
    (hm : |v - m| ≤ 3 / 4) (ha : a ≠ m)
    (hcost : ((R + (a : ℚ) / Q).den : ℝ) * |v - a| / Q ≤ H / (8 * Real.sqrt Q)) :
    ∃ t : ℤ, 0 < t ∧ Q ∣ (A + m * H) * t + H * (t * (a - m)) ∧
      |(t : ℝ)| ≤ Real.sqrt Q / 2 ∧ |((t * (a - m) : ℤ) : ℝ)| ≤ Real.sqrt Q / 2 := by
  obtain ⟨t, ht, he, hd⟩ := denominator_vector hc hp hq hR a m
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast hq
  have hH : 0 < (H : ℝ) := by exact_mod_cast hp
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hs : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.2 hQ
  have hden : ((R + (a : ℚ) / Q).den : ℝ) = (H : ℝ) * t := by exact_mod_cast he
  have hb : 8 * t * |v - a| ≤ Real.sqrt Q := by
    rw [hden, div_le_div_iff₀ hQ (by positivity)] at hcost
    apply (mul_le_mul_iff_right₀ (mul_pos hH hs)).mp
    rw [mul_assoc (H : ℝ) (Real.sqrt Q) (Real.sqrt Q), ← sq, Real.sq_sqrt hQ.le]
    convert hcost using 1
    ring
  have h1 : (1 : ℝ) ≤ |(a : ℝ) - m| := by
    have hi : (1 : ℤ) ≤ |a - m| := by
      have hpos := abs_pos.mpr (sub_ne_zero.mpr ha)
      omega
    exact_mod_cast hi
  have hb' : |(a : ℝ) - m| ≤ 4 * |v - a| := by
    have htri := abs_sub_le (a : ℝ) v m
    rw [abs_sub_comm (a : ℝ) v] at htri
    linarith only [htri, h1, hm]
  have hz : (t : ℝ) * |(a : ℝ) - m| ≤ Real.sqrt Q / 2 := by
    linarith only [mul_le_mul_of_nonneg_left hb' ht'.le, hb]
  refine ⟨t, ht, hd, ?_, ?_⟩
  · rw [abs_of_pos ht']
    exact le_trans (le_mul_of_one_le_right ht'.le h1) hz
  · rw [Int.cast_mul, Int.cast_sub, abs_mul, abs_of_pos ht']
    exact hz

/-- For an arbitrary reduced rational row, there is at most one correction
other than m with cleared error at most H/(8√Q). The anchor is only required
to be within three quarters of the real correction. -/
theorem unique_small_correction {A H Q : ℤ} {R : ℚ} {v : ℝ} {a a' m : ℤ}
    (hc : IsCoprime A H) (hp : 0 < H) (hq : 0 < Q)
    (hR : Q * R = (A : ℚ) / H) (hm : |v - m| ≤ 3 / 4) (ha : a ≠ m) (ha' : a' ≠ m)
    (hcost : ((R + (a : ℚ) / Q).den : ℝ) * |v - a| / Q ≤ H / (8 * Real.sqrt Q))
    (hcost' : ((R + (a' : ℚ) / Q).den : ℝ) * |v - a'| / Q ≤ H / (8 * Real.sqrt Q)) :
    a = a' := by
  obtain ⟨t, ht, hd, bt, bz⟩ := small_vector hc hp hq hR hm ha hcost
  obtain ⟨t', ht', hd', bt', bz'⟩ := small_vector hc hp hq hR hm ha' hcost'
  apply slope_unique (translate hc m) hd hd' ht ht' bt bz bt' bz'
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast hq
  rw [div_pow, Real.sq_sqrt hQ.le]
  linarith

end OddZeta.Recovery

#lint+ docBlameThm
