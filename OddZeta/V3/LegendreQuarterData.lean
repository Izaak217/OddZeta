module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendrePullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreQuarterData · v3.0.3

The real quarter-period endpoint and the quotient of the two tangent
lines on the scaled Legendre curve. The angular coordinate is signed,
so both endpoint calculations use regular functions of the angle.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Quarter

open Real Set

variable {m s : ℝ}

/-- Positive complementary modulus. -/
def d (m : ℝ) : ℝ := √(1-m)

/-- The marked argument of the order-four example. -/
def t (m : ℝ) : ℝ := 1 / (1 + d m)

/-- The radical on the positive arc in the original coordinate. -/
def k (m s : ℝ) : ℝ := (1-d m) * √(s*(1-s)/(1-m*s))

/-- Positive argument of the real logarithm. -/
def ratio (m s : ℝ) : ℝ := (1-k m s) / (1+k m s)

/-- Tangent quotient in coordinates X = ms, Y = m y(s). -/
def g (m s : ℝ) : ℝ :=
  (m*y m s + (1+d m)*(m*s-1)) / (m*y m s - (1+d m)*(m*s-1))

/-- The signed extension of the radical to the whole angular line. -/
def angular (m a : ℝ) : ℝ := (1-d m)*sin a*cos a / D m a

/-- The complementary modulus is positive. -/
theorem d_pos (hm : m ∈ Ioo (0:ℝ) 1) : 0 < d m :=
  sqrt_pos.mpr (sub_pos.mpr hm.2)

/-- The square of the complementary modulus. -/
theorem d_sq (hm : m ∈ Ioo (0:ℝ) 1) : d m ^ 2 = 1-m :=
  sq_sqrt (sub_nonneg.mpr hm.2.le)

/-- The complementary modulus is strictly below one. -/
theorem d_lt (hm : m ∈ Ioo (0:ℝ) 1) : d m < 1 := by
  nlinarith [d_sq hm, hm.1]

/-- The distinguished endpoint is strictly interior. -/
theorem t_mem (hm : m ∈ Ioo (0:ℝ) 1) : t m ∈ Ioo (0:ℝ) 1 := by
  have hd := d_pos hm
  unfold t
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- The closed-interval form of the endpoint condition. -/
theorem t_closed (hm : m ∈ Ioo (0:ℝ) 1) : t m ∈ Icc (0:ℝ) 1 :=
  ⟨(t_mem hm).1.le, (t_mem hm).2.le⟩

/-- The Legendre characteristic at the distinguished argument. -/
theorem mt (hm : m ∈ Ioo (0:ℝ) 1) : m*t m = 1-d m := by
  have hd := d_pos hm
  rw [t, ← mul_div_assoc, mul_one, div_eq_iff (by positivity : 1+d m ≠ 0)]
  nlinarith [d_sq hm]

/-- The ordinate expression agrees with the positive square root, also
at both branch points. -/
theorem k_y (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    k m s = (1-d m) * (y m s / (1-m*s)) := by
  have hp := one_sub_pos hm hs.2
  have h := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hy : y m s ^ 2 = s*(1-s)*(1-m*s) := sq_sqrt (mul_nonneg h hp.le)
  unfold k
  congr 1
  rw [sqrt_eq_iff_eq_sq (div_nonneg h hp.le) (div_nonneg (show 0 ≤ y m s from sqrt_nonneg _) hp.le),
    div_pow, hy]
  field_simp

/-- On the positive arc the signed extension takes exactly the
prescribed radical value. -/
theorem angular_angle (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    angular m (angle s) = k m s := by
  have hy : y m s = Y m (angle s) := by
    rw [← y_X hm (angle_mem s), X_angle hs]
  have hd : D m (angle s)^2 = 1-m*s := by rw [D_sq hm, X_angle hs]
  have hp := D_pos hm (angle s)
  rw [angular, k_y hm hs, hy, Y, ← hd]
  field_simp

/-- A square factorization controls the two factors of the logarithm. -/
theorem angular_product (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    (1-angular m a)*(1+angular m a) =
      (1-(1-d m)*X a)^2 / D m a ^ 2 := by
  have hd := D_pos hm a
  rw [show (1-angular m a)*(1+angular m a) = 1-angular m a^2 by ring,
    angular, div_pow, sub_div' (pow_ne_zero 2 hd.ne')]
  congr 1
  rw [D_sq hm, mul_pow, mul_pow, cos_sq', X]
  linear_combination -(sin a ^ 2) * d_sq hm

/-- The two factors of the real logarithm stay positive for all angles. -/
theorem angular_pos (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    0 < 1-angular m a ∧ 0 < 1+angular m a := by
  have hn := third_pos hm (t_closed hm) (X_mem a)
  rw [mt hm] at hn
  have hd := D_pos hm a
  have hp : 0 < (1-angular m a)*(1+angular m a) := by
    rw [angular_product hm]
    positivity
  rcases (mul_pos_iff.mp hp) with h | h
  · exact h
  linarith [h.1, h.2]

/-- The positive logarithm argument has no exceptional endpoint. -/
theorem ratio_pos (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < ratio m s := by
  have h := angular_pos hm (angle s)
  rw [angular_angle hm hs] at h
  exact div_pos h.1 h.2

/-- Evaluation of the actual quotient of the two tangents, normalized by
its value at the starting point. -/
theorem neg_g (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    -g m s = ratio m s := by
  have hd := d_pos hm
  have hp := one_sub_pos hm hs.2
  have h : (1+d m)*(1-d m) = m := by nlinarith [d_sq hm]
  have hy : m*y m s = ((1+d m)*(1-m*s))*k m s := by
    rw [k_y hm hs]
    calc
      m*y m s = ((1+d m)*(1-d m))*y m s := by rw [h]
      _ = _ := by field_simp
  have ha : (1+d m)*(1-m*s) ≠ 0 := by positivity
  rw [g, hy, ratio, show (1+d m)*(m*s-1) = -((1+d m)*(1-m*s)) by ring]
  generalize (1+d m)*(1-m*s) = b at ha ⊢
  rw [show b*k m s + -b = -(b*(1-k m s)) by ring,
    show b*k m s - -b = b*(1+k m s) by ring, neg_div, neg_neg,
    mul_div_mul_left _ _ ha]

/-- The sign of the tangent quotient along the entire positive arc. -/
theorem neg_g_pos (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < -g m s := by
  rw [neg_g hm hs]
  exact ratio_pos hm hs

end OddZeta.V3.Legendre.Forms.Quarter

#lint+ docBlameThm
