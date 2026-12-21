module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependence
public import OddZeta.V3.LegendreInfiniteOrder
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreQuinticDyadic · v3.0.4

The quintic endpoint of Example 8.5 has infinite order. Embed the algebraic
abscissas in an algebraic closure of the dyadic field. The ordinates stay
in the original group, where the Weierstrass duplication formula applies.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.QuinticDyadic

open WeierstrassCurve

/-- Every root of the quintic is a unit for every ultrametric norm. -/
theorem quintic_unit {F : Type*} [NormedField F] [IsUltrametricDist F] {a : F}
    (ha : a^5 - a - 1 = 0) : ‖a‖ = 1 := by
  have he := sub_eq_zero.mp ha
  rcases lt_trichotomy ‖a‖ 1 with h | h | h
  · have hb := IsUltrametricDist.norm_add_le_max (a^5) (-a)
    rw [← sub_eq_add_neg, he, norm_one, norm_pow, norm_neg] at hb
    exact absurd hb (not_le.mpr (max_lt (pow_lt_one₀ (norm_nonneg a) h (by decide)) h))
  · exact h
  · have hb := IsUltrametricDist.norm_add_le_max (1:F) a
    rw [← sub_eq_iff_eq_add.mp he, norm_pow, norm_one, max_eq_right h.le] at hb
    exact absurd hb (not_le.mpr (lt_self_pow₀ h (by decide)))

/-- Normalization of the absolute value on the algebraic closure of ℚ₂. -/
theorem norm_two : ‖(2 : PadicAlgCl 2)‖ = 1/2 := by
  have h : ‖algebraMap ℚ_[2] (PadicAlgCl 2) ((2 : ℕ) : ℚ_[2])‖ = ((2 : ℕ) : ℝ)⁻¹ :=
    (PadicAlgCl.norm_extends 2 _).trans Padic.norm_p
  rw [map_natCast] at h
  simpa only [Nat.cast_ofNat, one_div] using h

/-- Three is a dyadic unit. -/
theorem norm_three : ‖(3 : PadicAlgCl 2)‖ = 1 := by
  have h : ‖(2 : PadicAlgCl 2)‖ < ‖(1 : PadicAlgCl 2)‖ := by
    rw [norm_two, norm_one]
    norm_num
  rw [show (3 : PadicAlgCl 2) = 2 + 1 by norm_num,
    (PadicAlgCl.isNonarchimedean 2).add_eq_right_of_lt norm_neg h, norm_one]

/-- The scaled abscissa X = 1/(6a) has absolute value two at every dyadic embedding. -/
theorem norm_initial {a : PadicAlgCl 2} (ha : a^5 - a - 1 = 0) :
    ‖1 / (6*a)‖ = 2 := by
  rw [show (6 : PadicAlgCl 2) = 2 * 3 by norm_num,
    norm_div, norm_one, norm_mul, norm_mul, norm_two, norm_three, quintic_unit ha]
  norm_num

/-- The denominator of the duplication map at parameter 1/3. -/
def denominator {F : Type*} [Field F] (x : F) : F := 4*x*(x-1)*(x-1/3)

/-- The rational function for the abscissa of the double. -/
def doubleX {F : Type*} [Field F] (x : F) : F := (x^2-1/3)^2 / denominator x

private theorem dominant {x y : PadicAlgCl 2} (hx : 1 < ‖x‖) (hy : ‖y‖ = 1) :
    ‖x-y‖ = ‖x‖ := by
  have h : ‖-y‖ < ‖x‖ := by rwa [norm_neg, hy]
  rw [sub_eq_add_neg, (PadicAlgCl.isNonarchimedean 2).add_eq_left_of_lt norm_neg h]

/-- Above the unit ball the norm of the abscissa quadruples under doubling. -/
theorem norm_double {x : PadicAlgCl 2} (hx : 1 < ‖x‖) :
    ‖doubleX x‖ = 4 * ‖x‖ := by
  have hm : ‖(1/3 : PadicAlgCl 2)‖ = 1 := by rw [norm_div, norm_one, norm_three, div_one]
  have h4 : ‖(4 : PadicAlgCl 2)‖ = 1/4 := by
    rw [show (4 : PadicAlgCl 2) = 2^2 by norm_num, norm_pow, norm_two]
    norm_num
  have hs : 1 < ‖x^2‖ := by
    rw [norm_pow]
    exact one_lt_pow₀ hx (by decide)
  have hp := zero_lt_one.trans hx
  rw [doubleX, denominator, norm_div, norm_pow, dominant hs hm, norm_pow,
    norm_mul, norm_mul, norm_mul, h4, dominant hx norm_one, dominant hx hm]
  field_simp

/-- All the iterates used for doubling avoid the poles. -/
theorem denominator_ne {x : PadicAlgCl 2} (hx : 1 < ‖x‖) : denominator x ≠ 0 := by
  intro h
  have hp : 0 < ‖doubleX x‖ := by
    rw [norm_double hx]
    exact mul_pos (by norm_num) (zero_lt_one.trans hx)
  simp [doubleX, h] at hp

variable {K L : Type*} [Field K] [Field L]

private theorem map_denominator (f : L →+* K) (x : L) :
    f (denominator x) = denominator (f x) := by
  simp only [denominator, map_mul, map_sub, map_div₀, map_one, map_ofNat]

private theorem map_doubleX (f : L →+* K) (x : L) :
    f (doubleX x) = doubleX (f x) := by
  simp only [doubleX, map_div₀, map_pow, map_sub, map_one, map_ofNat, map_denominator]

variable [CharZero K]

/-- The abscissa in the ambient field. Its value at infinity is set to zero,
which is excluded by the nonvanishing denominator in the doubling lemma. -/
def coord : Points K 3 → K
  | .zero => 0
  | .some x _ _ => x

private theorem numerator_formula (x : K) :
    x^4 - (model K 3).b₄*x^2 - 2*(model K 3).b₆*x - (model K 3).b₈ =
      (x^2-1/3)^2 := by
  simp [model, curve, Affine.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.toAffine, WeierstrassCurve.map, b₄, b₆, b₈, parameter]
  ring

private theorem denominator_formula (x : K) :
    4*x^3 + (model K 3).b₂*x^2 + 2*(model K 3).b₄*x + (model K 3).b₆ =
      denominator x := by
  simp [model, curve, Affine.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.toAffine, WeierstrassCurve.map, b₂, b₄, b₆, parameter, denominator]
  ring

variable [DecidableEq K]

/-- The rational function computes actual group doubling for algebraic as
well as rational abscissas. -/
theorem coord_double (P : Points K 3) (hn : denominator (coord P) ≠ 0) :
    coord ((2:ℕ) • P) = doubleX (coord P) := by
  cases P with
  | zero => simp [coord, denominator] at hn
  | some x y hy =>
    change denominator x ≠ 0 at hn
    have hneg : y ≠ (model K 3).negY x y := by
      rw [ne_eq, ← Affine.den_duplication_eq_zero_iff hy.1, denominator_formula]
      exact hn
    rw [two_smul, Affine.Point.add_self_of_Y_ne hneg]
    change (model K 3).addX x x ((model K 3).slope x x y y) = doubleX x
    rw [Affine.addX_self_of_Y_ne hy.1 hneg, numerator_formula, denominator_formula, doubleX]

/-- Track each abscissa in a common field L, with one embedding in the
original field and any other embedding in the dyadic algebraic closure. -/
theorem iterate (f : L →+* K) (g : L →+* PadicAlgCl 2) {P : Points K 3} {x : L}
    (he : coord P = f x) (hx : ‖g x‖ = 2) (n : ℕ) :
    ∃ u : L, coord ((2^n : ℕ) • P) = f u ∧ ‖g u‖ = 2 * 4^n := by
  induction n with
  | zero => exact ⟨x, by simpa using he, by simpa using hx⟩
  | succ n ih =>
    obtain ⟨u, hu, hv⟩ := ih
    have hb : 1 < ‖g u‖ := by
      rw [hv]
      linarith [one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 4)]
    have hn : denominator u ≠ 0 := by
      intro h
      apply denominator_ne hb
      rw [← map_denominator, h, map_zero]
    have hn' : denominator (coord ((2^n : ℕ) • P)) ≠ 0 := by
      rw [hu, ← map_denominator]
      intro h
      exact hn (f.injective (h.trans (map_zero f).symm))
    refine ⟨doubleX u, ?_, ?_⟩
    · rw [pow_succ', mul_smul, coord_double _ hn', hu, map_doubleX]
    rw [map_doubleX, norm_double hb, hv, pow_succ]
    ring

/-- The norm sequence separates all powers-of-two multiples in the
original Weierstrass group. -/
theorem infinite_of_embedding (f : L →+* K) (g : L →+* PadicAlgCl 2) {P : Points K 3}
    {x : L} (he : coord P = f x) (hx : ‖g x‖ = 2) : ¬IsOfFinAddOrder P := by
  apply infinite_of_doubles
  intro i j hij
  obtain ⟨u, hu, hnu⟩ := iterate f g he hx i
  obtain ⟨v, hv, hnv⟩ := iterate f g he hx j
  change (2^i : ℕ) • P = (2^j : ℕ) • P at hij
  rw [hij, hv] at hu
  rw [← f.injective hu, hnv] at hnu
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 4)).injective
    (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hnu.symm)

open Polynomial in
/-- Every root lies in the relative algebraic closure of the rationals. -/
theorem quintic_algebraic {F : Type*} [Field F] [CharZero F] {a : F}
    (ha : a^5 - a - 1 = 0) : IsAlgebraic ℚ a := by
  refine ⟨X^5 - X - 1, ?_, ?_⟩
  · intro h
    have he := congrArg (Polynomial.eval (0:ℚ)) h
    norm_num at he
  · simpa only [map_sub, map_pow, Polynomial.aeval_X, map_one] using ha

/-- Infinite order for either choice of the ordinate over any field of
characteristic zero. Only the abscissas need to lie in an algebraic field. -/
theorem quintic_infinite {a : K} (ha : a^5 - a - 1 = 0) {P : Points K 3}
    (hx : coord P = 1 / (6*a)) : ¬IsOfFinAddOrder P := by
  let b : algebraicClosure ℚ K := ⟨a, mem_algebraicClosure_iff.mpr (quintic_algebraic ha)⟩
  let f := algebraMap (algebraicClosure ℚ K) K
  let g := (IsAlgClosed.lift (R := ℚ) (S := algebraicClosure ℚ K)
    (M := PadicAlgCl 2)).toRingHom
  have hb : b^5 - b - 1 = 0 := by
    apply f.injective
    rw [map_sub, map_sub, map_pow, map_one, map_zero]
    exact ha
  have hg : (g b)^5 - g b - 1 = 0 := by
    simpa only [map_sub, map_pow, map_one, map_zero] using congrArg g hb
  apply infinite_of_embedding f g (x := 1 / (6*b))
  · rw [map_div₀, map_one, map_mul, map_ofNat]
    exact hx
  rw [map_div₀, map_one, map_mul, map_ofNat]
  exact norm_initial hg

/-- Coordinate form of the criterion, allowing an equal presentation of
the same Weierstrass model. -/
theorem affine_infinite {W : Affine K} (hW : W = model K 3) {a x y : K}
    (ha : a^5 - a - 1 = 0) (hx : x = 1 / (6*a)) (hxy : W.Nonsingular x y) :
    ¬IsOfFinAddOrder (Affine.Point.some x y hxy) := by
  subst W
  exact quintic_infinite (P := .some x y hxy) ha hx

open Forms.Abel Set

/-- The analytic curve in the example is the real base change of the
rational model whose j-invariant is tested at three. -/
theorem third_model : (realCurve (1/3)).toAffine = model ℝ 3 := by
  simp [realCurve, model, curve, Affine.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, WeierstrassCurve.toAffine, parameter, one_div]

/-- The positive real point used by the integral has infinite order. -/
theorem real_infinite {a : ℝ} (ha : a^5 - a - 1 = 0)
    (hm : (1/3:ℝ) ∈ Ioo 0 1) (hs : 1 / (2*a) ∈ Ioo (0:ℝ) 1) :
    ¬IsOfFinAddOrder (affine hm (endpoint_sq hm hs)) := by
  unfold affine
  apply affine_infinite third_model ha
  rw [div_mul_div_comm, one_mul, show (3:ℝ)*(2*a) = 6*a by ring]

/-- The displacement R_s = X_s − Q of Example 8.5 is non-torsion.
The real branch and the two-torsion of Q are established here. -/
theorem marked_infinite {a : ℝ} (ha : a^5 - a - 1 = 0) (ha1 : 1 < a) :
    ¬IsOfFinAddOrder (Forms.Abel.marked (m := 1/3) (by norm_num) (1 / (2*a))) := by
  have hm : (1/3:ℝ) ∈ Ioo 0 1 := by norm_num
  have hp : 0 < a := by linarith
  have hs : 1 / (2*a) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hQ : IsOfFinAddOrder (origin hm) := by
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, ?_⟩
    rw [two_smul, origin]
    apply Affine.Point.add_self_of_Y_eq
    simp [Affine.negY, realCurve, WeierstrassCurve.toAffine]
  rw [marked_eq hm hs]
  intro ht
  have h := ht.add hQ
  rw [sub_add_cancel] at h
  exact real_infinite ha hm hs h

end OddZeta.V3.Legendre.QuinticDyadic

#lint+ docBlameThm
