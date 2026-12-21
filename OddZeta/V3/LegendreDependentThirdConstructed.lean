module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendrePrincipalDivisor
public import OddZeta.V3.LegendreDependentThirdExactTwice
public import OddZeta.V3.LegendreAlgebraic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # OddZeta.V3.LegendreDependentThirdConstructed · v3.0.8-a

Unconditional construction of `Principal C` and `Principal.Closed` from any
`Clearing` on the Legendre elliptic curves, eliminating the principal-divisor
geometric input for eq. (8.11) and `Differential s`.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Polynomial WeierstrassCurve Forms Forms.Abel Real Set MeasureTheory Filter Topology
open scoped Classical

section OvalBridge

/-- A polynomial over `RealAlg` evaluated at a `RealAlg` point yields an algebraic complex number. -/
theorem RealAlg.eval_map_mem (p : RealAlg[X]) (a : RealAlg) :
    (((p.map RealAlg.subtype).eval (a : ℝ) : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ := by
  have h : (p.map RealAlg.subtype).eval (a : ℝ) = ((p.eval a : RealAlg) : ℝ) := by
    simpa using (Polynomial.eval_map_apply RealAlg.subtype a (p := p))
  rw [h]
  exact (p.eval a).property

/-- Bézout certificate from triple coprimality in `K[X]`: if every common divisor of `u, v, w`
is a unit, then `u, v, w` cannot vanish simultaneously at any point after mapping to `ℝ`. -/
theorem no_common_real_root {u v w : RealAlg[X]}
    (hcop : ∀ p : RealAlg[X], p ∣ u → p ∣ v → p ∣ w → IsUnit p) (x : ℝ)
    (hu : (u.map RealAlg.subtype).eval x = 0)
    (hv : (v.map RealAlg.subtype).eval x = 0)
    (hw : (w.map RealAlg.subtype).eval x = 0) : False := by
  set d₁ := EuclideanDomain.gcd u v
  set d := EuclideanDomain.gcd d₁ w
  have hd_u : d ∣ u := (EuclideanDomain.gcd_dvd_left d₁ w).trans (EuclideanDomain.gcd_dvd_left u v)
  have hd_v : d ∣ v := (EuclideanDomain.gcd_dvd_left d₁ w).trans (EuclideanDomain.gcd_dvd_right u v)
  have hd_w : d ∣ w := EuclideanDomain.gcd_dvd_right d₁ w
  obtain ⟨k, hk⟩ := isUnit_iff_exists_inv.mp (hcop d hd_u hd_v hd_w)
  have h1 : d₁ = u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v :=
    EuclideanDomain.gcd_eq_gcd_ab u v
  have h2 : d = d₁ * EuclideanDomain.gcdA d₁ w + w * EuclideanDomain.gcdB d₁ w :=
    EuclideanDomain.gcd_eq_gcd_ab d₁ w
  have hbez : (u * (EuclideanDomain.gcdA u v * EuclideanDomain.gcdA d₁ w * k) +
      v * (EuclideanDomain.gcdB u v * EuclideanDomain.gcdA d₁ w * k) +
      w * (EuclideanDomain.gcdB d₁ w * k)) = 1 := by
    calc _ = (d₁ * EuclideanDomain.gcdA d₁ w + w * EuclideanDomain.gcdB d₁ w) * k := by
            rw [h1]; ring
      _ = d * k := by rw [← h2]
      _ = 1 := hk
  have hev := congrArg (fun p => (p.map RealAlg.subtype).eval x) hbez
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hu, hv, hw,
    zero_mul, add_zero] at hev
  exact zero_ne_one hev

/-- Explicit Weierstrass coordinates of the marked pole `S_t = X_t - Q = (1/t, -y(m,t)/t²)`. -/
theorem marked_coords {m t : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ hns : (realCurve m).toAffine.Nonsingular (1 / t) (-Forms.y m t / t ^ 2),
      Forms.Abel.marked hm t = WeierstrassCurve.Affine.Point.some (1 / t) (-Forms.y m t / t ^ 2) hns := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have hm0 : m ≠ 0 := hm.1.ne'
  have hysq : Forms.y m t ^ 2 = poly m t := endpoint_sq hm ht
  have heq : (realCurve m).toAffine.Equation (1 / t) (-Forms.y m t / t ^ 2) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [realCurve, WeierstrassCurve.toAffine]
    have h1 : (-Forms.y m t / t ^ 2) ^ 2 = poly m t / t ^ 4 := by
      rw [div_pow, neg_sq, hysq]; ring
    rw [h1]
    unfold poly
    field_simp [ht0]
    ring
  let _ := real_elliptic hm
  have hns : (realCurve m).toAffine.Nonsingular (1 / t) (-Forms.y m t / t ^ 2) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular (W := (realCurve m).toAffine)).mp heq
  refine ⟨hns, ?_⟩
  rw [marked_eq hm ht]
  have hnegQ : -origin hm = origin hm := by
    rw [origin, WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    simp [WeierstrassCurve.Affine.negY, realCurve, WeierstrassCurve.toAffine]
  rw [sub_eq_add_neg, hnegQ]
  have hne : m * t ≠ 0 := mul_ne_zero hm0 ht0
  have hxy : ¬(m * t = 0 ∧ m * Forms.y m t = (realCurve m).toAffine.negY 0 0) :=
    fun h => hne h.1
  change WeierstrassCurve.Affine.Point.some (m * t) (m * Forms.y m t) _ +
      WeierstrassCurve.Affine.Point.some 0 0 _ = _
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hslope : (realCurve m).toAffine.slope (m * t) 0 (m * Forms.y m t) 0 = Forms.y m t / t := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
    field_simp [hm0, ht0]
    ring
  have hX : (realCurve m).toAffine.addX (m * t) 0 (Forms.y m t / t) = 1 / t := by
    simp only [WeierstrassCurve.Affine.addX, realCurve, WeierstrassCurve.toAffine]
    rw [div_pow, hysq]
    unfold poly
    field_simp [ht0]
    ring
  constructor
  · rw [hslope, hX]
  · rw [hslope]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, hX]
    simp only [realCurve, WeierstrassCurve.toAffine]
    field_simp [ht0]
    ring

/-- Injective group homomorphism from `E_m(RealAlg)` into `RealPoints m`. -/
def embedRealPoints (mK : RealAlg) : (affK mK).Point →+ RealPoints (mK : ℝ) :=
  WeierstrassCurve.Affine.Point.map (W' := affK mK) (Algebra.ofId RealAlg ℝ)

/-- `embedRealPoints` is injective. -/
theorem embedRealPoints_injective (mK : RealAlg) :
    Function.Injective (embedRealPoints mK) :=
  WeierstrassCurve.Affine.Point.map_injective _

/-- Action of `embedRealPoints` on an affine point `(x, y)`. -/
theorem embedRealPoints_some (mK : RealAlg) {x y : RealAlg}
    (h : (affK mK).Nonsingular x y)
    (hR : (realCurve (mK : ℝ)).toAffine.Nonsingular (x : ℝ) (y : ℝ)) :
    embedRealPoints mK (WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some (x : ℝ) (y : ℝ) hR := rfl

/-- Derivative of `m * y(m, x)` on `(0, 1)` in terms of `derivative (cubicPoly m)`. -/
theorem hasDerivAt_mul_y {m x : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun a => m * Forms.y m a)
      ((derivative (cubicPoly m)).eval (m * x) / (2 * Forms.y m x)) x := by
  have hpos : 0 < poly m x := by
    unfold poly
    have h1 := hx.1
    have h2 := sub_pos.mpr hx.2
    have h3 : 0 < 1 - m * x := by nlinarith [hm.1, hm.2, hx.1, hx.2]
    positivity
  have hpoly_eq : ∀ a, m ^ 2 * poly m a = (cubicPoly m).eval (m * a) := by
    intro a
    rw [cubicPoly_eval]
    unfold poly
    ring
  have hmy : ∀ a, a ∈ Ioo (0 : ℝ) 1 → m * Forms.y m a = Real.sqrt ((cubicPoly m).eval (m * a)) := by
    intro a _
    rw [← hpoly_eq a, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.1.le]
    rfl
  have hFpos : 0 < (cubicPoly m).eval (m * x) := by
    rw [← hpoly_eq x]
    exact mul_pos (pow_pos hm.1 2) hpos
  have hd_inner : HasDerivAt (fun a => (cubicPoly m).eval (m * a))
      ((derivative (cubicPoly m)).eval (m * x) * m) x := by
    have h1 : HasDerivAt (fun t => (cubicPoly m).eval t)
        ((derivative (cubicPoly m)).eval (m * x)) (m * x) :=
      Polynomial.hasDerivAt (cubicPoly m) (m * x)
    have h2 : HasDerivAt (fun a => m * a) m x := by
      simpa using (hasDerivAt_id x).const_mul m
    exact h1.comp x h2
  have hd_sqrt : HasDerivAt (fun a => Real.sqrt ((cubicPoly m).eval (m * a)))
      (((derivative (cubicPoly m)).eval (m * x) * m) /
        (2 * Real.sqrt ((cubicPoly m).eval (m * x)))) x :=
    hd_inner.sqrt hFpos.ne'
  have hloc : (fun a => m * Forms.y m a) =ᶠ[𝓝 x]
      (fun a => Real.sqrt ((cubicPoly m).eval (m * a))) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hmy
  have hd := hd_sqrt.congr_of_eventuallyEq hloc
  convert hd using 1
  rw [← hmy x hx]
  have hm0 : m ≠ 0 := hm.1.ne'
  have hy0 : Forms.y m x ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hm0, hy0]

/-- Continuity of `m * y(m, x)` on `[0, 1]`. -/
theorem continuousOn_mul_y {m : ℝ} :
    ContinuousOn (fun a => m * Forms.y m a) (Icc (0 : ℝ) 1) := by
  have hcont : Continuous (fun a : ℝ => m * Real.sqrt (poly m a)) := by
    unfold poly
    fun_prop
  exact hcont.continuousOn

/-- Pointwise evaluation of a `RealAlg` pole rational function gives `xi`. -/
theorem pole_eval_eq_xi {m t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (2 * (-Forms.y m t / t ^ 2)) / (m * x - 1 / t) * omega m x = xi m t x := by
  have ht0 : t ≠ 0 := ht.1.ne'
  unfold xi third
  have h1 : (2 * (-Forms.y m t / t ^ 2)) / (m * x - 1 / t) =
      (2 * Forms.y m t / t) / (1 - m * t * x) := by
    have hsub : m * x - 1 / t = -(1 - m * t * x) / t := by
      field_simp [ht0]
      ring
    rw [hsub]
    field_simp [ht0]
  rw [h1]
  ring

end OvalBridge

section Construction

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}

/-- Real-valued logarithmic derivative integrand for the `(i, k)` clearing. -/
def realLogRHS (s : D.Selection) (C : ∀ i k, Clearing s i k) (i : I) (k : J i)
    (lam : ℝ) (x : ℝ) : ℝ :=
  ((C i k).N : ℝ) * (xi (D.m i) (D.t i k) x -
    ∑ b : Fiber s i, (coord s i k b : ℝ) * xi (D.m i) (D.t i b) x) +
    lam * omega (D.m i) x

/-- Complexification of `realLogRHS` equals `logarithmic` with correction `-lam`. -/
theorem realLogRHS_cast (C : ∀ i k, Clearing s i k) (i : I) (k : J i) (lam x : ℝ) :
    (realLogRHS s C i k lam x : ℂ) =
      logarithmic s i k (C i k).N (-(lam : ℂ)) x := by
  unfold realLogRHS logarithmic defect pole
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_ratCast, neg_mul, sub_neg_eq_add]

/-- Continuity of `xi m t` on the open interval `(0, 1)`. -/
theorem continuousAt_xi {m t x : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) : ContinuousAt (xi m t) x := by
  have hpos : 0 < poly m x := by
    unfold poly
    have h3 : 0 < 1 - m * x := by nlinarith [hm.1, hm.2, hx.1, hx.2]
    have h1 := hx.1
    have h2 := sub_pos.mpr hx.2
    positivity
  have hden1 : 2 * Forms.y m x ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  have hden2 : 1 - m * t * x ≠ 0 := by
    have hmt : m * t < 1 := by nlinarith [hm.1, hm.2, ht.1, ht.2]
    have hmtx : m * t * x < 1 := by nlinarith [hm.1, ht.1, hx.1, hx.2, hmt]
    linarith
  unfold xi third omega Forms.y poly
  apply ContinuousAt.mul continuousAt_const
  apply ContinuousAt.div
  · apply ContinuousAt.div continuousAt_const
    · apply ContinuousAt.mul continuousAt_const
      exact (by fun_prop : ContinuousAt (fun a => a * (1 - a) * (1 - m * a)) x).sqrt
    · exact hden1
  · fun_prop
  · exact hden2

/-- Continuity of `omega m` on the open interval `(0, 1)`. -/
theorem continuousAt_omega {m x : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (omega m) x := by
  have hpos : 0 < poly m x := by
    unfold poly
    have h3 : 0 < 1 - m * x := by nlinarith [hm.1, hm.2, hx.1, hx.2]
    have h1 := hx.1
    have h2 := sub_pos.mpr hx.2
    positivity
  have hden1 : 2 * Forms.y m x ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  unfold omega Forms.y poly
  apply ContinuousAt.div continuousAt_const
  · apply ContinuousAt.mul continuousAt_const
    exact (by fun_prop : ContinuousAt (fun a => a * (1 - a) * (1 - m * a)) x).sqrt
  · exact hden1

/-- Integrability of `realLogRHS` on `[0, 1]`. -/
theorem realLogRHS_integrable (C : ∀ i k, Clearing s i k) (i : I) (k : J i) (lam : ℝ) :
    IntervalIntegrable (realLogRHS s C i k lam) volume 0 1 := by
  have h1 : IntervalIntegrable (xi (D.m i) (D.t i k)) volume 0 1 :=
    (normalized_eq (D.hm i) (by simp : (1 : ℝ) ∈ Icc 0 1)
      (Ioo_subset_Icc_self (D.ht i k))).1
  have hsum : IntervalIntegrable
      (fun x => ∑ b : Fiber s i, (coord s i k b : ℝ) * xi (D.m i) (D.t i b) x) volume 0 1 := by
    have hs := IntervalIntegrable.sum (s := (Finset.univ : Finset (Fiber s i)))
      (f := fun b x => (coord s i k b : ℝ) * xi (D.m i) (D.t i b) x)
      (fun b _ => ((normalized_eq (D.hm i) (by simp : (1 : ℝ) ∈ Icc 0 1)
        (Ioo_subset_Icc_self (D.ht i b))).1).const_mul (coord s i k b : ℝ))
    convert hs using 1
    funext x
    rw [Finset.sum_apply]
  have hw : IntervalIntegrable (omega (D.m i)) volume 0 1 :=
    (F_eq (D.hm i) (by simp : (1 : ℝ) ∈ Icc 0 1)).1
  exact ((h1.sub hsum).const_mul _).add (hw.const_mul _)

/-- Continuity of `realLogRHS` at every interior point of `(0, 1)`. -/
theorem realLogRHS_continuousAt (C : ∀ i k, Clearing s i k) (i : I) (k : J i) (lam : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (realLogRHS s C i k lam) x := by
  unfold realLogRHS
  apply ContinuousAt.add
  · apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.sub (continuousAt_xi (D.hm i) (D.ht i k) hx)
    have hsum : ∀ (t : Finset (Fiber s i)),
        ContinuousAt (fun a => ∑ b ∈ t, (coord s i k b : ℝ) * xi (D.m i) (D.t i b) a) x := by
      intro t
      induction t using Finset.induction with
      | empty => simp [continuousAt_const]
      | insert b t hb ih =>
        simp only [Finset.sum_insert hb]
        exact (continuousAt_const.mul (continuousAt_xi (D.hm i) (D.ht i b) hx)).add ih
    exact hsum Finset.univ
  · exact continuousAt_const.mul (continuousAt_omega (D.hm i) hx)

/-- Real-valued function with zero derivative on `(a, b)` and continuous on `[a, b]` has
equal endpoint values. -/
theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  · obtain ⟨c, _, hc'⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hc
      (fun x hx => hd x hx)
    have hsub : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have h0 : f b - f a = 0 := by
      have := (div_eq_iff hsub).mp hc'.symm
      simpa using this
    exact sub_eq_zero.mp h0

omit [∀ i, Fintype (J i)] in
/-- Algebraic ordinate of a marked endpoint in `RealAlg`. -/
theorem sample_y_alg (D : Samples J) (i : I) (j : J i) :
    (Forms.y (D.m i) (D.t i j) : ℂ) ∈ algebraicClosure ℚ ℂ := by
  have hm := D.hm i
  have ht := D.ht i j
  have hpoly_nonneg : 0 ≤ poly (D.m i) (D.t i j) := by
    unfold poly
    have h3 : 0 < 1 - D.m i * D.t i j := by nlinarith [hm.1, hm.2, ht.1, ht.2]
    have h1 := ht.1
    have h2 := sub_pos.mpr ht.2
    positivity
  have hpoly_alg : (poly (D.m i) (D.t i j) : ℂ) ∈ algebraicClosure ℚ ℂ := by
    unfold poly
    push_cast
    exact (algebraicClosure ℚ ℂ).mul_mem
      ((algebraicClosure ℚ ℂ).mul_mem (D.algt i j)
        ((algebraicClosure ℚ ℂ).sub_mem (algebraicClosure ℚ ℂ).one_mem (D.algt i j)))
      ((algebraicClosure ℚ ℂ).sub_mem (algebraicClosure ℚ ℂ).one_mem
        ((algebraicClosure ℚ ℂ).mul_mem (D.algm i) (D.algt i j)))
  exact RealAlg.sqrt_mem hpoly_nonneg hpoly_alg

/-- Algebraic data extracted from a clearing `C i k` via the chord-and-tangent construction on
`E_m(RealAlg)`. -/
structure ClearingPolyData (C : ∀ i k, Clearing s i k) (i : I) (k : J i) where
  /-- Holomorphic correction constant in `RealAlg`. -/
  lam : RealAlg
  /-- Nonzero norm constant `g * g.conj = c₀`. -/
  c₀ : RealAlg
  /-- `c₀ ≠ 0`. -/
  hc₀ : c₀ ≠ 0
  /-- Coprime numerator `u` of `g = (u + v Y) / w`. -/
  u : RealAlg[X]
  /-- Coprime `Y`-numerator `v` of `g = (u + v Y) / w`. -/
  v : RealAlg[X]
  /-- Coprime denominator `w` of `g = (u + v Y) / w`. -/
  w : RealAlg[X]
  /-- Numerator `P` of `(logDeriv g).re = P / Q`. -/
  P : RealAlg[X]
  /-- Denominator `Q` of `(logDeriv g).re = P / Q`. -/
  Q : RealAlg[X]
  /-- `w ≠ 0`. -/
  hw_ne : w ≠ 0
  /-- Triple coprimality of `u, v, w`. -/
  hcop : ∀ p : RealAlg[X], p ∣ u → p ∣ v → p ∣ w → IsUnit p
  /-- Norm identity `u² - v² F = c₀ w²`. -/
  hnorm_poly : u ^ 2 - v ^ 2 * cubicPoly ⟨D.m i, D.algm i⟩ = Polynomial.C c₀ * w ^ 2
  /-- Nonvanishing of `w` at `0`. -/
  hw0_eval : w.eval 0 ≠ 0
  /-- Nonvanishing of `w` at `m`. -/
  hwm_eval : w.eval ⟨D.m i, D.algm i⟩ ≠ 0
  /-- Branch-point value squared at `0`. -/
  hu0_sq : u.eval 0 ^ 2 = c₀ * w.eval 0 ^ 2
  /-- Branch-point value squared at `m`. -/
  hum_sq : u.eval ⟨D.m i, D.algm i⟩ ^ 2 = c₀ * w.eval ⟨D.m i, D.algm i⟩ ^ 2
  /-- Real polynomial differential identity from `(Dω g).re`. -/
  hpoly_re : Q * (2 * (derivative v * w - v * derivative w) * cubicPoly ⟨D.m i, D.algm i⟩ +
      v * w * derivative (cubicPoly ⟨D.m i, D.algm i⟩)) = P * u * w
  /-- Imaginary polynomial differential identity from `(Dω g).im`. -/
  hpoly_im : Q * (2 * (derivative u * w - u * derivative w)) = P * v * w
  /-- Nonvanishing of `Q(m x)` across `[0, 1]`. -/
  hQ_eval_ne : ∀ x ∈ Icc (0 : ℝ) 1, (Q.map RealAlg.subtype).eval (D.m i * x) ≠ 0
  /-- Evaluation of `(P / Q) * omega` reproduces `realLogRHS`. -/
  hPQ_eq_rhs : ∀ x ∈ Ioo (0 : ℝ) 1,
      ((P.map RealAlg.subtype).eval (D.m i * x) /
        (Q.map RealAlg.subtype).eval (D.m i * x)) * omega (D.m i) x =
      realLogRHS s C i k (lam : ℝ) x

/-- Construct the marked pole point `(1/t, -y/t²)` on `E_m(RealAlg)`. -/
def polePointK (D : Samples J) (i : I) (j : J i) : (affK (⟨D.m i, D.algm i⟩ : RealAlg)).Point :=
  let m := D.m i
  let hm := D.hm i
  let mK : RealAlg := ⟨m, D.algm i⟩
  let tK : RealAlg := ⟨D.t i j, D.algt i j⟩
  let yK : RealAlg := ⟨Forms.y m (D.t i j), sample_y_alg D i j⟩
  WeierstrassCurve.Affine.Point.some (1 / tK) (-yK / tK ^ 2) (by
    have hmK0 : mK ≠ 0 := fun h => hm.1.ne' (congrArg Subtype.val h)
    have hmK1 : mK ≠ 1 := fun h => hm.2.ne (congrArg Subtype.val h)
    let _ := curveK_isElliptic hmK0 hmK1
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, affK_equation_iff]
    apply Subtype.ext
    have hysq : Forms.y m (D.t i j) ^ 2 = poly m (D.t i j) := endpoint_sq hm (D.ht i j)
    have ht0 : D.t i j ≠ 0 := (D.ht i j).1.ne'
    have hev : (((cubicPoly mK).eval (1 / tK) : RealAlg) : ℝ) =
        (1 / D.t i j) * (1 / D.t i j - 1) * (1 / D.t i j - m) := by
      rw [cubicPoly_eval]; rfl
    change (-Forms.y m (D.t i j) / D.t i j ^ 2) ^ 2 =
      (((cubicPoly mK).eval (1 / tK) : RealAlg) : ℝ)
    rw [hev, div_pow, neg_sq, hysq]
    unfold poly
    field_simp [ht0])

omit [∀ i, Fintype (J i)] in
/-- `polePointK` maps to `point D i j` under `embedRealPoints`. -/
theorem embed_polePointK (D : Samples J) (i : I) (j : J i) :
    embedRealPoints ⟨D.m i, D.algm i⟩ (polePointK D i j) = point D i j := by
  obtain ⟨hnsR, hpt⟩ := marked_coords (D.hm i) (D.ht i j)
  unfold polePointK point
  rw [hpt]
  exact embedRealPoints_some ⟨D.m i, D.algm i⟩ _ hnsR

/-- Integer clearing weights on `Option (Fiber s i)` (`none ↦ N`, `some b ↦ -coeff b`). -/
def clearingZCoeff (C : ∀ i k, Clearing s i k) (i : I) (k : J i) : Option (Fiber s i) → ℤ
  | none => ((C i k).N : ℤ)
  | some b => -(C i k).coeff b

/-- Marked pole points on `Option (Fiber s i)` (`none ↦ S_k`, `some b ↦ S_b`). -/
def clearingPts (D : Samples J) (s : D.Selection) (i : I) (k : J i) :
    Option (Fiber s i) → (affK (⟨D.m i, D.algm i⟩ : RealAlg)).Point
  | none => polePointK D i k
  | some b => polePointK D i b

/-- Construct `P, Q : RealAlg[X]` representing the rational part of `logDeriv g` and prove the
two polynomial differential identities together with real evaluation to `realLogRHS`. -/
theorem clearing_PQ_step (C : ∀ i k, Clearing s i k) (i : I) (k : J i)
    (g : FunField (⟨D.m i, D.algm i⟩ : RealAlg)) (lam c₀ : RealAlg)
    (hg0 : g ≠ 0) (hc₀ : c₀ ≠ 0) (hnorm : g * g.conj = FunField.ofK c₀)
    (u v w : RealAlg[X]) (hw_ne : w ≠ 0) (hre_g : g.re = rf u / rf w)
    (him_g : g.im = rf v / rf w)
    (hlog : FunField.logDeriv g =
      FunField.ofK lam + ∑ a : Option (Fiber s i),
        (clearingZCoeff C i k a : FunField (⟨D.m i, D.algm i⟩ : RealAlg)) *
          (poleTerm (clearingPts D s i k a) - poleTerm (-clearingPts D s i k a))) :
    ∃ P Q : RealAlg[X],
      Q * (2 * (derivative v * w - v * derivative w) * cubicPoly ⟨D.m i, D.algm i⟩ +
        v * w * derivative (cubicPoly ⟨D.m i, D.algm i⟩)) = P * u * w ∧
      Q * (2 * (derivative u * w - u * derivative w)) = P * v * w ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (Q.map RealAlg.subtype).eval (D.m i * x) ≠ 0) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        ((P.map RealAlg.subtype).eval (D.m i * x) /
          (Q.map RealAlg.subtype).eval (D.m i * x)) * omega (D.m i) x =
        realLogRHS s C i k (lam : ℝ) x) := by
  let m := D.m i
  have hm := D.hm i
  let mK : RealAlg := ⟨m, D.algm i⟩
  let tK (j : J i) : RealAlg := ⟨D.t i j, D.algt i j⟩
  let yK (j : J i) : RealAlg := ⟨Forms.y m (D.t i j), sample_y_alg D i j⟩
  let xPK (j : J i) : RealAlg := 1 / tK j
  let yPK (j : J i) : RealAlg := -yK j / tK j ^ 2
  let α := Option (Fiber s i)
  let xCoord : α → RealAlg
    | none => xPK k
    | some b => xPK b
  let yCoord : α → RealAlg
    | none => yPK k
    | some b => yPK b
  have hlog_re : (FunField.logDeriv g).re =
      rf (Polynomial.C lam) + ∑ a : α,
        rf (Polynomial.C ((clearingZCoeff C i k a : RealAlg) * (2 * yCoord a))) /
          rf (Polynomial.X - Polynomial.C (xCoord a)) := by
    have hre_sum : ∀ (t : Finset α),
        (∑ a ∈ t, (clearingZCoeff C i k a : FunField mK) *
            (poleTerm (clearingPts D s i k a) - poleTerm (-clearingPts D s i k a))).re =
          ∑ a ∈ t, rf (Polynomial.C ((clearingZCoeff C i k a : RealAlg) * (2 * yCoord a))) /
            rf (Polynomial.X - Polynomial.C (xCoord a)) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, FunField.add_re, ih]
        congr 1
        have hz : (clearingZCoeff C i k a : FunField mK) =
            FunField.ofK (clearingZCoeff C i k a : RealAlg) :=
          (map_intCast (FunField.ofKHom (m := mK)) (clearingZCoeff C i k a)).symm
        cases a with
        | none =>
          simp only [clearingPts, xCoord, yCoord, polePointK]
          rw [poleTerm_sub_neg _, hz]
          simp only [FunField.mul_re, FunField.ofK, FunField.ofRF, mul_zero, zero_mul, add_zero,
            ← mul_div_assoc, ← map_mul]
          congr 3
          simp only [yPK, yK, tK]
          ring
        | some b =>
          simp only [clearingPts, xCoord, yCoord, polePointK]
          rw [poleTerm_sub_neg _, hz]
          simp only [FunField.mul_re, FunField.ofK, FunField.ofRF, mul_zero, zero_mul, add_zero,
            ← mul_div_assoc, ← map_mul]
          congr 3
          simp only [yPK, yK, tK]
          ring
    rw [hlog, FunField.add_re, hre_sum Finset.univ]
    rfl
  let Q : RealAlg[X] := ∏ a : α, (Polynomial.X - Polynomial.C (xCoord a))
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => X_sub_C_ne_zero (xCoord a)
  let P : RealAlg[X] :=
    Polynomial.C lam * Q + ∑ a : α,
      Polynomial.C ((clearingZCoeff C i k a : RealAlg) * (2 * yCoord a)) *
        ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (xCoord b))
  have hR_eq : (FunField.logDeriv g).re = rf P / rf Q := by
    rw [hlog_re]
    have hQ0 : rf Q ≠ 0 := rf_ne_zero hQ_ne
    have hlin0 (a : α) : rf (Polynomial.X - Polynomial.C (xCoord a)) ≠ 0 :=
      rf_ne_zero (X_sub_C_ne_zero (xCoord a))
    rw [eq_div_iff hQ0, add_mul, Finset.sum_mul]
    have h1 : rf (Polynomial.C lam) * rf Q = rf (Polynomial.C lam * Q) := (rf_mul _ _).symm
    have h2 : ∑ a : α,
        rf (Polynomial.C ((clearingZCoeff C i k a : RealAlg) * (2 * yCoord a))) /
          rf (Polynomial.X - Polynomial.C (xCoord a)) * rf Q =
        ∑ a : α, rf (Polynomial.C ((clearingZCoeff C i k a : RealAlg) * (2 * yCoord a)) *
          ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (xCoord b))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfacQ : Q = (Polynomial.X - Polynomial.C (xCoord a)) *
          ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (xCoord b)) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)).symm
      rw [hfacQ, rf_mul, div_mul_eq_mul_div, mul_div_assoc,
        mul_div_cancel_left₀ _ (hlin0 a), ← rf_mul]
    rw [h1, h2, ← map_sum, ← rf_add]
  have hlog_im0 : (FunField.logDeriv g).im = 0 := by
    have hD_norm : FunField.Dω (g * g.conj) = 0 := by rw [hnorm, FunField.Dω_ofK]
    have hconj_ne : g.conj ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hnorm
      have := congrArg FunField.re hnorm
      change 0 = rf (Polynomial.C c₀) at this
      exact hc₀ (Polynomial.C_eq_zero.mp
        (IsFractionRing.injective _ _ (this.symm.trans (map_zero _).symm)))
    have hld0 : FunField.logDeriv (g * g.conj) = 0 := by
      unfold FunField.logDeriv; rw [hD_norm, zero_div]
    rw [FunField.logDeriv_mul hg0 hconj_ne, FunField.logDeriv_conj] at hld0
    have him_eq : (FunField.logDeriv g).im + (FunField.logDeriv g).im = 0 := by
      have := congrArg FunField.im hld0
      simpa [FunField.conj] using this
    have h2 : (2 : RatFunc RealAlg) * (FunField.logDeriv g).im = 0 := by
      rw [two_mul]; exact him_eq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hDg : FunField.Dω g = FunField.logDeriv g * g := by
    unfold FunField.logDeriv; exact (div_mul_cancel₀ _ hg0).symm
  have hpoly_re : Q * (2 * (derivative v * w - v * derivative w) * cubicPoly mK +
      v * w * derivative (cubicPoly mK)) = P * u * w := by
    have h := congrArg FunField.re hDg
    simp only [FunField.Dω, FunField.mul_re, hre_g, him_g, hR_eq, hlog_im0,
      zero_mul, add_zero] at h
    rw [ratDeriv_div hw_ne] at h
    have hw0 : rf w ≠ 0 := rf_ne_zero hw_ne
    have hQ0 : rf Q ≠ 0 := rf_ne_zero hQ_ne
    apply IsFractionRing.injective RealAlg[X] (RatFunc RealAlg)
    have hcl := congrArg (· * (rf Q * rf (w ^ 2))) h
    have hL : (2 * (rf (derivative v * w - v * derivative w) / rf (w ^ 2)) * cubicRF mK +
        rf v / rf w * rf (derivative (cubicPoly mK))) * (rf Q * rf (w ^ 2)) =
        rf (Q * (2 * (derivative v * w - v * derivative w) * cubicPoly mK +
          v * w * derivative (cubicPoly mK))) := by
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
      field_simp [hw0]
    have hR : rf P / rf Q * (rf u / rf w) * (rf Q * rf (w ^ 2)) = rf (P * u * w) := by
      simp only [map_mul, map_pow]
      field_simp [hw0, hQ0]
    rw [hL, hR] at hcl
    exact hcl
  have hpoly_im : Q * (2 * (derivative u * w - u * derivative w)) = P * v * w := by
    have h := congrArg FunField.im hDg
    simp only [FunField.Dω, FunField.mul_im, hre_g, him_g, hR_eq, hlog_im0,
      zero_mul, add_zero] at h
    rw [ratDeriv_div hw_ne] at h
    have hw0 : rf w ≠ 0 := rf_ne_zero hw_ne
    have hQ0 : rf Q ≠ 0 := rf_ne_zero hQ_ne
    apply IsFractionRing.injective RealAlg[X] (RatFunc RealAlg)
    have hcl := congrArg (· * (rf Q * rf (w ^ 2))) h
    have hL : 2 * (rf (derivative u * w - u * derivative w) / rf (w ^ 2)) *
        (rf Q * rf (w ^ 2)) =
        rf (Q * (2 * (derivative u * w - u * derivative w))) := by
      simp only [map_mul, map_sub, map_pow, map_ofNat]
      field_simp [hw0]
    have hR : rf P / rf Q * (rf v / rf w) * (rf Q * rf (w ^ 2)) = rf (P * v * w) := by
      simp only [map_mul, map_pow]
      field_simp [hw0, hQ0]
    rw [hL, hR] at hcl
    exact hcl
  have hQ_eval_ne : ∀ x ∈ Icc (0 : ℝ) 1, (Q.map RealAlg.subtype).eval (m * x) ≠ 0 := by
    intro x hx
    have hQR : Q.map RealAlg.subtype =
        ∏ a : α, (Polynomial.X - Polynomial.C ((xCoord a : RealAlg) : ℝ)) := by
      simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    rw [hQR, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hmx_lt1 : m * x < 1 := by nlinarith [hm.1, hm.2, hx.1, hx.2]
    have hxa_gt1 : 1 < ((xCoord a : RealAlg) : ℝ) := by
      cases a with
      | none =>
        change 1 < 1 / D.t i k
        exact (one_lt_div (D.ht i k).1).mpr (D.ht i k).2
      | some b =>
        change 1 < 1 / D.t i b
        exact (one_lt_div (D.ht i b).1).mpr (D.ht i b).2
    linarith
  have hPQ_eq_rhs : ∀ x ∈ Ioo (0 : ℝ) 1,
      ((P.map RealAlg.subtype).eval (m * x) /
        (Q.map RealAlg.subtype).eval (m * x)) * omega m x =
      realLogRHS s C i k (lam : ℝ) x := by
    intro x hx
    have hQne : (Q.map RealAlg.subtype).eval (m * x) ≠ 0 := hQ_eval_ne x (Ioo_subset_Icc_self hx)
    have hQR_eq : (Q.map RealAlg.subtype).eval (m * x) =
        ∏ a : α, (m * x - ((xCoord a : RealAlg) : ℝ)) := by
      simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rfl
    have hPR_eq : (P.map RealAlg.subtype).eval (m * x) =
        (lam : ℝ) * (Q.map RealAlg.subtype).eval (m * x) + ∑ a : α,
          ((clearingZCoeff C i k a : ℝ) * (2 * ((yCoord a : RealAlg) : ℝ))) *
            ∏ b ∈ Finset.univ.erase a, (m * x - ((xCoord b : RealAlg) : ℝ)) := by
      change Polynomial.evalRingHom (m * x) (P.map RealAlg.subtype) = _
      simp only [P, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum,
        Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        map_add, map_mul, map_sum, map_prod, map_sub,
        Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C]
      rfl
    have hdiv : (P.map RealAlg.subtype).eval (m * x) / (Q.map RealAlg.subtype).eval (m * x) =
        (lam : ℝ) + ∑ a : α,
          ((clearingZCoeff C i k a : ℝ) * (2 * ((yCoord a : RealAlg) : ℝ))) /
            (m * x - ((xCoord a : RealAlg) : ℝ)) := by
      rw [hPR_eq, add_div, mul_div_cancel_right₀ _ hQne, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfac : (Q.map RealAlg.subtype).eval (m * x) =
          (m * x - ((xCoord a : RealAlg) : ℝ)) *
            ∏ b ∈ Finset.univ.erase a, (m * x - ((xCoord b : RealAlg) : ℝ)) := by
        rw [hQR_eq]
        exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)).symm
      have hprod_ne : ∏ b ∈ Finset.univ.erase a, (m * x - ((xCoord b : RealAlg) : ℝ)) ≠ 0 := by
        intro hz
        rw [hfac, hz, mul_zero] at hQne
        exact hQne rfl
      rw [hfac, mul_div_mul_right _ _ hprod_ne]
    rw [hdiv, add_mul, Finset.sum_mul, Fintype.sum_option]
    unfold realLogRHS
    have hnone : ((clearingZCoeff C i k none : ℝ) * (2 * ((yCoord none : RealAlg) : ℝ))) /
        (m * x - ((xCoord none : RealAlg) : ℝ)) * omega m x =
        ((C i k).N : ℝ) * xi m (D.t i k) x := by
      have h1 := pole_eval_eq_xi (m := m) (D.ht i k) (x := x)
      simp only [clearingZCoeff, xCoord, yCoord, xPK, yPK, tK, yK]
      change ((C i k).N : ℝ) * (2 * (-Forms.y m (D.t i k) / D.t i k ^ 2)) /
        (m * x - 1 / D.t i k) * omega m x = _
      rw [mul_div_assoc, mul_assoc, h1]
    have hsome (b : Fiber s i) :
        ((clearingZCoeff C i k (some b) : ℝ) * (2 * ((yCoord (some b) : RealAlg) : ℝ))) /
          (m * x - ((xCoord (some b) : RealAlg) : ℝ)) * omega m x =
        -((C i k).N : ℝ) * ((coord s i k b : ℝ) * xi m (D.t i b) x) := by
      have h1 := pole_eval_eq_xi (m := m) (D.ht i b) (x := x)
      have hcb : ((C i k).coeff b : ℝ) = ((C i k).N : ℝ) * (coord s i k b : ℝ) := by
        exact_mod_cast (C i k).integral b
      simp only [clearingZCoeff, xCoord, yCoord, xPK, yPK, tK, yK, Int.cast_neg]
      change (-(C i k).coeff b : ℝ) * (2 * (-Forms.y m (D.t i b) / D.t i b ^ 2)) /
        (m * x - 1 / D.t i b) * omega m x = _
      rw [mul_div_assoc, mul_assoc, h1, hcb]
      ring
    rw [hnone]
    simp only [hsome, ← Finset.mul_sum]
    ring
  exact ⟨P, Q, hpoly_re, hpoly_im, hQ_eval_ne, hPQ_eq_rhs⟩

/-- Lift the clearing relation in `RealPoints (D.m i)` back to `E_m(RealAlg)`. -/
theorem clearing_relation_K (C : ∀ i k, Clearing s i k) (i : I) (k : J i) :
    (2 : ℕ) • (∑ a : Option (Fiber s i),
      clearingZCoeff C i k a • clearingPts D s i k a) = 0 := by
  let mK : RealAlg := ⟨D.m i, D.algm i⟩
  apply embedRealPoints_injective mK
  rw [map_zero, map_nsmul, map_sum, Fintype.sum_option]
  have hnone : embedRealPoints mK (clearingZCoeff C i k none • clearingPts D s i k none) =
      (C i k).N • point D i k := by
    change embedRealPoints mK (((C i k).N : ℤ) • polePointK D i k) = _
    rw [natCast_zsmul, map_nsmul]
    exact congrArg ((C i k).N • ·) (embed_polePointK D i k)
  have hsome (b : Fiber s i) :
      embedRealPoints mK (clearingZCoeff C i k (some b) • clearingPts D s i k (some b)) =
      -((C i k).coeff b • point D i b) := by
    change embedRealPoints mK ((-(C i k).coeff b) • polePointK D i b) = _
    rw [neg_smul, map_neg, map_zsmul]
    exact congrArg (fun p => -((C i k).coeff b • p)) (embed_polePointK D i b)
  rw [hnone, Finset.sum_congr rfl (fun b _ => hsome b), Finset.sum_neg_distrib, ← sub_eq_add_neg]
  exact (C i k).relation

/-- Construct `ClearingPolyData` unconditionally from `Clearing s i k`. -/
theorem clearing_poly_data_exists (C : ∀ i k, Clearing s i k) (i : I) (k : J i) :
    Nonempty (ClearingPolyData C i k) := by
  have hmK0 : (⟨D.m i, D.algm i⟩ : RealAlg) ≠ 0 :=
    fun h => (D.hm i).1.ne' (congrArg Subtype.val h)
  have hmK1 : (⟨D.m i, D.algm i⟩ : RealAlg) ≠ 1 :=
    fun h => (D.hm i).2.ne (congrArg Subtype.val h)
  obtain ⟨g, lam, c₀, hg0, hc₀, hnorm, hlog⟩ :=
    antisymmetric_divisor_exists (K := RealAlg) (m := ⟨D.m i, D.algm i⟩)
      Finset.univ (clearingZCoeff C i k) (clearingPts D s i k)
      (by convert clearing_relation_K C i k)
  obtain ⟨u, v, w, hw_ne, hre_g, him_g, hcop, hnorm_poly, hw0_eval, hwm_eval, hu0_sq, hum_sq⟩ :=
    coprime_representation hmK0 hmK1 hnorm
  obtain ⟨P, Q, hpoly_re, hpoly_im, hQ_eval_ne, hPQ_eq_rhs⟩ :=
    clearing_PQ_step C i k g lam c₀ hg0 hc₀ hnorm u v w hw_ne hre_g him_g (by convert hlog)
  exact ⟨⟨lam, c₀, hc₀, u, v, w, P, Q, hw_ne, hcop, hnorm_poly, hw0_eval, hwm_eval,
    hu0_sq, hum_sq, hpoly_re, hpoly_im, hQ_eval_ne, hPQ_eq_rhs⟩⟩

/-- Real evaluation `gReal(x) = (u(mx) + v(mx) m y(m,x)) / w(mx)` for `ClearingPolyData`. -/
def ClearingPolyData.gReal {C : ∀ i k, Clearing s i k} {i : I} {k : J i}
    (d : ClearingPolyData C i k) (x : ℝ) : ℝ :=
  ((d.u.map RealAlg.subtype).eval (D.m i * x) +
    (d.v.map RealAlg.subtype).eval (D.m i * x) * (D.m i * Forms.y (D.m i) x)) /
    (d.w.map RealAlg.subtype).eval (D.m i * x)

/-- Normalization constant `C₀ = u(0) / w(0)` for `ClearingPolyData`. -/
def ClearingPolyData.C₀ {C : ∀ i k, Clearing s i k} {i : I} {k : J i}
    (d : ClearingPolyData C i k) : ℝ :=
  ((d.u.eval 0 / d.w.eval 0 : RealAlg) : ℝ)

/-- Integral exponential solution `F₀(x) = exp(∫_0^x realLogRHS)` for `ClearingPolyData`. -/
def ClearingPolyData.F₀ {C : ∀ i k, Clearing s i k} {i : I} {k : J i}
    (d : ClearingPolyData C i k) (x : ℝ) : ℝ :=
  Real.exp (∫ a in (0 : ℝ)..x, realLogRHS s C i k (d.lam : ℝ) a)

/-- `gReal` satisfies the exact ODE `gReal' = realLogRHS * gReal` wherever `w(m x) ≠ 0`. -/
theorem ClearingPolyData.gReal_hasDerivAt {C : ∀ i k, Clearing s i k} {i : I} {k : J i}
    (d : ClearingPolyData C i k) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hwx : (d.w.map RealAlg.subtype).eval (D.m i * x) ≠ 0) :
    HasDerivAt d.gReal (realLogRHS s C i k (d.lam : ℝ) x * d.gReal x) x := by
  let m := D.m i
  have hm := D.hm i
  let uR := d.u.map RealAlg.subtype
  let vR := d.v.map RealAlg.subtype
  let wR := d.w.map RealAlg.subtype
  let PR := d.P.map RealAlg.subtype
  let QR := d.Q.map RealAlg.subtype
  have hpos : 0 < poly m x := by
    unfold poly
    have h3 : 0 < 1 - m * x := by nlinarith [hm.1, hm.2, hx.1, hx.2]
    have h1 := hx.1
    have h2 := sub_pos.mpr hx.2
    positivity
  have hy0 : Forms.y m x ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hQne : QR.eval (m * x) ≠ 0 := d.hQ_eval_ne x (Ioo_subset_Icc_self hx)
  have hmx_deriv : HasDerivAt (fun a => m * a) m x := by
    simpa using (hasDerivAt_id x).const_mul m
  have hu_d : HasDerivAt (fun a => uR.eval (m * a)) ((derivative uR).eval (m * x) * m) x :=
    (Polynomial.hasDerivAt uR (m * x)).comp x hmx_deriv
  have hv_d : HasDerivAt (fun a => vR.eval (m * a)) ((derivative vR).eval (m * x) * m) x :=
    (Polynomial.hasDerivAt vR (m * x)).comp x hmx_deriv
  have hw_d : HasDerivAt (fun a => wR.eval (m * a)) ((derivative wR).eval (m * x) * m) x :=
    (Polynomial.hasDerivAt wR (m * x)).comp x hmx_deriv
  have hquot_d := (hu_d.add (hv_d.mul (hasDerivAt_mul_y hm hx))).div hw_d hwx
  change HasDerivAt (fun a => (uR.eval (m * a) + vR.eval (m * a) * (m * Forms.y m a)) /
    wR.eval (m * a)) _ x
  convert hquot_d using 1
  rw [← d.hPQ_eq_rhs x hx]
  have hmap_der (p : RealAlg[X]) : derivative (p.map RealAlg.subtype) =
      (derivative p).map RealAlg.subtype := Polynomial.derivative_map p RealAlg.subtype
  have hF_map : (cubicPoly (⟨D.m i, D.algm i⟩ : RealAlg)).map RealAlg.subtype = cubicPoly m := by
    simp [cubicPoly, m]
  have hre_R : QR.eval (m * x) *
      (2 * ((derivative uR).eval (m * x) * wR.eval (m * x) -
          uR.eval (m * x) * (derivative wR).eval (m * x))) =
      PR.eval (m * x) * vR.eval (m * x) * wR.eval (m * x) := by
    have h := congrArg (fun p => (p.map RealAlg.subtype).eval (m * x)) d.hpoly_im
    simpa only [uR, vR, wR, PR, QR, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_ofNat, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_ofNat,
      ← hmap_der] using h
  have him_R : QR.eval (m * x) *
      (2 * ((derivative vR).eval (m * x) * wR.eval (m * x) -
          vR.eval (m * x) * (derivative wR).eval (m * x)) * (cubicPoly m).eval (m * x) +
        vR.eval (m * x) * wR.eval (m * x) * (derivative (cubicPoly m)).eval (m * x)) =
      PR.eval (m * x) * uR.eval (m * x) * wR.eval (m * x) := by
    have h := congrArg (fun p => (p.map RealAlg.subtype).eval (m * x)) d.hpoly_re
    simpa only [uR, vR, wR, PR, QR, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_ofNat, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_ofNat, ← hmap_der, hF_map] using h
  have hF_sq : (cubicPoly m).eval (m * x) = (m * Forms.y m x) ^ 2 := by
    rw [mul_pow, Forms.y, Real.sq_sqrt hpos.le, cubicPoly_eval]
    unfold poly
    ring
  unfold ClearingPolyData.gReal omega
  simp only [Pi.add_apply, Pi.mul_apply]
  have h2y : 2 * Forms.y m x ≠ 0 := mul_ne_zero two_ne_zero hy0
  have hLHS_num : PR.eval (m * x) * (uR.eval (m * x) + vR.eval (m * x) * (m * Forms.y m x)) *
      wR.eval (m * x) =
      QR.eval (m * x) * (
        (2 * ((derivative vR).eval (m * x) * wR.eval (m * x) -
            vR.eval (m * x) * (derivative wR).eval (m * x)) * (m * Forms.y m x) ^ 2 +
          vR.eval (m * x) * wR.eval (m * x) * (derivative (cubicPoly m)).eval (m * x)) +
        (2 * ((derivative uR).eval (m * x) * wR.eval (m * x) -
            uR.eval (m * x) * (derivative wR).eval (m * x))) * (m * Forms.y m x)) := by
    rw [← hF_sq]
    linear_combination -him_R - (m * Forms.y m x) * hre_R
  change (PR.eval (m * x) / QR.eval (m * x)) * (1 / (2 * Forms.y m x)) *
      ((uR.eval (m * x) + vR.eval (m * x) * (m * Forms.y m x)) / wR.eval (m * x)) =
    (((derivative uR).eval (m * x) * m +
        ((derivative vR).eval (m * x) * m * (m * Forms.y m x) +
          vR.eval (m * x) * ((derivative (cubicPoly m)).eval (m * x) / (2 * Forms.y m x)))) *
        wR.eval (m * x) -
      (uR.eval (m * x) + vR.eval (m * x) * (m * Forms.y m x)) * ((derivative wR).eval (m * x) * m)) /
      wR.eval (m * x) ^ 2
  rw [show (PR.eval (m * x) / QR.eval (m * x)) * (1 / (2 * Forms.y m x)) *
      ((uR.eval (m * x) + vR.eval (m * x) * (m * Forms.y m x)) / wR.eval (m * x)) =
      (PR.eval (m * x) * (uR.eval (m * x) + vR.eval (m * x) * (m * Forms.y m x)) * wR.eval (m * x)) /
      (QR.eval (m * x) * (2 * Forms.y m x) * wR.eval (m * x) ^ 2) by
        field_simp [hQne, h2y, hwx]]
  rw [hLHS_num]
  field_simp [hQne, h2y, hwx]
  ring

/-- `w(m x)` has no zeros on `[0, 1]` and `gReal = C₀ * F₀` identically on `[0, 1]`. -/
theorem ClearingPolyData.gReal_eq_mul_F₀ {C : ∀ i k, Clearing s i k} {i : I} {k : J i}
    (d : ClearingPolyData C i k) :
    (∀ x ∈ Icc (0 : ℝ) 1, (d.w.map RealAlg.subtype).eval (D.m i * x) ≠ 0) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, d.gReal x = d.C₀ * d.F₀ x) := by
  let m := D.m i
  have hm := D.hm i
  let uR := d.u.map RealAlg.subtype
  let vR := d.v.map RealAlg.subtype
  let wR := d.w.map RealAlg.subtype
  have hC₀_sq : d.C₀ ^ 2 = (d.c₀ : ℝ) := by
    have hw0R : ((d.w.eval 0 : RealAlg) : ℝ) ≠ 0 := fun h => d.hw0_eval (Subtype.ext h)
    have hu0R : ((d.u.eval 0 : RealAlg) : ℝ) ^ 2 =
        (d.c₀ : ℝ) * ((d.w.eval 0 : RealAlg) : ℝ) ^ 2 := by
      exact_mod_cast congrArg Subtype.val d.hu0_sq
    change (((d.u.eval 0 : RealAlg) : ℝ) / ((d.w.eval 0 : RealAlg) : ℝ)) ^ 2 = (d.c₀ : ℝ)
    rw [div_pow, hu0R, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw0R)]
  have hC₀_ne : d.C₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hC₀_sq
    exact d.hc₀ (Subtype.ext hC₀_sq.symm)
  have hF₀_0 : d.F₀ 0 = 1 := by simp [ClearingPolyData.F₀]
  have hF₀_pos : ∀ x, 0 < d.F₀ x := fun x => Real.exp_pos _
  have hF₀_cont : ContinuousOn d.F₀ (Icc (0 : ℝ) 1) :=
    Real.continuous_exp.comp_continuousOn
      ((intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ))
        (realLogRHS_integrable C i k (d.lam : ℝ)) (by simp)).mono
        (by rw [uIcc_of_le zero_le_one]))
  have hF₀_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt d.F₀ (realLogRHS s C i k (d.lam : ℝ) x * d.F₀ x) x := by
    intro x hx
    have hint : IntervalIntegrable (realLogRHS s C i k (d.lam : ℝ)) volume 0 x :=
      (realLogRHS_integrable C i k (d.lam : ℝ)).mono_set
        (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2.le⟩))
    have hcont := realLogRHS_continuousAt C i k (d.lam : ℝ) hx
    have hmeas : Measurable (realLogRHS s C i k (d.lam : ℝ)) := by
      unfold realLogRHS xi third omega Forms.y poly
      fun_prop
    have hprim := intervalIntegral.integral_hasDerivAt_right hint
      hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont
    change HasDerivAt (fun t => Real.exp (∫ a in (0 : ℝ)..t, realLogRHS s C i k (d.lam : ℝ) a)) _ x
    simpa [ClearingPolyData.F₀, mul_comm] using hprim.exp
  have hgReal_0 : d.gReal 0 = d.C₀ := by
    unfold ClearingPolyData.gReal ClearingPolyData.C₀
    have hy0 : Forms.y m 0 = 0 := by simp [Forms.y, poly]
    rw [mul_zero, hy0, mul_zero, mul_zero, add_zero]
    have hu0 : uR.eval 0 = ((d.u.eval 0 : RealAlg) : ℝ) := by simp [uR]
    have hw0 : wR.eval 0 = ((d.w.eval 0 : RealAlg) : ℝ) := by simp [wR]
    rw [hu0, hw0]
    rfl
  have hnorm_R : ∀ x ∈ Icc (0 : ℝ) 1,
      uR.eval (m * x) ^ 2 - vR.eval (m * x) ^ 2 * (m * Forms.y m x) ^ 2 =
        (d.c₀ : ℝ) * wR.eval (m * x) ^ 2 := by
    intro x hx
    have hnn : 0 ≤ poly m x := by
      unfold poly
      have h3 : 0 ≤ 1 - m * x := by nlinarith [hm.1, hm.2, hx.1, hx.2]
      exact mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) h3
    have hF_sq : (cubicPoly m).eval (m * x) = (m * Forms.y m x) ^ 2 := by
      rw [mul_pow, Forms.y, Real.sq_sqrt hnn, cubicPoly_eval]
      unfold poly
      ring
    have h := congrArg (fun p => (p.map RealAlg.subtype).eval (m * x)) d.hnorm_poly
    have hF_map : (cubicPoly (⟨D.m i, D.algm i⟩ : RealAlg)).map RealAlg.subtype = cubicPoly m := by
      simp [cubicPoly, m]
    rw [← hF_sq]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, hF_map] at h
    exact h
  have hwR_ne_zero : wR ≠ 0 := by
    intro h0
    exact d.hw_ne ((Polynomial.map_eq_zero_iff (f := RealAlg.subtype) Subtype.val_injective).mp h0)
  have hw_no_roots : ∀ x ∈ Ioo (0 : ℝ) 1, wR.eval (m * x) ≠ 0 := by
    by_contra hbad
    push Not at hbad
    let Z : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | wR.eval (m * x) = 0}
    have hZ_fin : Z.Finite := by
      have hsub : Z ⊆ (fun r => r / m) '' (wR.roots.toFinset : Set ℝ) := by
        rintro x ⟨_, hwx⟩
        refine ⟨m * x, ?_, mul_div_cancel_left₀ x hm.1.ne'⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hwR_ne_zero,
          Polynomial.IsRoot.def]
        exact hwx
      exact ((wR.roots.toFinset.finite_toSet).image _).subset hsub
    let r := hZ_fin.toFinset.min' (hZ_fin.toFinset_nonempty.mpr hbad)
    have hr_mem : r ∈ Z := (hZ_fin.mem_toFinset).mp (Finset.min'_mem _ _)
    have hr_Ioo : r ∈ Ioo (0 : ℝ) 1 := hr_mem.1
    have hwr : wR.eval (m * r) = 0 := hr_mem.2
    have hno_before : ∀ x ∈ Ico (0 : ℝ) r, wR.eval (m * x) ≠ 0 := by
      intro x hx hwx
      rcases hx.1.eq_or_lt with rfl | hxpos
      · rw [mul_zero] at hwx
        have hw0 : wR.eval 0 = ((d.w.eval 0 : RealAlg) : ℝ) := by simp [wR]
        rw [hw0] at hwx
        exact d.hw0_eval (Subtype.ext hwx)
      · have hxZ : x ∈ hZ_fin.toFinset :=
          hZ_fin.mem_toFinset.mpr ⟨⟨hxpos, hx.2.trans hr_Ioo.2⟩, hwx⟩
        linarith [Finset.min'_le _ _ hxZ, hx.2]
    have hconst : ∀ x ∈ Ico (0 : ℝ) r, d.gReal x = d.C₀ * d.F₀ x := by
      have hq_cont : ContinuousOn (fun x => d.gReal x / d.F₀ x) (Ico (0 : ℝ) r) := by
        apply ContinuousOn.div
        · apply ContinuousOn.div
          · exact ((uR.continuous.comp (continuous_const.mul continuous_id)).continuousOn).add
              (((vR.continuous.comp (continuous_const.mul continuous_id)).continuousOn).mul
                (continuousOn_mul_y.mono (fun x hx => ⟨hx.1, hx.2.le.trans hr_Ioo.2.le⟩)))
          · exact (wR.continuous.comp (continuous_const.mul continuous_id)).continuousOn
          · exact hno_before
        · exact hF₀_cont.mono (fun x hx => ⟨hx.1, hx.2.le.trans hr_Ioo.2.le⟩)
        · exact fun x _ => (hF₀_pos x).ne'
      intro x hx
      have hsub : Icc (0 : ℝ) x ⊆ Ico (0 : ℝ) r := fun t ht => ⟨ht.1, ht.2.trans_lt hx.2⟩
      have heq := eq_of_hasDerivAt_zero hx.1 (hq_cont.mono hsub) (fun t ht => by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hx.2.trans hr_Ioo.2)⟩
        have hd := (d.gReal_hasDerivAt ht' (hno_before t ⟨ht.1.le, ht.2.trans hx.2⟩)).div
          (hF₀_deriv t ht') (hF₀_pos t).ne'
        convert hd using 1
        ring)
      rw [hgReal_0, hF₀_0, div_one] at heq
      exact (div_eq_iff (hF₀_pos x).ne').mp heq
    have hmem_nhds : Ico (0 : ℝ) r ∈ 𝓝[<] r := Ico_mem_nhdsLT hr_Ioo.1
    have hcont_my : Continuous (fun a : ℝ => m * Forms.y m a) := by
      unfold Forms.y poly; fun_prop
    have htend_num : Tendsto (fun x => uR.eval (m * x) + vR.eval (m * x) * (m * Forms.y m x))
        (𝓝[<] r) (𝓝 (uR.eval (m * r) + vR.eval (m * r) * (m * Forms.y m r))) :=
      ((uR.continuous.comp (continuous_const.mul continuous_id)).add
        ((vR.continuous.comp (continuous_const.mul continuous_id)).mul hcont_my)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have htend_conj : Tendsto (fun x => uR.eval (m * x) - vR.eval (m * x) * (m * Forms.y m x))
        (𝓝[<] r) (𝓝 (uR.eval (m * r) - vR.eval (m * r) * (m * Forms.y m r))) :=
      ((uR.continuous.comp (continuous_const.mul continuous_id)).sub
        ((vR.continuous.comp (continuous_const.mul continuous_id)).mul hcont_my)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have htend_w : Tendsto (fun x => wR.eval (m * x)) (𝓝[<] r) (𝓝 0) := by
      rw [← hwr]
      exact (wR.continuous.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have htend_F : Tendsto d.F₀ (𝓝[<] r) (𝓝 (d.F₀ r)) :=
      (hF₀_cont.continuousAt (Icc_mem_nhds hr_Ioo.1 hr_Ioo.2)).tendsto.mono_left nhdsWithin_le_nhds
    have hplus_zero : uR.eval (m * r) + vR.eval (m * r) * (m * Forms.y m r) = 0 := by
      have hev : (fun x => uR.eval (m * x) + vR.eval (m * x) * (m * Forms.y m x)) =ᶠ[𝓝[<] r]
          (fun x => (d.C₀ * d.F₀ x) * wR.eval (m * x)) := by
        filter_upwards [hmem_nhds] with x hx
        have hgx := hconst x hx
        unfold ClearingPolyData.gReal at hgx
        rw [← hgx, div_mul_cancel₀ _ (hno_before x hx)]
      exact tendsto_nhds_unique (htend_num.congr' hev)
        (by simpa using (htend_F.const_mul d.C₀).mul htend_w)
    have hminus_ne : uR.eval (m * r) - vR.eval (m * r) * (m * Forms.y m r) ≠ 0 := by
      intro hminus_zero
      have hur : uR.eval (m * r) = 0 := by linarith
      have hvr_y : vR.eval (m * r) * (m * Forms.y m r) = 0 := by linarith
      have hpos : 0 < poly m r := by
        unfold poly
        have h3 : 0 < 1 - m * r := by nlinarith [hm.1, hm.2, hr_Ioo.1, hr_Ioo.2]
        have h1 := hr_Ioo.1
        have h2 := sub_pos.mpr hr_Ioo.2
        positivity
      have hvr : vR.eval (m * r) = 0 :=
        (mul_eq_zero.mp hvr_y).resolve_right (mul_ne_zero hm.1.ne' (Real.sqrt_pos.mpr hpos).ne')
      exact no_common_real_root d.hcop (m * r) hur hvr hwr
    have hev2 : (fun x => (d.C₀ * d.F₀ x) * (uR.eval (m * x) - vR.eval (m * x) * (m * Forms.y m x)))
        =ᶠ[𝓝[<] r] (fun x => (d.c₀ : ℝ) * wR.eval (m * x)) := by
      filter_upwards [hmem_nhds] with x hx
      have hgx := hconst x hx
      have hwx := hno_before x hx
      have hnr := hnorm_R x ⟨hx.1, hx.2.le.trans hr_Ioo.2.le⟩
      rw [← hgx]
      change ((uR.eval (m * x) + vR.eval (m * x) * (m * Forms.y m x)) / wR.eval (m * x)) *
        (uR.eval (m * x) - vR.eval (m * x) * (m * Forms.y m x)) = (d.c₀ : ℝ) * wR.eval (m * x)
      field_simp [hwx]
      linear_combination hnr
    have hzero_prod := tendsto_nhds_unique
      (((htend_F.const_mul d.C₀).mul htend_conj).congr' hev2)
      (by simpa using htend_w.const_mul (d.c₀ : ℝ))
    exact mul_ne_zero (mul_ne_zero hC₀_ne (hF₀_pos r).ne') hminus_ne hzero_prod
  have hw_all : ∀ x ∈ Icc (0 : ℝ) 1, wR.eval (m * x) ≠ 0 := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hxpos
    · rw [mul_zero]
      have hw0 : wR.eval 0 = ((d.w.eval 0 : RealAlg) : ℝ) := by simp [wR]
      rw [hw0]
      exact fun h => d.hw0_eval (Subtype.ext h)
    · rcases hx.2.eq_or_lt with rfl | hxlt1
      · rw [mul_one]
        have hwm : wR.eval m = ((d.w.eval ⟨m, D.algm i⟩ : RealAlg) : ℝ) := by
          simpa [wR] using
            (Polynomial.eval_map_apply RealAlg.subtype (⟨m, D.algm i⟩ : RealAlg) (p := d.w))
        rw [hwm]
        exact fun h => d.hwm_eval (Subtype.ext h)
      · exact hw_no_roots x ⟨hxpos, hxlt1⟩
  refine ⟨hw_all, ?_⟩
  have hq_cont : ContinuousOn (fun x => d.gReal x / d.F₀ x) (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.div
    · apply ContinuousOn.div
      · exact ((uR.continuous.comp (continuous_const.mul continuous_id)).continuousOn).add
          (((vR.continuous.comp (continuous_const.mul continuous_id)).continuousOn).mul
            continuousOn_mul_y)
      · exact (wR.continuous.comp (continuous_const.mul continuous_id)).continuousOn
      · exact hw_all
    · exact hF₀_cont
    · exact fun x _ => (hF₀_pos x).ne'
  intro x hx
  have hsub : Icc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hx.2⟩
  have h1 := eq_of_hasDerivAt_zero hx.1 (hq_cont.mono hsub) (fun t ht => by
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hx.2⟩
    have hd := (d.gReal_hasDerivAt ht1 (hw_no_roots t ht1)).div
      (hF₀_deriv t ht1) (hF₀_pos t).ne'
    convert hd using 1
    ring)
  rw [hgReal_0, hF₀_0, div_one] at h1
  exact (div_eq_iff (hF₀_pos x).ne').mp h1

/-- Existence of the normalized positive principal function on `[0, 1]` for a single `(i, k)`,
constructed entirely from the clearing relation on `E_m(RealAlg)`. -/
theorem single_principal_exists (C : ∀ i k, Clearing s i k) (i : I) (k : J i) :
    ∃ (f : ℝ → ℝ) (corr : algebraicClosure ℚ ℂ),
      f 0 = 1 ∧
      f 1 = 1 ∧
      (∀ x ∈ Ico (0 : ℝ) 1, 0 < f x) ∧
      ContinuousOn f (Icc (0 : ℝ) 1) ∧
      (∀ j : J i, (f (D.t i j) : ℂ) ∈ algebraicClosure ℚ ℂ) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun a => (f a : ℂ))
          (logarithmic s i k (C i k).N corr x * (f x : ℂ)) x) := by
  obtain ⟨d⟩ := clearing_poly_data_exists C i k
  obtain ⟨_, hg_eq_F⟩ := d.gReal_eq_mul_F₀
  let m := D.m i
  let mK : RealAlg := ⟨m, D.algm i⟩
  have hC₀_sq : d.C₀ ^ 2 = (d.c₀ : ℝ) := by
    have hw0R : ((d.w.eval 0 : RealAlg) : ℝ) ≠ 0 := fun h => d.hw0_eval (Subtype.ext h)
    have hu0R : ((d.u.eval 0 : RealAlg) : ℝ) ^ 2 =
        (d.c₀ : ℝ) * ((d.w.eval 0 : RealAlg) : ℝ) ^ 2 := by
      exact_mod_cast congrArg Subtype.val d.hu0_sq
    change (((d.u.eval 0 : RealAlg) : ℝ) / ((d.w.eval 0 : RealAlg) : ℝ)) ^ 2 = (d.c₀ : ℝ)
    rw [div_pow, hu0R, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw0R)]
  have hC₀_ne : d.C₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hC₀_sq
    exact d.hc₀ (Subtype.ext hC₀_sq.symm)
  have hF₀_1 : d.F₀ 1 = 1 := by
    have hg1 : d.gReal 1 = d.C₀ * d.F₀ 1 := hg_eq_F 1 (by simp)
    have hg1_sq : d.gReal 1 ^ 2 = (d.c₀ : ℝ) := by
      unfold ClearingPolyData.gReal
      have hy1 : Forms.y m 1 = 0 := by simp [Forms.y, poly]
      rw [mul_one, hy1, mul_zero, mul_zero, add_zero]
      have hum : (d.u.map RealAlg.subtype).eval m = ((d.u.eval mK : RealAlg) : ℝ) := by
        simpa [mK] using (Polynomial.eval_map_apply RealAlg.subtype mK (p := d.u))
      have hwm : (d.w.map RealAlg.subtype).eval m = ((d.w.eval mK : RealAlg) : ℝ) := by
        simpa [mK] using (Polynomial.eval_map_apply RealAlg.subtype mK (p := d.w))
      have hwm_ne : ((d.w.eval mK : RealAlg) : ℝ) ≠ 0 := fun h => d.hwm_eval (Subtype.ext h)
      have humR : ((d.u.eval mK : RealAlg) : ℝ) ^ 2 =
          (d.c₀ : ℝ) * ((d.w.eval mK : RealAlg) : ℝ) ^ 2 := by
        exact_mod_cast congrArg Subtype.val d.hum_sq
      rw [hum, hwm, div_pow, humR, mul_div_cancel_right₀ _ (pow_ne_zero 2 hwm_ne)]
    have hsq1 : d.F₀ 1 ^ 2 = 1 := by
      have h1 : d.C₀ ^ 2 * d.F₀ 1 ^ 2 = d.C₀ ^ 2 * 1 := by
        rw [← mul_pow, ← hg1, hg1_sq, hC₀_sq, mul_one]
      exact mul_left_cancel₀ (pow_ne_zero 2 hC₀_ne) h1
    rcases sq_eq_one_iff.mp hsq1 with h | h
    · exact h
    · exfalso
      have hpos1 : 0 < d.F₀ 1 := Real.exp_pos _
      linarith
  have hF₀_alg : ∀ j : J i, (d.F₀ (D.t i j) : ℂ) ∈ algebraicClosure ℚ ℂ := by
    intro j
    have hgj := hg_eq_F (D.t i j) (Ioo_subset_Icc_self (D.ht i j))
    have hF_eq : d.F₀ (D.t i j) = d.gReal (D.t i j) / d.C₀ :=
      (eq_div_iff hC₀_ne).mpr (by linarith)
    rw [hF_eq]
    unfold ClearingPolyData.gReal
    push_cast
    let tK : RealAlg := ⟨D.t i j, D.algt i j⟩
    have hu_alg := RealAlg.eval_map_mem d.u (mK * tK)
    have hv_alg := RealAlg.eval_map_mem d.v (mK * tK)
    have hw_alg := RealAlg.eval_map_mem d.w (mK * tK)
    have hC₀_alg : (d.C₀ : ℂ) ∈ algebraicClosure ℚ ℂ := (d.u.eval 0 / d.w.eval 0).property
    exact (algebraicClosure ℚ ℂ).div_mem
      ((algebraicClosure ℚ ℂ).div_mem
        ((algebraicClosure ℚ ℂ).add_mem hu_alg
          ((algebraicClosure ℚ ℂ).mul_mem hv_alg
            ((algebraicClosure ℚ ℂ).mul_mem (D.algm i) (sample_y_alg D i j))))
        hw_alg)
      hC₀_alg
  let corr : algebraicClosure ℚ ℂ := ⟨-((d.lam : ℝ) : ℂ), (algebraicClosure ℚ ℂ).neg_mem d.lam.property⟩
  refine ⟨d.F₀, corr, by simp [ClearingPolyData.F₀], hF₀_1, fun x _ => Real.exp_pos _,
    Real.continuous_exp.comp_continuousOn
      ((intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ))
        (realLogRHS_integrable C i k (d.lam : ℝ)) (by simp)).mono
        (by rw [uIcc_of_le zero_le_one])),
    hF₀_alg, ?_⟩
  intro x hx
  have hint : IntervalIntegrable (realLogRHS s C i k (d.lam : ℝ)) volume 0 x :=
    (realLogRHS_integrable C i k (d.lam : ℝ)).mono_set
      (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2.le⟩))
  have hcont := realLogRHS_continuousAt C i k (d.lam : ℝ) hx
  have hmeas : Measurable (realLogRHS s C i k (d.lam : ℝ)) := by
    unfold realLogRHS xi third omega Forms.y poly
    fun_prop
  have hprim := intervalIntegral.integral_hasDerivAt_right hint
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont
  have hd_real : HasDerivAt d.F₀ (realLogRHS s C i k (d.lam : ℝ) x * d.F₀ x) x := by
    change HasDerivAt (fun t => Real.exp (∫ a in (0 : ℝ)..t, realLogRHS s C i k (d.lam : ℝ) a)) _ x
    simpa [ClearingPolyData.F₀, mul_comm] using hprim.exp
  have hd := hd_real.ofReal_comp
  convert hd using 1
  rw [Complex.ofReal_mul, realLogRHS_cast C i k (d.lam : ℝ) x]

/-- Unconditionally constructed `Principal` data from any clearing `C` on the Legendre curves. -/
def constructedPrincipal (C : ∀ i k, Clearing s i k) : Principal C where
  f i k := (single_principal_exists C i k).choose
  initial i k := (single_principal_exists C i k).choose_spec.choose_spec.1
  positive i k := (single_principal_exists C i k).choose_spec.choose_spec.2.2.1
  continuous i k :=
    (single_principal_exists C i k).choose_spec.choose_spec.2.2.2.1.mono Ico_subset_Icc_self
  algebraic i j k := (single_principal_exists C i k).choose_spec.choose_spec.2.2.2.2.1 j
  corr i k := (single_principal_exists C i k).choose_spec.choose
  deriv i k := (single_principal_exists C i k).choose_spec.choose_spec.2.2.2.2.2

/-- The constructed principal functions extend continuously to `[0, 1]` and equal `1` at `1`. -/
theorem constructedPrincipal_closed (C : ∀ i k, Clearing s i k) :
    (constructedPrincipal C).Closed where
  continuous i k := (single_principal_exists C i k).choose_spec.choose_spec.2.2.2.1
  terminal i k := (single_principal_exists C i k).choose_spec.choose_spec.2.1

/-- Canonical `Differential s` constructed unconditionally from `clearings s`. -/
def canonicalDifferential (s : D.Selection) : Differential s :=
  (constructedPrincipal (clearings s)).differential

/-- Unconditional proof of eq. (8.11) on the Legendre oval without any external principal-divisor
input. -/
theorem exact_twice_constructed (s : D.Selection) (i : I) (j k : J i) :
    let hf := constructedPrincipal_closed (clearings s)
    T D ⟨i, j, k⟩ = quad s ⟨i, j, k⟩ + (canonicalDifferential s).total ⟨i, j, k⟩ -
      (hf.q i k : ℂ) * (E (D.m i) : ℂ) * first D i j -
      (hf.q i j : ℂ) * (E (D.m i) : ℂ) * first D i k +
      (hf.q i j : ℂ) * (hf.q i k : ℂ) * (E (D.m i) : ℂ) * (K (D.m i) : ℂ) :=
  (constructedPrincipal_closed (clearings s)).exact_twice i j k

/-- Unconditional symmetry of the constructed logarithmic readings on the positive oval. -/
theorem symmetric_constructed (s : D.Selection) (i : I) (j k : J i) :
    (canonicalDifferential s).total ⟨i, j, k⟩ = (canonicalDifferential s).total ⟨i, k, j⟩ :=
  (constructedPrincipal_closed (clearings s)).symmetric i j k

end Construction

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
