module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdData
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # OddZeta.V3.LegendreFunctionField · v3.0.8-a

Explicit algebraic function field `K(E_m) = K(X)[Y] / (Y² - X(X-1)(X-m))`,
its conjugation, norm, and algebraic logarithmic derivative relative to `dX/(2Y)`.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Polynomial
open scoped Classical

/-- The subfield of real numbers that are algebraic over `ℚ`. -/
def RealAlg : Subfield ℝ :=
  (algebraicClosure ℚ ℂ).toSubfield.comap Complex.ofRealHom

/-- Coercion from `RealAlg` to `ℂ` lands in `algebraicClosure ℚ ℂ`. -/
theorem RealAlg.mem_alg (a : RealAlg) : ((a : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ :=
  a.property

/-- Construct a `RealAlg` element from a real number algebraic in `ℂ`. -/
def RealAlg.mk' (r : ℝ) (hr : (r : ℂ) ∈ algebraicClosure ℚ ℂ) : RealAlg :=
  ⟨r, hr⟩

/-- The positive square root of a nonnegative real algebraic number is real algebraic. -/
theorem RealAlg.sqrt_mem {r : ℝ} (hr : 0 ≤ r) (ha : (r : ℂ) ∈ algebraicClosure ℚ ℂ) :
    ((Real.sqrt r : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ := by
  have hsq : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr]
  exact mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (n := 2) (by decide)
      (by rw [hsq]; exact mem_algebraicClosure_iff.mp ha))

section RatDeriv

variable {K : Type*} [Field K]

/-- Embedding of `K[X]` into `RatFunc K`. -/
abbrev rf (p : K[X]) : RatFunc K := algebraMap K[X] (RatFunc K) p

/-- `rf` preserves zero. -/
theorem rf_zero : rf (0 : K[X]) = 0 := map_zero _

/-- `rf` preserves one. -/
theorem rf_one : rf (1 : K[X]) = 1 := map_one _

/-- `rf` preserves addition. -/
theorem rf_add (p q : K[X]) : rf (p + q) = rf p + rf q := map_add _ p q

/-- `rf` preserves multiplication. -/
theorem rf_mul (p q : K[X]) : rf (p * q) = rf p * rf q := map_mul _ p q

/-- A nonzero polynomial has a nonzero image in `RatFunc K`. -/
theorem rf_ne_zero {p : K[X]} (hp : p ≠ 0) : rf p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hp

/-- Derivative on rational functions `RatFunc K`, defined via canonical numerator and denominator. -/
def ratDeriv (x : RatFunc K) : RatFunc K :=
  rf (derivative x.num * x.denom - x.num * derivative x.denom) / rf (x.denom ^ 2)

/-- Quotient rule characterizing `ratDeriv` on any fraction `p / q` with `q ≠ 0`. -/
theorem ratDeriv_div {p q : K[X]} (hq : q ≠ 0) :
    ratDeriv (rf p / rf q) = rf (derivative p * q - p * derivative q) / rf (q ^ 2) := by
  set x := rf p / rf q with hx
  have hd : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have hq0 : rf q ≠ 0 := rf_ne_zero hq
  have hd0 : rf x.denom ≠ 0 := rf_ne_zero hd
  have hrel_rf : rf x.num / rf x.denom = rf p / rf q := by
    rw [RatFunc.num_div_denom, hx]
  have hrel : x.num * q = p * x.denom := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hd0 hq0).mp hrel_rf
  have hder : derivative x.num * q + x.num * derivative q =
      derivative p * x.denom + p * derivative x.denom := by
    have h := congrArg derivative hrel
    simpa [derivative_mul] using h
  have hpoly : (derivative x.num * x.denom - x.num * derivative x.denom) * q ^ 2 =
      (derivative p * q - p * derivative q) * x.denom ^ 2 := by
    have h1 : (derivative x.num * q + x.num * derivative q) * (q * x.denom) =
        (derivative p * x.denom + p * derivative x.denom) * (q * x.denom) :=
      congrArg (· * (q * x.denom)) hder
    linear_combination h1 - (derivative q * x.denom + derivative x.denom * q) * hrel
  unfold ratDeriv
  rw [div_eq_div_iff (rf_ne_zero (pow_ne_zero 2 hd)) (rf_ne_zero (pow_ne_zero 2 hq))]
  rw [← map_mul, ← map_mul, hpoly]

/-- Derivative of a polynomial viewed as a rational function. -/
theorem ratDeriv_rf (p : K[X]) : ratDeriv (rf p) = rf (derivative p) := by
  have h := ratDeriv_div (p := p) (q := (1 : K[X])) one_ne_zero
  simp only [map_one, div_one, derivative_one, mul_zero, sub_zero, mul_one, one_pow] at h
  exact h

/-- Derivative of a constant rational function is zero. -/
theorem ratDeriv_C (c : K) : ratDeriv (rf (Polynomial.C c)) = 0 := by
  rw [ratDeriv_rf, derivative_C, rf_zero]

/-- Derivative of zero is zero. -/
theorem ratDeriv_zero : ratDeriv (0 : RatFunc K) = 0 := by
  have h := ratDeriv_C (K := K) 0
  rwa [map_zero, rf_zero] at h

/-- Derivative of one is zero. -/
theorem ratDeriv_one : ratDeriv (1 : RatFunc K) = 0 := by
  have h := ratDeriv_C (K := K) 1
  rwa [map_one, rf_one] at h

/-- Derivative of the indeterminate `X` is `1`. -/
theorem ratDeriv_X : ratDeriv (rf (Polynomial.X : K[X])) = 1 := by
  rw [ratDeriv_rf, derivative_X, rf_one]

/-- Additivity of `ratDeriv`. -/
theorem ratDeriv_add (x y : RatFunc K) : ratDeriv (x + y) = ratDeriv x + ratDeriv y := by
  have hx := (RatFunc.num_div_denom x).symm
  have hy := (RatFunc.num_div_denom y).symm
  have hdx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have hdy : y.denom ≠ 0 := RatFunc.denom_ne_zero y
  have hdx0 : rf x.denom ≠ 0 := rf_ne_zero hdx
  have hdy0 : rf y.denom ≠ 0 := rf_ne_zero hdy
  have hsum : x + y = rf (x.num * y.denom + y.num * x.denom) / rf (x.denom * y.denom) := by
    conv_lhs => rw [hx, hy]
    rw [div_add_div _ _ hdx0 hdy0, rf_add, rf_mul, rf_mul, rf_mul, mul_comm (rf x.denom)]
  rw [hsum, ratDeriv_div (mul_ne_zero hdx hdy)]
  conv_rhs => rw [hx, hy, ratDeriv_div hdx, ratDeriv_div hdy]
  rw [div_add_div _ _ (rf_ne_zero (pow_ne_zero 2 hdx)) (rf_ne_zero (pow_ne_zero 2 hdy))]
  rw [div_eq_div_iff (rf_ne_zero (pow_ne_zero 2 (mul_ne_zero hdx hdy)))
    (mul_ne_zero (rf_ne_zero (pow_ne_zero 2 hdx)) (rf_ne_zero (pow_ne_zero 2 hdy)))]
  simp only [← map_mul, ← map_add]
  congr 1
  simp only [derivative_add, derivative_mul]
  ring

/-- Negation rule for `ratDeriv`. -/
theorem ratDeriv_neg (x : RatFunc K) : ratDeriv (-x) = -ratDeriv x := by
  have h := ratDeriv_add x (-x)
  rw [add_neg_cancel, ratDeriv_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Subtraction rule for `ratDeriv`. -/
theorem ratDeriv_sub (x y : RatFunc K) : ratDeriv (x - y) = ratDeriv x - ratDeriv y := by
  rw [sub_eq_add_neg, ratDeriv_add, ratDeriv_neg, ← sub_eq_add_neg]

/-- Product rule (Leibniz rule) for `ratDeriv`. -/
theorem ratDeriv_mul (x y : RatFunc K) :
    ratDeriv (x * y) = ratDeriv x * y + x * ratDeriv y := by
  have hx := (RatFunc.num_div_denom x).symm
  have hy := (RatFunc.num_div_denom y).symm
  have hdx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have hdy : y.denom ≠ 0 := RatFunc.denom_ne_zero y
  have hdx0 : rf x.denom ≠ 0 := rf_ne_zero hdx
  have hdy0 : rf y.denom ≠ 0 := rf_ne_zero hdy
  have hprod : x * y = rf (x.num * y.num) / rf (x.denom * y.denom) := by
    conv_lhs => rw [hx, hy]
    rw [div_mul_div_comm, rf_mul, rf_mul]
  rw [hprod, ratDeriv_div (mul_ne_zero hdx hdy)]
  conv_rhs => rw [hx, hy, ratDeriv_div hdx, ratDeriv_div hdy]
  rw [div_mul_div_comm, div_mul_div_comm]
  rw [div_add_div _ _
    (mul_ne_zero (rf_ne_zero (pow_ne_zero 2 hdx)) hdy0)
    (mul_ne_zero hdx0 (rf_ne_zero (pow_ne_zero 2 hdy)))]
  rw [div_eq_div_iff
    (rf_ne_zero (pow_ne_zero 2 (mul_ne_zero hdx hdy)))
    (mul_ne_zero (mul_ne_zero (rf_ne_zero (pow_ne_zero 2 hdx)) hdy0)
      (mul_ne_zero hdx0 (rf_ne_zero (pow_ne_zero 2 hdy))))]
  simp only [← map_mul, ← map_add]
  congr 1
  simp only [derivative_mul]
  ring

/-- Scalar multiplication rule for `ratDeriv`. -/
theorem ratDeriv_C_mul (c : K) (x : RatFunc K) :
    ratDeriv (rf (Polynomial.C c) * x) = rf (Polynomial.C c) * ratDeriv x := by
  rw [ratDeriv_mul, ratDeriv_C, zero_mul, zero_add]

/-- Square rule for `ratDeriv`. -/
theorem ratDeriv_sq (x : RatFunc K) : ratDeriv (x ^ 2) = 2 * x * ratDeriv x := by
  rw [sq, ratDeriv_mul]
  ring

/-- In characteristic zero, a polynomial with zero derivative is constant. -/
theorem polynomial_eq_C_of_derivative_eq_zero [CharZero K] {p : K[X]} (hp : derivative p = 0) :
    ∃ c : K, p = Polynomial.C c := by
  have hdeg : p.natDegree = 0 := Polynomial.derivative_eq_zero.mp hp
  exact ⟨p.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩

/-- In characteristic zero, a rational function with zero derivative is constant. -/
theorem ratDeriv_eq_zero_iff [CharZero K] (x : RatFunc K) :
    ratDeriv x = 0 ↔ ∃ c : K, x = rf (Polynomial.C c) := by
  constructor
  · intro h
    have hd : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hd0 : rf (x.denom ^ 2) ≠ 0 := rf_ne_zero (pow_ne_zero 2 hd)
    unfold ratDeriv at h
    rw [div_eq_zero_iff] at h
    have hnum : derivative x.num * x.denom - x.num * derivative x.denom = 0 := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      rw [map_zero]
      exact h.resolve_right hd0
    have hcop : IsCoprime x.num x.denom := RatFunc.isCoprime_num_denom x
    have hdvd : x.denom ∣ derivative x.denom := by
      have hmul : x.denom ∣ x.num * derivative x.denom := by
        refine ⟨derivative x.num, ?_⟩
        linear_combination -hnum
      exact hcop.symm.dvd_of_dvd_mul_left hmul
    have hdd : derivative x.denom = 0 := by
      by_contra hne
      have hle : x.denom.natDegree ≤ (derivative x.denom).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hne
      have hlt : (derivative x.denom).natDegree < x.denom.natDegree := by
        have hpos : 0 < x.denom.natDegree := by
          by_contra h0
          push Not at h0
          have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
          rw [hc, derivative_C] at hne
          exact hne rfl
        exact Polynomial.natDegree_derivative_lt (by omega)
      omega
    obtain ⟨c_d, hcd⟩ := polynomial_eq_C_of_derivative_eq_zero hdd
    have hcd1 : x.denom = 1 := by
      have hmon : x.denom.Monic := RatFunc.monic_denom x
      have hc1 : c_d = 1 := by
        simpa [Polynomial.Monic, hcd] using hmon
      rw [hcd, hc1, map_one]
    rw [hcd1, derivative_one, mul_zero, sub_zero, mul_one] at hnum
    obtain ⟨c, hc⟩ := polynomial_eq_C_of_derivative_eq_zero hnum
    refine ⟨c, ?_⟩
    rw [← RatFunc.num_div_denom x, hcd1, hc, map_one, div_one]
  · rintro ⟨c, rfl⟩
    exact ratDeriv_C c

end RatDeriv

section CurveField

variable {K : Type*} [Field K]

/-- Monic Legendre cubic `X(X - 1)(X - m)` over an arbitrary field `K`. -/
def cubicPoly (m : K) : K[X] :=
  X * (X - Polynomial.C 1) * (X - Polynomial.C m)

/-- Expanded form of `cubicPoly m`. -/
theorem cubicPoly_eq (m : K) :
    cubicPoly m = X ^ 3 - Polynomial.C (1 + m) * X ^ 2 + Polynomial.C m * X := by
  unfold cubicPoly
  simp only [map_add, map_one]
  ring

/-- `cubicPoly m` is monic of degree `3`. -/
theorem cubicPoly_monic (m : K) : (cubicPoly m).Monic := by
  unfold cubicPoly
  exact (monic_X.mul (monic_X_sub_C 1)).mul (monic_X_sub_C m)

/-- `cubicPoly m` is nonzero. -/
theorem cubicPoly_ne_zero (m : K) : cubicPoly m ≠ 0 :=
  (cubicPoly_monic m).ne_zero

/-- The degree of `cubicPoly m` is `3`. -/
theorem cubicPoly_natDegree (m : K) : (cubicPoly m).natDegree = 3 := by
  unfold cubicPoly
  rw [natDegree_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)) (X_sub_C_ne_zero m),
    natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C, natDegree_X_sub_C]

/-- Evaluation of `cubicPoly m`. -/
theorem cubicPoly_eval (m x : K) : (cubicPoly m).eval x = x * (x - 1) * (x - m) := by
  simp [cubicPoly]

/-- `cubicPoly m` as a rational function. -/
abbrev cubicRF (m : K) : RatFunc K := rf (cubicPoly m)

/-- `cubicRF m` is nonzero. -/
theorem cubicRF_ne_zero (m : K) : cubicRF m ≠ 0 :=
  rf_ne_zero (cubicPoly_ne_zero m)

/-- No element of `RatFunc K` has square equal to `cubicRF m`, by degree parity. -/
theorem cubicRF_not_sq (m : K) (a b : RatFunc K) (h : a ^ 2 - b ^ 2 * cubicRF m = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · rw [hb] at h
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, sq_eq_zero_iff] at h
    exact ⟨h, hb⟩
  · exfalso
    have ha : a ≠ 0 := by
      intro ha0
      rw [ha0] at h
      simp only [zero_pow (by decide : 2 ≠ 0), zero_sub, neg_eq_zero, mul_eq_zero] at h
      rcases h with hb2 | hf0
      · exact hb (sq_eq_zero_iff.mp hb2)
      · exact cubicRF_ne_zero m hf0
    have hdiv : (a / b) ^ 2 = cubicRF m := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
      linear_combination h
    set q := a / b
    have hq0 : q ≠ 0 := div_ne_zero ha hb
    have hnum0 : q.num ≠ 0 := by
      intro hz
      have := RatFunc.num_div_denom q
      rw [hz, map_zero, zero_div] at this
      exact hq0 this.symm
    have hden0 : q.denom ≠ 0 := RatFunc.denom_ne_zero q
    have hpoly : q.num ^ 2 = cubicPoly m * q.denom ^ 2 := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      rw [map_pow, map_mul, map_pow]
      have hd0 : rf q.denom ≠ 0 := rf_ne_zero hden0
      have hqeq : rf q.num / rf q.denom = q := RatFunc.num_div_denom q
      have hsq : (rf q.num / rf q.denom) ^ 2 = cubicRF m := by rwa [hqeq]
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hd0)] at hsq
      exact hsq
    have hdeg := congrArg natDegree hpoly
    rw [natDegree_pow, natDegree_mul (cubicPoly_ne_zero m) (pow_ne_zero 2 hden0),
      cubicPoly_natDegree, natDegree_pow] at hdeg
    omega

/-- Explicit quadratic function field `K(X)[Y] / (Y² - X(X-1)(X-m))`, represented as pairs `(a, b)`
standing for `a + b·Y`. -/
structure FunField (m : K) where
  /-- Rational (`Y`-free) component. -/
  re : RatFunc K
  /-- Coefficient of `Y`. -/
  im : RatFunc K

namespace FunField

variable {m : K}

/-- Extensionality for `FunField m`. -/
theorem ext {u v : FunField m} (hre : u.re = v.re) (him : u.im = v.im) : u = v := by
  cases u; cases v; congr

/-- Norm `a² - b² F` in `RatFunc K`. -/
def norm (u : FunField m) : RatFunc K :=
  u.re ^ 2 - u.im ^ 2 * cubicRF m

/-- Hyperelliptic conjugation `a + b Y ↦ a - b Y`. -/
def conj (u : FunField m) : FunField m :=
  ⟨u.re, -u.im⟩

/-- Embedding of `RatFunc K` into `FunField m`. -/
def ofRF (a : RatFunc K) : FunField m :=
  ⟨a, 0⟩

/-- Embedding of a scalar `c : K` into `FunField m`. -/
def ofK (c : K) : FunField m :=
  ⟨rf (Polynomial.C c), 0⟩

/-- The coordinate `Y` in `FunField m`. -/
def Y : FunField m :=
  ⟨0, 1⟩

/-- The coordinate `X` in `FunField m`. -/
def X : FunField m :=
  ⟨rf Polynomial.X, 0⟩

instance : Zero (FunField m) := ⟨⟨0, 0⟩⟩
instance : One (FunField m) := ⟨⟨1, 0⟩⟩
instance : Add (FunField m) := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg (FunField m) := ⟨fun u => ⟨-u.re, -u.im⟩⟩
instance : Sub (FunField m) := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩
instance : Mul (FunField m) :=
  ⟨fun u v => ⟨u.re * v.re + u.im * v.im * cubicRF m, u.re * v.im + u.im * v.re⟩⟩
instance : Inv (FunField m) :=
  ⟨fun u => ⟨u.re / u.norm, -u.im / u.norm⟩⟩

/-- Real component of zero. -/
@[simp] theorem zero_re : (0 : FunField m).re = 0 := rfl
/-- Imaginary component of zero. -/
@[simp] theorem zero_im : (0 : FunField m).im = 0 := rfl
/-- Real component of one. -/
@[simp] theorem one_re : (1 : FunField m).re = 1 := rfl
/-- Imaginary component of one. -/
@[simp] theorem one_im : (1 : FunField m).im = 0 := rfl
/-- Real component of a sum. -/
@[simp] theorem add_re (u v : FunField m) : (u + v).re = u.re + v.re := rfl
/-- Imaginary component of a sum. -/
@[simp] theorem add_im (u v : FunField m) : (u + v).im = u.im + v.im := rfl
/-- Real component of a negation. -/
@[simp] theorem neg_re (u : FunField m) : (-u).re = -u.re := rfl
/-- Imaginary component of a negation. -/
@[simp] theorem neg_im (u : FunField m) : (-u).im = -u.im := rfl
/-- Real component of a difference. -/
@[simp] theorem sub_re (u v : FunField m) : (u - v).re = u.re - v.re := rfl
/-- Imaginary component of a difference. -/
@[simp] theorem sub_im (u v : FunField m) : (u - v).im = u.im - v.im := rfl
/-- Real component of a product. -/
@[simp] theorem mul_re (u v : FunField m) :
    (u * v).re = u.re * v.re + u.im * v.im * cubicRF m := rfl
/-- Imaginary component of a product. -/
@[simp] theorem mul_im (u v : FunField m) :
    (u * v).im = u.re * v.im + u.im * v.re := rfl
/-- Real component of an inverse. -/
@[simp] theorem inv_re (u : FunField m) : (u⁻¹).re = u.re / u.norm := rfl
/-- Imaginary component of an inverse. -/
@[simp] theorem inv_im (u : FunField m) : (u⁻¹).im = -u.im / u.norm := rfl

instance : CommRing (FunField m) where
  add_assoc a b c := by apply ext <;> simp [add_assoc]
  zero_add a := by apply ext <;> simp
  add_zero a := by apply ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := by apply ext <;> simp [add_comm]
  neg_add_cancel a := by apply ext <;> simp
  sub_eq_add_neg a b := by apply ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply ext <;> simp <;> ring
  one_mul a := by apply ext <;> simp
  mul_one a := by apply ext <;> simp
  left_distrib a b c := by apply ext <;> simp <;> ring
  right_distrib a b c := by apply ext <;> simp <;> ring
  zero_mul a := by apply ext <;> simp
  mul_zero a := by apply ext <;> simp
  mul_comm a b := by apply ext <;> simp <;> ring

/-- Nonzero elements of `FunField m` have nonzero norm in `RatFunc K`. -/
theorem norm_ne_zero {u : FunField m} (hu : u ≠ 0) : u.norm ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := cubicRF_not_sq m u.re u.im h
  exact hu (FunField.ext h1 h2)

/-- Product of an element with its conjugate equals its norm. -/
theorem mul_conj (u : FunField m) : u * u.conj = ofRF u.norm := by
  apply ext <;> simp [conj, ofRF, norm] <;> ring

instance : Field (FunField m) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg FunField.re h)⟩
  mul_inv_cancel u hu := by
    have hn := norm_ne_zero hu
    apply ext
    · simp only [mul_re, inv_re, inv_im, one_re, norm] at *
      field_simp [hn]
      ring
    · simp only [mul_im, inv_re, inv_im, one_im, norm] at *
      field_simp [hn]
      ring
  inv_zero := by
    apply ext <;> simp [norm]
  nnqsmul := _
  qsmul := _

/-- `ofRF` is a ring homomorphism from `RatFunc K` to `FunField m`. -/
def ofRFHom : RatFunc K →+* FunField m where
  toFun := ofRF
  map_one' := rfl
  map_mul' a b := by apply ext <;> simp [ofRF]
  map_zero' := rfl
  map_add' a b := by apply ext <;> simp [ofRF]

/-- `ofK` is a ring homomorphism from `K` to `FunField m`. -/
def ofKHom : K →+* FunField m :=
  (ofRFHom.comp (algebraMap K[X] (RatFunc K))).comp Polynomial.C

/-- Conjugation preserves multiplication. -/
theorem conj_mul (u v : FunField m) : (u * v).conj = u.conj * v.conj := by
  apply ext
  · simp [conj]
  · simp [conj]; ring

/-- Conjugation preserves addition. -/
theorem conj_add (u v : FunField m) : (u + v).conj = u.conj + v.conj := by
  apply ext
  · simp [conj]
  · simp [conj]; ring

/-- Conjugation preserves inverses. -/
theorem conj_inv (u : FunField m) : (u⁻¹).conj = (u.conj)⁻¹ := by
  apply ext
  · simp [conj, norm]
  · simp [conj, norm, neg_div]

/-- Conjugation preserves division. -/
theorem conj_div (u v : FunField m) : (u / v).conj = u.conj / v.conj := by
  rw [div_eq_mul_inv, conj_mul, conj_inv, ← div_eq_mul_inv]

/-- The curve equation `Y² = cubicPoly m` holds in `FunField m`. -/
theorem Y_sq : (Y : FunField m) ^ 2 = ofRF (cubicRF m) := by
  apply ext <;> simp [sq, Y, ofRF]

/-- Algebraic derivation `D_ω(a + b Y) = (2 b' F + b F') + (2 a') Y`, corresponding to
`2Y · d/dX` on `E_m`. -/
def Dω (u : FunField m) : FunField m :=
  ⟨2 * ratDeriv u.im * cubicRF m + u.im * rf (derivative (cubicPoly m)),
    2 * ratDeriv u.re⟩

/-- Additivity of `Dω`. -/
theorem Dω_add (u v : FunField m) : Dω (u + v) = Dω u + Dω v := by
  apply ext
  · simp only [Dω, add_re, add_im, ratDeriv_add]
    ring
  · simp only [Dω, add_re, add_im, ratDeriv_add]
    ring

/-- Negation rule for `Dω`. -/
theorem Dω_neg (u : FunField m) : Dω (-u) = -Dω u := by
  apply ext
  · simp only [Dω, neg_re, neg_im, ratDeriv_neg]
    ring
  · simp only [Dω, neg_re, neg_im, ratDeriv_neg]
    ring

/-- Subtraction rule for `Dω`. -/
theorem Dω_sub (u v : FunField m) : Dω (u - v) = Dω u - Dω v := by
  rw [sub_eq_add_neg, Dω_add, Dω_neg, ← sub_eq_add_neg]

/-- Leibniz product rule for `Dω`. -/
theorem Dω_mul (u v : FunField m) : Dω (u * v) = Dω u * v + u * Dω v := by
  have hF : ratDeriv (cubicRF m) = rf (derivative (cubicPoly m)) :=
    ratDeriv_rf (cubicPoly m)
  apply ext
  · simp only [Dω, mul_re, mul_im, add_re, ratDeriv_add, ratDeriv_mul, hF]
    ring
  · simp only [Dω, mul_re, mul_im, add_im, ratDeriv_add, ratDeriv_mul, hF]
    ring

/-- `Dω 1 = 0`. -/
theorem Dω_one : Dω (1 : FunField m) = 0 := by
  apply ext <;> simp [Dω, ratDeriv_zero, ratDeriv_one]

/-- `Dω` of a constant `ofK c` is zero. -/
theorem Dω_ofK (c : K) : Dω (ofK c : FunField m) = 0 := by
  apply ext
  · simp [Dω, ofK, ratDeriv_zero]
  · change 2 * ratDeriv (rf (Polynomial.C c)) = 0
    rw [ratDeriv_C, mul_zero]

/-- Conjugation anti-commutes with `Dω`. -/
theorem Dω_conj (u : FunField m) : Dω u.conj = -(Dω u).conj := by
  apply ext
  · simp only [Dω, conj, neg_re, ratDeriv_neg]
    ring
  · simp only [Dω, conj, neg_im]
    ring

/-- In characteristic zero, the kernel of `Dω` consists precisely of constants `K`. -/
theorem Dω_eq_zero_iff [CharZero K] (u : FunField m) :
    Dω u = 0 ↔ ∃ c : K, u = ofK c := by
  constructor
  · intro h
    have hre : 2 * ratDeriv u.im * cubicRF m + u.im * rf (derivative (cubicPoly m)) = 0 :=
      congrArg FunField.re h
    have him : 2 * ratDeriv u.re = 0 := congrArg FunField.im h
    have ha0 : ratDeriv u.re = 0 := by
      have h2 : (2 : RatFunc K) ≠ 0 := two_ne_zero
      exact (mul_eq_zero.mp him).resolve_left h2
    obtain ⟨c, hc⟩ := (ratDeriv_eq_zero_iff u.re).mp ha0
    have hsq_der : ratDeriv (u.im ^ 2 * cubicRF m) = 0 := by
      rw [ratDeriv_mul, ratDeriv_sq, ratDeriv_rf]
      linear_combination u.im * hre
    obtain ⟨d, hd⟩ := (ratDeriv_eq_zero_iff _).mp hsq_der
    have hb0 : u.im = 0 := by
      by_contra hne
      have hd0 : d ≠ 0 := by
        intro h0
        rw [h0, map_zero, rf_zero] at hd
        rcases mul_eq_zero.mp hd with hsq | hf
        · exact hne (sq_eq_zero_iff.mp hsq)
        · exact cubicRF_ne_zero m hf
      have hdeg_eq : (u.im.num ^ 2 * cubicPoly m).natDegree =
          (Polynomial.C d * u.im.denom ^ 2).natDegree := by
        have hpoly : u.im.num ^ 2 * cubicPoly m = Polynomial.C d * u.im.denom ^ 2 := by
          apply IsFractionRing.injective K[X] (RatFunc K)
          rw [map_mul, map_pow, map_mul, map_pow]
          have hden0 : rf u.im.denom ≠ 0 := rf_ne_zero (RatFunc.denom_ne_zero u.im)
          have hq : (rf u.im.num / rf u.im.denom) ^ 2 * cubicRF m = rf (Polynomial.C d) := by
            rwa [RatFunc.num_div_denom]
          rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hden0)] at hq
          exact hq
        exact congrArg natDegree hpoly
      have hnum0 : u.im.num ≠ 0 := by
        intro hz
        have := RatFunc.num_div_denom u.im
        rw [hz, map_zero, zero_div] at this
        exact hne this.symm
      rw [natDegree_mul (pow_ne_zero 2 hnum0) (cubicPoly_ne_zero m), natDegree_pow,
        cubicPoly_natDegree,
        natDegree_C_mul hd0, natDegree_pow] at hdeg_eq
      omega
    exact ⟨c, FunField.ext hc hb0⟩
  · rintro ⟨c, rfl⟩
    exact Dω_ofK c

/-- Algebraic logarithmic derivative `δ(u) = D_ω(u) / u`. -/
def logDeriv (u : FunField m) : FunField m :=
  Dω u / u

/-- `logDeriv 1 = 0`. -/
theorem logDeriv_one : logDeriv (1 : FunField m) = 0 := by
  simp [logDeriv, Dω_one]

/-- `logDeriv` turns multiplication of nonzero elements into addition. -/
theorem logDeriv_mul {u v : FunField m} (hu : u ≠ 0) (hv : v ≠ 0) :
    logDeriv (u * v) = logDeriv u + logDeriv v := by
  unfold logDeriv
  rw [Dω_mul]
  field_simp [hu, hv]

/-- `logDeriv` sends inverses to negatives. -/
theorem logDeriv_inv {u : FunField m} (hu : u ≠ 0) :
    logDeriv u⁻¹ = -logDeriv u := by
  have h := logDeriv_mul hu (inv_ne_zero hu)
  rw [mul_inv_cancel₀ hu, logDeriv_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- `logDeriv` turns division into subtraction. -/
theorem logDeriv_div {u v : FunField m} (hu : u ≠ 0) (hv : v ≠ 0) :
    logDeriv (u / v) = logDeriv u - logDeriv v := by
  rw [div_eq_mul_inv, logDeriv_mul hu (inv_ne_zero hv), logDeriv_inv hv, ← sub_eq_add_neg]

/-- Conjugation negates `logDeriv` on elements whose `logDeriv` is rational. -/
theorem logDeriv_conj (u : FunField m) : logDeriv u.conj = -(logDeriv u).conj := by
  unfold logDeriv
  rw [Dω_conj, neg_div, conj_div]

/-- If `logDeriv u` has zero `Y`-component, then `u * u.conj` is a nonzero constant in `K`. -/
theorem mul_conj_const_of_logDeriv_im_zero [CharZero K] {u : FunField m} (hu : u ≠ 0)
    (him : (logDeriv u).im = 0) :
    ∃ c : K, c ≠ 0 ∧ u * u.conj = ofK c := by
  have hconj_ne : u.conj ≠ 0 := by
    intro h0
    have hre : u.re = 0 := congrArg FunField.re h0
    have hneg : -u.im = 0 := congrArg FunField.im h0
    exact hu (FunField.ext hre (neg_eq_zero.mp hneg))
  have hlog : logDeriv (u * u.conj) = 0 := by
    rw [logDeriv_mul hu hconj_ne, logDeriv_conj]
    have hfix : (logDeriv u).conj = logDeriv u := by
      apply ext
      · rfl
      · simp [conj, him]
    rw [hfix, add_neg_cancel]
  have hD : Dω (u * u.conj) = 0 := by
    unfold logDeriv at hlog
    exact (div_eq_zero_iff.mp hlog).resolve_right (mul_ne_zero hu hconj_ne)
  obtain ⟨c, hc⟩ := (Dω_eq_zero_iff _).mp hD
  refine ⟨c, ?_, hc⟩
  intro hc0
  rw [hc0] at hc
  have hz : u * u.conj = 0 := by
    rw [hc]
    apply ext
    · change rf (Polynomial.C 0) = 0
      rw [map_zero, rf_zero]
    · rfl
  exact mul_ne_zero hu hconj_ne hz

end FunField

end CurveField

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
