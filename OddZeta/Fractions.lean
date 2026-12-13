module

import Batteries.Tactic.Lint
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import OddZeta.BettiRows
public import OddZeta.Realizations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import OddZeta.PolynomialDivision
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-! # OddZeta.Fractions · v0.2.0 -/

@[expose] public section

/-! ## A discrete proof for the fourfold kernel (§2)

The variable X records coefficients in expansions at u-X. We use twice
the centred kernel to avoid dividing by two in polynomial identities.
The normalization is proved by a telescoping identity below.
-/

namespace OddZeta.Kernel

open PowerSeries

/-- The surviving endpoint constant. -/
def Z (n : ℕ) : ℚ := (-1) ^ n * n.centralBinom / 2

/-- Nonvanishing of the actual coefficient at every order. -/
theorem Z_ne (n : ℕ) : Z n ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n))) (by norm_num)

/-- Recurrence for the signed half central binomial. -/
theorem Z_rec (n : ℕ) :
    ((n+1 : ℕ) : ℚ) * Z (n+1) = -(4*((n+1 : ℕ) : ℚ) - 2) * Z n := by
  have he := congrArg (fun a : ℕ => (a : ℚ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at he
  unfold Z
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  linear_combination -((-1 : ℚ) ^ n) / 2 * he

/-- The linear factor at the expansion point. -/
noncomputable def D (u : ℕ) : ℚ⟦X⟧ := C (u : ℚ) - X

/-- Translation by one. -/
theorem D_succ (u : ℕ) : D (u+1) = D u + 1 := by
  simp only [D, Nat.cast_add, Nat.cast_one, map_add, map_one]
  ring

/-- Integer shifts. -/
theorem D_add (u n : ℕ) : D (u+n) = D u + (n : ℚ⟦X⟧) := by
  simp only [D, Nat.cast_add, map_add, map_natCast]
  ring

/-- The coefficient sequence of one simple pole. -/
noncomputable def pole (u : ℕ) : ℚ⟦X⟧ :=
  mk fun n => 1 / (u : ℚ) ^ (n+1)

/-- A single coefficient. -/
theorem pole_coeff (u n : ℕ) : coeff n (pole u) = 1 / (u : ℚ) ^ (n+1) :=
  coeff_mk _ _

/-- Cancellation of the linear factor, at positive abscissas. -/
theorem D_pole {u : ℕ} (hu : 0 < u) : D u * pole u = 1 := by
  have h : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  ext n
  rw [D, sub_mul, map_sub, coeff_C_mul, pole_coeff, coeff_one]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul]
    simp [h]
  | succ n =>
    rw [coeff_succ_X_mul, pole_coeff, ite_eq_right (Nat.succ_ne_zero _), pow_succ _ (n+1)]
    field_simp
    ring

/-- The fourfold product with the first pole removed. -/
noncomputable def tail : ℕ → ℕ → ℚ⟦X⟧
  | 0, _ => 1
  | n+1, u => ((n+1 : ℕ) : ℚ⟦X⟧)^4 * pole (u+(n+1))^4 * tail n u

/-- The fourfold rational kernel expanded at u-X. -/
noncomputable def F (n u : ℕ) : ℚ⟦X⟧ := pole u ^ 4 * tail n u

/-- Base case of the fourfold kernel. -/
theorem F_zero (u : ℕ) : F 0 u = pole u ^ 4 := by rw [F, tail, mul_one]

/-- Recurrence in the convolution order. -/
theorem F_succ (n u : ℕ) :
    F (n+1) u = ((n+1 : ℕ) : ℚ⟦X⟧)^4 * pole (u+(n+1))^4 * F n u := by
  rw [F, F, tail]
  ring

/-- Remove the last endpoint. -/
theorem F_last (n u : ℕ) :
    D (u+(n+1)) ^ 4 * F (n+1) u = ((n+1 : ℕ) : ℚ⟦X⟧)^4 * F n u := by
  rw [F_succ]
  calc
    _ = (D (u+(n+1)) * pole (u+(n+1))) ^ 4 * (((n+1 : ℕ) : ℚ⟦X⟧)^4 * F n u) := by ring
    _ = _ := by rw [D_pole (by omega), one_pow, one_mul]

/-- The same factorial product without its initial pole. -/
theorem tail_step (n u : ℕ) :
    tail (n+1) u = ((n+1 : ℕ) : ℚ⟦X⟧)^4 * F n (u+1) := by
  induction n with
  | zero => rw [tail, tail, mul_one, F_zero]
  | succ n ih =>
    rw [tail, ih, F_succ, show u+(n+1+1) = u+1+(n+1) by omega]
    ring

/-- Remove the first endpoint. -/
theorem F_first (n : ℕ) {u : ℕ} (hu : 0 < u) :
    D u ^ 4 * F (n+1) u = ((n+1 : ℕ) : ℚ⟦X⟧)^4 * F n (u+1) := by
  rw [F, ← mul_assoc, ← mul_pow, D_pole hu, one_pow, one_mul, tail_step]

/-- Twice the centered kernel, before coefficient extraction. -/
noncomputable def G (n u : ℕ) : ℚ⟦X⟧ := (2 * D u + n) * F n u

/-- Positive-pole representation of the centered derivative. -/
theorem G_positive_form (n : ℕ) {u : ℕ} (hu : 0 < u) :
    G n u = (2 * pole u ^ 3 + n * pole u ^ 4) * tail n u := by
  rw [G, F, ← mul_assoc, add_mul]
  have h : 2 * D u * pole u ^ 4 = 2 * pole u ^ 3 := by
    rw [show 4 = 1+3 by decide, pow_add, pow_one, ← mul_assoc,
      mul_assoc 2 (D u), D_pole hu, mul_one]
  rw [h]

end OddZeta.Kernel

/-! ## A quadratic telescoping certificate for the endpoint (§2.2)

It gives the coefficient of the zeta value at every order by induction.
No hypergeometric summation or limit in an auxiliary parameter is used.
-/

namespace OddZeta.Kernel

open PowerSeries

/-- A degree-two certificate for the centered kernel. -/
def cert {A : Type} [CommRing A] (n x : A) : A :=
  2 * x ^ 2 + (6 * n - 4) * x + (5 * n ^ 2 - 6 * n + 2)

/-- The entire polynomial identity, including signs and both endpoints. -/
theorem certificate {A : Type} [CommRing A] (n x : A) :
    n ^ 5 * (2 * x + n) =
      (-(4*n-2) * (2*x+(n-1)) + cert n x) * (x+n)^4 - cert n (x+1) * x^4 := by
  unfold cert
  ring

/-- Reduce one order using two endpoint identities. -/
theorem core {A : Type} [CommRing A] (n x f a b : A)
    (ha : (x+n)^4*f = n^4*a) (hb : x^4*f = n^4*b) (hn : IsUnit n) :
    n * ((2*x+n) * f) = -(4*n-2) * ((2*x+(n-1))*a) + cert n x * a - cert n (x+1)*b := by
  apply (hn.pow 4).mul_right_inj.mp
  calc
    _ = (n^5 * (2*x+n)) * f := by ring
    _ = (-(4*n-2)*(2*x+(n-1)) + cert n x) * ((x+n)^4*f) - cert n (x+1)*(x^4*f) := by
          rw [certificate]
          ring
    _ = _ := by rw [ha, hb]; ring

/-- Nonzero rational constants are units in this power series ring. -/
theorem succ_unit (n : ℕ) : IsUnit ((n+1 : ℕ) : ℚ⟦X⟧) := by
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr
    (by positivity : ((n+1 : ℕ) : ℚ) ≠ 0)).map (C (R := ℚ))

/-- The telescoping step as an identity of full series. -/
theorem G_step (n : ℕ) {u : ℕ} (hu : 0 < u) :
    ((n+1 : ℕ) : ℚ⟦X⟧) * G (n+1) u = -(4*((n+1 : ℕ) : ℚ⟦X⟧)-2) * G n u +
      cert ((n+1 : ℕ) : ℚ⟦X⟧) (D u) * F n u -
      cert ((n+1 : ℕ) : ℚ⟦X⟧) (D (u+1)) * F n (u+1) := by
  have h := core ((n+1 : ℕ) : ℚ⟦X⟧) (D u) (F (n+1) u) (F n u) (F n (u+1))
    (by rw [← D_add, F_last]) (F_first n hu) (succ_unit n)
  rw [show ((n+1 : ℕ) : ℚ⟦X⟧) - 1 = n by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right],
    ← D_succ] at h
  exact h

/-- Rational correction series from the quadratic certificate. -/
noncomputable def correction : ℕ → ℕ → ℚ⟦X⟧
  | 0, _ => 0
  | n+1, u =>
    C (((n+1 : ℕ) : ℚ)⁻¹) * (-(4*((n+1 : ℕ) : ℚ⟦X⟧)-2) * correction n u +
      cert ((n+1 : ℕ) : ℚ⟦X⟧) (D u) * F n u)

/-- Clearing the one constant denominator in the correction. -/
theorem correction_step (n u : ℕ) :
    ((n+1 : ℕ) : ℚ⟦X⟧) * correction (n+1) u =
      -(4*((n+1 : ℕ) : ℚ⟦X⟧)-2) * correction n u +
        cert ((n+1 : ℕ) : ℚ⟦X⟧) (D u) * F n u := by
  have h : ((n+1 : ℕ) : ℚ⟦X⟧) * C (((n+1 : ℕ) : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (C (R := ℚ)) (n+1), ← map_mul, mul_inv_cancel₀ (by positivity), map_one]
  rw [correction, ← mul_assoc, h, one_mul]

/-- A single surviving cubic pole and a forward difference. This identity
simultaneously proves every coefficient order of the endpoint formula. -/
theorem telescope (n : ℕ) {u : ℕ} (hu : 0 < u) :
    G n u = C (4 * Z n) * pole u ^ 3 + correction n u - correction n (u+1) := by
  induction n with
  | zero =>
    rw [G_positive_form _ hu, tail, correction, correction]
    have e : (4 * Z 0 : ℚ) = 2 := by norm_num [Z]
    rw [e, map_ofNat]
    simp
  | succ n ih =>
    have he : ((n+1 : ℕ) : ℚ⟦X⟧) * C (4 * Z (n+1)) =
        -(4*((n+1 : ℕ) : ℚ⟦X⟧)-2) * C (4 * Z n) := by
      have h := congrArg (C (R := ℚ)) (Z_rec n)
      simp only [map_mul, map_natCast, map_neg, map_sub, map_ofNat] at h ⊢
      rw [mul_left_comm _ 4, h]
      ring
    apply (succ_unit n).mul_right_inj.mp
    rw [G_step n hu, ih, mul_sub ((n+1 : ℕ) : ℚ⟦X⟧),
      mul_add ((n+1 : ℕ) : ℚ⟦X⟧), ← mul_assoc, he, correction_step, correction_step]
    ring

end OddZeta.Kernel

/-! ## Exact output at every order of the centered series (§2) -/

namespace OddZeta.Kernel

open PowerSeries Finset

/-- Hockey-stick identity with the shifted lower limit. -/
theorem shifted_choose (k h : ℕ) :
    (∑ j ∈ range (k+1), (h+j).choose h) = (h+1+k).choose (h+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, ← Nat.add_assoc, ← Nat.add_assoc (h+1) k 1, Nat.choose_succ_succ (h+1+k) h,
      show h+k+1 = h+1+k by omega, add_comm]

/-- Taylor coefficient of an arbitrary pole of positive integer order. -/
theorem pole_pow (h u k : ℕ) :
    coeff k (pole u ^ (h+1)) =
      ((h+k).choose h : ℚ) / (u : ℚ) ^ (h+1+k) := by
  induction h generalizing k with
  | zero =>
    rw [pow_one, pole_coeff, Nat.choose_zero_right, Nat.cast_one,
      show 0+1+k = k+1 by omega]
  | succ h ih =>
    rw [pow_succ _ (h+1), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j l => coeff j (pole u ^ (h+1)) * coeff l (pole u)) k]
    have he := congrArg (fun m : ℕ => (m : ℚ)) (shifted_choose k h)
    rw [Nat.cast_sum] at he
    rw [← he, sum_div]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [ih, pole_coeff, div_mul_div_comm, mul_one, ← pow_add,
      show h+1+j+(k-j+1) = h+1+1+k by omega]

/-- Twice the product of the two factors from the factorial division.
Here k is s-3. -/
def scale (k : ℕ) : ℚ := 2 * ((k : ℚ) + 1) * ((k : ℚ) + 2)

/-- The normalization never changes sign. -/
theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

/-- Extract the cubic endpoint contribution. -/
theorem cubic (k n u : ℕ) :
    coeff k (C (4 * Z n) * pole u ^ 3) =
      scale k * Z n * (1 / (u : ℚ) ^ (k+3)) := by
  rw [coeff_C_mul, show 3 = 2+1 by decide, pole_pow, Nat.cast_choose_two,
    show 2+1+k = k+(2+1) by omega, scale]
  push_cast
  ring

/-- The normalized contribution of a single abscissa. -/
noncomputable def term (k n u : ℕ) : ℚ := coeff k (G n u) / scale k

/-- The boundary rational. -/
noncomputable def edge (k n u : ℕ) : ℚ := coeff k (correction n u) / scale k

/-- Exact one-step difference. -/
theorem term_eq (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    term k n u = Z n * (1 / (u : ℚ) ^ (k+3)) + edge k n u - edge k n (u+1) := by
  rw [term, telescope n hu, map_sub, map_add, cubic, edge, edge, sub_div, add_div]
  rw [mul_assoc (scale k), mul_div_cancel_left₀ _ (scale_pos k).ne']

/-- Every coefficient of each positive pole is strictly positive. -/
theorem pole_pos {u : ℕ} (hu : 0 < u) (n : ℕ) : 0 < coeff n (pole u) := by
  rw [pole_coeff]
  positivity

/-- Nonnegative Cauchy product. -/
theorem coeff_nonneg_mul {f g : ℚ⟦X⟧}
    (hf : ∀ k, 0 ≤ coeff k f) (hg : ∀ k, 0 ≤ coeff k g) (k : ℕ) :
    0 ≤ coeff k (f*g) := by
  rw [coeff_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (hf _) (hg _)

/-- The summand at (k,0) suffices for strict positivity. -/
theorem coeff_pos_mul {f g : ℚ⟦X⟧}
    (hf : ∀ k, 0 < coeff k f) (hg : ∀ k, 0 ≤ coeff k g)
    (h0 : 0 < coeff 0 g) (k : ℕ) : 0 < coeff k (f*g) := by
  rw [coeff_mul]
  exact sum_pos' (fun _ _ => mul_nonneg (hf _).le (hg _))
    ⟨(k,0), by simp, mul_pos (hf k) h0⟩

/-- Positive powers of poles have positive Taylor coefficients. -/
theorem pole_pow_pos {u : ℕ} (hu : 0 < u) (h k : ℕ) :
    0 < coeff k (pole u ^ (h+1)) := by
  rw [pole_pow]
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)

/-- Positivity information for the tail product, including the empty product. -/
theorem tail_nonneg (n u : ℕ) :
    (∀ k, 0 ≤ coeff k (tail n u)) ∧ 0 < coeff 0 (tail n u) := by
  induction n with
  | zero =>
    rw [tail]
    exact ⟨fun k => by rw [coeff_one]; split <;> norm_num, by simp⟩
  | succ n ih =>
    have h (k : ℕ) : 0 < coeff k (tail (n+1) u) := by
      rw [tail, mul_assoc, ← Nat.cast_pow, coeff_natCast_mul]
      exact mul_pos (by positivity)
        (coeff_pos_mul (pole_pow_pos (u := u+(n+1)) (by omega) 3) ih.1 ih.2 k)
    exact ⟨fun k => (h k).le, h 0⟩

/-- Strict positivity at every abscissa, including order four (k = 1).
This proof avoids all differentiation under an improper integral. -/
theorem term_pos (k n : ℕ) {u : ℕ} (hu : 0 < u) : 0 < term k n u := by
  apply div_pos _ (scale_pos k)
  rw [G_positive_form n hu]
  obtain ⟨ht, h0⟩ := tail_nonneg n u
  apply coeff_pos_mul _ ht h0
  intro j
  rw [map_add, coeff_natCast_mul]
  have h : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat _ _).symm
  rw [h, coeff_C_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (pole_pow_pos hu 2 j))
    (mul_nonneg (Nat.cast_nonneg _) (pole_pow_pos hu 3 j).le)

end OddZeta.Kernel

/-! ## Uniform partial fractions for the fourfold kernel

Each family is evaluated at every positive integer abscissa at once.
The coefficients obtained from the span are therefore independent of the
starting point and of the order extracted later. -/

namespace OddZeta.Kernel
open PowerSeries

/-- Sequences of expansions, with index v corresponding to u = v+1. -/
abbrev Family := ℕ → ℚ⟦X⟧

/-- One pole as a family. -/
noncomputable def col (i : ℕ) : Family := fun v => pole (v+1+i)

/-- Proper partial fractions using the first n poles with orders at most four. -/
noncomputable def proper (n : ℕ) : Submodule ℚ Family :=
  Submodule.span ℚ (Set.range (fun a : Fin n × Fin 4 => col a.1.val ^ (a.2.val+1)))

/-- Single poles generate the stated span. -/
theorem col_mem {i n : ℕ} (hi : i < n) {a : ℕ} (ha : 0 < a) (ha' : a ≤ 4) :
    col i ^ a ∈ proper n := by
  refine Submodule.subset_span ⟨(⟨i,hi⟩,⟨a-1, by omega⟩), ?_⟩
  change col i ^ (a-1+1) = _
  rw [Nat.sub_add_cancel ha]

/-- Adding a possible pole increases the space. -/
theorem proper_mono (n : ℕ) : proper n ≤ proper (n+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,h⟩, rfl⟩
  exact col_mem (Nat.lt_succ_of_lt i.isLt) (Nat.succ_pos _) h.isLt

/-- The elementary two-pole difference relation. -/
theorem peel (i j a b : ℕ) :
    ((j : ℚ) - i) • (col i ^ (a+1) * col j ^ (b+1)) =
      col i ^ (a+1) * col j ^ b - col i ^ a * col j ^ (b+1) := by
  funext v
  have h (l : ℕ) : D (v+1+l) * col l v = 1 := D_pole (by omega)
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, smul_eq_C_mul, map_sub,
    map_natCast]
  rw [show (j : ℚ⟦X⟧) - i = D (v+1+j) - D (v+1+i) by rw [D_add, D_add (v+1) i]; ring]
  calc
    _ = (D (v+1+j)*col j v) * (col i v ^ (a+1) * col j v ^ b) -
        (D (v+1+i)*col i v) * (col i v ^ a * col j v ^ (b+1)) := by ring
    _ = _ := by rw [h, h, one_mul, one_mul]

/-- Products of two different poles with bounded orders admit proper partial fractions. -/
theorem mixed_mem {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) (h : 0 < a+b) :
    col i ^ a * col j ^ b ∈ proper n := by
  induction a generalizing b with
  | zero =>
    rw [pow_zero, one_mul]
    exact col_mem hj (by omega) hb
  | succ a ih =>
    induction b with
    | zero =>
      rw [pow_zero, mul_one]
      exact col_mem hi (Nat.succ_pos _) ha
    | succ b ihb =>
      have m := (proper n).sub_mem (ihb (by omega) (by omega))
        (ih (b+1) (by omega) hb (by omega))
      have ne : (j : ℚ) - i ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hne))
      rw [← peel] at m
      have e := (proper n).smul_mem ((j : ℚ) - i)⁻¹ m
      rwa [inv_smul_smul₀ ne] at e

/-- Multiplying by a fourth power at a fresh pole preserves properness. -/
theorem append_pole {n : ℕ} {f : Family} (h : f ∈ proper n) :
    col n ^ 4 * f ∈ proper (n+1) := by
  unfold proper at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i,k⟩, rfl⟩ := hx
    exact mixed_mem (Nat.lt_succ_self n) (Nat.lt_succ_of_lt i.isLt) i.isLt.ne'
      4 (k.val+1) le_rfl k.isLt (by omega)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

/-- Any fixed polynomial prefactor for which the base is proper can be
carried through the entire product by adjoining one pole at a time. -/
theorem with_factor (f : Family)
    (h : (fun v => f v * F 0 (v+1)) ∈ proper 1) (n : ℕ) :
    (fun v => f v * F n (v+1)) ∈ proper (n+1) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let c : ℚ := ((n+1 : ℕ) : ℚ) ^ 4
    have he : (fun v => f v * F (n+1) (v+1)) =
        c • (col (n+1) ^ 4 * (fun v => f v * F n (v+1))) := by
      funext v
      simp only [F_succ n, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_C_mul,
        col, c, map_pow, map_natCast]
      ring
    rw [he]
    exact Submodule.smul_mem _ _ (append_pole ih)

/-- Existence of proper partial fractions for the actual kernel. -/
theorem F_mem (n : ℕ) : (fun v => F n (v+1)) ∈ proper (n+1) := by
  have h : (fun v => (1 : ℚ⟦X⟧) * F 0 (v+1)) ∈ proper 1 := by
    simp only [F_zero, one_mul]
    exact col_mem (i := 0) (by decide : 0 < 1) (by decide : 0 < 4) le_rfl
  simpa only [one_mul] using with_factor (fun _ => 1) h n

/-- A quadratic times the first pole to the fourth power is proper. -/
theorem cert_mem (m n : ℕ) :
    (fun v => cert (m : ℚ⟦X⟧) (D (v+1)) * F n (v+1)) ∈ proper (n+1) := by
  apply with_factor (fun v => cert (m : ℚ⟦X⟧) (D (v+1)))
  have he : (fun v => cert (m : ℚ⟦X⟧) (D (v+1)) * F 0 (v+1)) =
      (2 : ℚ) • col 0^2 + (6*(m:ℚ)-4) • col 0^3 +
      (5*(m:ℚ)^2-6*m+2) • col 0^4 := by
    funext v
    have hu := D_pole (u := v+1) (by omega)
    simp only [F_zero, cert, col, Nat.add_zero, Pi.add_apply, Pi.smul_apply, Pi.pow_apply,
      smul_eq_C_mul, map_ofNat, map_add, map_mul, map_sub, map_pow, map_natCast]
    generalize D (v+1) = x, pole (v+1) = y at hu ⊢
    calc
      _ = 2 * (x*y)^2 * y^2 + (6*(m:ℚ⟦X⟧)-4) * (x*y)*y^3 +
        (5*(m:ℚ⟦X⟧)^2-6*m+2)*y^4 := by ring
      _ = _ := by rw [hu]; ring
  rw [he]
  exact (proper 1).add_mem ((proper 1).add_mem
    ((proper 1).smul_mem _ (col_mem (by decide) (by decide) (by decide)))
    ((proper 1).smul_mem _ (col_mem (by decide) (by decide) (by decide))))
    ((proper 1).smul_mem _ (col_mem (by decide) (by decide) (by decide)))

/-- The boundary correction uses exactly the permitted pole positions. -/
theorem correction_mem (n : ℕ) : (fun v => correction n (v+1)) ∈ proper n := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    have h := (proper (n+1)).smul_mem (((n+1 : ℕ) : ℚ)⁻¹)
      ((proper (n+1)).add_mem ((proper (n+1)).smul_mem (-(4*((n+1 : ℕ) : ℚ)-2))
        (proper_mono n ih)) (cert_mem (n+1) n))
    convert h using 1
    funext v
    simp only [correction, Pi.smul_apply, Pi.add_apply, smul_eq_C_mul, map_neg, map_sub,
      map_mul, map_ofNat, map_natCast]

end OddZeta.Kernel

/-! ## The rational correction as a finite array (§2.3)

Both of the array indices start at zero. Index h labels a pole of order
h+1. The factorial scale accounts for the factor two in the certificate.
-/

namespace OddZeta.Kernel
open PowerSeries Finset

/-- Two-dimensional rational array. -/
abbrev ArrayQ := ℕ → ℕ → ℚ

/-- Evaluation with n poles, each of order at most four. -/
noncomputable def pf (n : ℕ) (a : ArrayQ) (u : ℕ) : ℚ⟦X⟧ :=
  ∑ i ∈ range n, ∑ h ∈ range 4, C (a i h) * pole (u+i) ^ (h+1)

/-- Pass from the span to one array for all abscissas. -/
theorem pf_exists (n : ℕ) (f : ℕ → ℚ⟦X⟧) (hf : (fun v => f (v+1)) ∈ proper n) :
    ∃ a : ArrayQ, (∀ i h, n ≤ i ∨ 4 ≤ h → a i h = 0) ∧
      ∀ u, 0 < u → f u = pf n a u := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hf
  let a : ArrayQ := fun i h =>
    if hi : i < n then if hh : h < 4 then c (⟨i,hi⟩,⟨h,hh⟩) else 0 else 0
  refine ⟨a, ?_, ?_⟩
  · intro i h hu
    unfold a
    split <;> [split; skip] <;> first | rfl | omega
  rintro (_ | v) hu
  · omega
  have e := (congrFun hc v).symm
  rw [Fintype.sum_prod_type] at e
  refine e.trans ?_
  let ev : Family →+ ℚ⟦X⟧ := ⟨⟨fun q => q v, rfl⟩, fun _ _ => rfl⟩
  change ev (∑ i : Fin n, ∑ h : Fin 4, c (i,h) • col i.val ^ (h.val+1)) = _
  simp only [map_sum]
  unfold pf
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro h _
  simp only [a, dite_eq_left i.isLt, dite_eq_left h.isLt, Fin.eta]
  exact smul_eq_C_mul _ _

/-- The correction array in the certificate. -/
noncomputable def L (n : ℕ) : ArrayQ :=
  Classical.choose (pf_exists n (correction n) (correction_mem n))

/-- The coefficients of the uncentered fourfold kernel. -/
noncomputable def A (n : ℕ) : ArrayQ :=
  Classical.choose (pf_exists (n+1) (F n) (F_mem n))

/-- The extra entries are fixed to zero. -/
theorem L_vanish (n i h : ℕ) (hi : n ≤ i ∨ 4 ≤ h) : L n i h = 0 :=
  (Classical.choose_spec (pf_exists n (correction n) (correction_mem n))).1 i h hi

/-- In particular the fifth order of the kernel has zero coefficient. -/
theorem A_vanish (n i h : ℕ) (hi : n+1 ≤ i ∨ 4 ≤ h) : A n i h = 0 :=
  (Classical.choose_spec (pf_exists (n+1) (F n) (F_mem n))).1 i h hi

/-- Expansion of the correction. -/
theorem correction_eq (n : ℕ) {u : ℕ} (hu : 0 < u) :
    correction n u = pf n (L n) u :=
  (Classical.choose_spec (pf_exists n (correction n) (correction_mem n))).2 u hu

/-- Expansion of the original rational function. -/
theorem F_eq (n : ℕ) {u : ℕ} (hu : 0 < u) : F n u = pf (n+1) (A n) u :=
  (Classical.choose_spec (pf_exists (n+1) (F n) (F_mem n))).2 u hu

/-- A coefficient of the normalized quotient with index h in 0,...,3. -/
noncomputable def U (n i h : ℕ) : ℚ := L n i h / (2 * h.factorial)

/-- The factorial ratio with k=s-3, h equal to one less than the pole order. -/
def beta (k h : ℕ) : ℚ := ((k+h).factorial : ℚ) / (k+2).factorial

/-- Factorial cancellation equating the analytic and rational normalizations. -/
theorem beta_U (k n i h : ℕ) :
    beta k h * U n i h = L n i h * ((h+k).choose h : ℚ) / scale k := by
  rw [beta, U, Nat.cast_choose ℚ (by omega : h ≤ h+k), Nat.add_sub_cancel_left,
    add_comm k h, Nat.factorial_succ (k+1), Nat.factorial_succ k, scale]
  push_cast
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hh : (h.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
  field_simp
  ring

/-- The exact double sum in the rational correction. -/
theorem edge_finite (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    edge k n u = ∑ i ∈ range n, ∑ h ∈ range 4,
      beta k h * U n i h / ((u+i : ℕ) : ℚ) ^ (k+h+1) := by
  rw [edge, correction_eq n hu, pf]
  simp only [map_sum, sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro h _
  rw [coeff_C_mul, pole_pow, beta_U, show h+1+k = k+h+1 by omega]
  ring

/-- The rational input from the polynomial construction. -/
noncomputable def c (k n u i : ℕ) : ℚ :=
  ∑ h ∈ range 4, beta k h * U n i h * ((u+i : ℕ) : ℚ)^2 / ((u+i : ℕ) : ℚ)^h

/-- Each correction changes precisely the assigned weight after division. -/
theorem edge_weights (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    edge k n u = ∑ i ∈ range n, c k n u i / ((u+i : ℕ) : ℚ) ^ (k+3) := by
  rw [edge_finite k n hu]
  apply sum_congr rfl
  intro i _
  rw [c, sum_div]
  apply sum_congr rfl
  intro h _
  have hpos : ((u+i : ℕ) : ℚ) ≠ 0 := by positivity
  rw [pow_add _ (k+h) 1, pow_add _ k h, pow_add _ k 3]
  field_simp

end OddZeta.Kernel

/-! ## The rectangle of rational approximations and its strict sign

The actual abscissa u is positive. The coefficient index k corresponds to
order k+3. The argument also works at k=0 as a discrete identity.
-/

namespace OddZeta.Kernel

open Finset Filter Topology

/-- Harmonic sum over positive integers up to u. -/
def H (s u : ℕ) : ℚ := ∑ j ∈ range u, 1 / ((j : ℚ)+1)^s

/-- The rational approximation with order k+3, start u and convolution order n. -/
noncomputable def R (k u n : ℕ) : ℚ := H (k+3) (u-1) - edge k n u / Z n

/-- The explicit finite formula for the rational approximation. -/
theorem R_finite (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    R k u n = H (k+3) (u-1) - (1 / Z n) *
      ∑ i ∈ range n, ∑ h ∈ range 4, beta k h * U n i h /
        ((u+i : ℕ) : ℚ) ^ (k+h+1) := by
  rw [R, edge_finite k n hu, div_mul_eq_mul_div, one_mul]

/-- The series for the normalized integral, with the centered derivative
implemented by ordinary Taylor coefficients of the rational kernel. -/
noncomputable def J (k u n : ℕ) : ℝ := ∑' j : ℕ, (term k n (u+j) : ℝ)

/-- The far boundary in the finite-difference identity tends to zero. -/
theorem edge_tendsto (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    Tendsto (fun j : ℕ => (edge k n (u+j) : ℝ)) atTop (𝓝 0) := by
  let f (i h j : ℕ) : ℝ :=
    ((beta k h * U n i h : ℚ) : ℝ) / ((u+j+i : ℕ) : ℝ) ^ (k+h+1)
  have he (i h : ℕ) : Tendsto (f i h) atTop (𝓝 0) := by
    have ha : Tendsto (fun j : ℕ => u+j+i) atTop atTop := by
      simpa only [Function.comp_def, add_comm u] using
        (tendsto_add_atTop_nat i).comp (tendsto_add_atTop_nat u)
    exact ((tendsto_pow_atTop (by omega : k+h+1 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp ha)).const_div_atTop _
  have hi (i : ℕ) : Tendsto (fun j => ∑ h ∈ range 4, f i h j) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using
      tendsto_finsetSum (f := f i) (a := fun _ => 0) (range 4) (fun h _ => he i h)
  have hh := tendsto_finsetSum (f := fun i j => ∑ h ∈ range 4, f i h j)
    (a := fun _ => 0) (range n) (fun i _ => hi i)
  rw [sum_const_zero] at hh
  refine hh.congr (fun j => ?_)
  rw [edge_finite k n (by omega : 0 < u+j)]
  simp only [f, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]

/-- Positive-index series tail starting at u. -/
theorem zeta_tail {s u : ℕ} (hs : 1 < s) (hu : 0 < u) :
    HasSum (fun j : ℕ => 1 / ((u+j : ℕ) : ℝ)^s) (zetaReal s - H s (u-1)) := by
  have he := (hasSum_nat_add_iff' (u-1)).mpr (zetaReal_summable hs).hasSum
  have h (j : ℕ) : ((j + (u-1) : ℕ) : ℝ) + 1 = ((u+j : ℕ) : ℝ) := by
    rw [← Nat.cast_add_one, show j+(u-1)+1 = u+j by omega]
  unfold H zetaReal
  rw [Rat.cast_sum]
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, h]
    using he

/-- Sum the centered derivative exactly. No geometric or Diophantine
hypothesis appears in this identity. -/
theorem J_hasSum (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    HasSum (fun j : ℕ => (term k n (u+j) : ℝ))
      ((Z n : ℝ) * (zetaReal (k+3) - R k u n)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => by
    exact_mod_cast (term_pos k n (u := u+j) (by omega)).le) _).mpr
  have hsum := ((zeta_tail (s := k+3) (by omega) hu).mul_left (Z n : ℝ)).tendsto_sum_nat
  have he := hsum.add (tendsto_const_nhds (x := (edge k n u : ℝ)) |>.sub
    (edge_tendsto k n hu))
  have hz : (Z n : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (Z_ne n)
  have hr : (Z n : ℝ) * (zetaReal (k+3) - R k u n) =
      (Z n : ℝ) * (zetaReal (k+3) - H (k+3) (u-1)) + ((edge k n u : ℝ)-0) := by
    rw [R, Rat.cast_sub, Rat.cast_div, sub_sub_eq_add_sub, add_sub_right_comm,
      mul_add, mul_div_cancel₀ _ hz, sub_zero]
  rw [hr]
  apply he.congr
  intro m
  let q : ℕ → ℝ := fun j => edge k n (u+j)
  have e : (edge k n u : ℝ) - (edge k n (u+m) : ℝ) = ∑ j ∈ range m, (q j - q (j+1)) := by
    rw [sum_range_sub']
    rfl
  rw [e, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [term_eq k n (by omega : 0 < u+j)]
  simp only [q, Nat.add_assoc, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
    Rat.cast_one, Rat.cast_pow, Rat.cast_natCast]
  ring

/-- The rectangle identity. -/
theorem rectangle (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    J k u n = (Z n : ℝ) * (zetaReal (k+3) - R k u n) :=
  (J_hasSum k n hu).tsum_eq

/-- Strict positivity for every degree and every positive start. -/
theorem J_pos (k n : ℕ) {u : ℕ} (hu : 0 < u) : 0 < J k u n := by
  exact (J_hasSum k n hu).summable.tsum_pos
    (fun j => by exact_mod_cast (term_pos k n (u := u+j) (by omega)).le)
    0 (by exact_mod_cast term_pos k n (u := u+0) hu)

/-- In particular no member of the rectangle equals its target. -/
theorem R_ne (k n : ℕ) {u : ℕ} (hu : 0 < u) : (R k u n : ℝ) ≠ zetaReal (k+3) := by
  intro h
  have hp := J_pos k n hu
  rw [rectangle _ _ hu, h, sub_self, mul_zero] at hp
  exact (lt_irrefl _) hp

end OddZeta.Kernel

/-! ## Period theorems for the actual rational approximation family -/

namespace OddZeta.Kernel
open PrimeLogs

/-- The mixed family after replacing each selected odd value by the actual
normalized error. The start and convolution order may depend on the index.
No free rational approximation is supplied to this theorem. -/
theorem joint_errors {T : RowTheory Gamma ℚ_[2]} (E : GeometricInput T) (test : T.FixedLine)
    {P S : Type} {p : P → Nat.Primes} {s : S → Order} (hp : Function.Injective p)
    (hs : Function.Injective s) (u n : S → ℕ) (hu : ∀ i, 0 < u i) (replaceTwo : Bool) :
    AlgebraicIndependent AlgNumbers (fun j : Option (P ⊕ S) =>
      ((j.elim Real.pi (Sum.elim (fun i => logValue replaceTwo (p i))
        (fun i => J ((s i).val - 3) (u i) (n i)))) : ℂ)) := by
  let k := fun i => (s i).val - 3
  have h := E.change test hp hs (fun i => Z (n i)) (fun i => R (k i) (u i) (n i))
    (fun i => Z_ne (n i)) replaceTwo
  have he (i : S) : k i + 3 = (s i).val := by
    obtain ⟨a, b⟩ := (s i).property
    obtain ⟨m, hm⟩ := b
    unfold k
    omega
  convert h using 1
  funext j
  rcases j with (_ | (i | i))
  · rfl
  · rfl
  · change (J (k i) (u i) (n i) : ℂ) = _
    rw [rectangle _ _ (hu i), he]
    simp

/-- Transcendence of every normalized error at order seven. The proof uses
the column of the individual system directly. -/
theorem seven_errors {T : RowTheory Gamma ℚ_[2]} (E : GeometricInput T) (test : T.FixedLine)
    (n : ℕ) {u : ℕ} (hu : 0 < u) : Transcendental ℚ (J 4 u n) := by
  let s : Order := ⟨7, by decide, ⟨3, rfl⟩⟩
  apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  change Transcendental ℚ (J 4 u n : ℂ)
  rw [rectangle _ _ hu, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ratCast,
    Complex.ofReal_ratCast, zetaReal_eq (by decide)]
  exact E.data.shifted_column test s (Z n) (R 4 u n) (Z_ne n)

end OddZeta.Kernel

/-! ## Uniqueness of the partial fractions, including any constant

A formal identity at one positive abscissa is cleared in the polynomial
ring. Evaluation at the poles then extracts the highest coefficient of
each principal part. -/

namespace OddZeta.Kernel
open PowerSeries Finset

/-- The linear factor of the i-th pole at abscissa 1, as a polynomial. -/
noncomputable def fac (i : ℕ) : Polynomial ℚ :=
  Polynomial.C ((1+i : ℕ) : ℚ) - Polynomial.X

/-- Polynomial denominator with pole set s and common multiplicity d. -/
noncomputable def denom (s : Finset ℕ) (d : ℕ) : Polynomial ℚ :=
  ∏ i ∈ s, fac i ^ d

/-- Inclusion into formal series. -/
noncomputable def embed : Polynomial ℚ →+* ℚ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom

/-- The inclusion keeps the linear factor. -/
theorem embed_fac (i : ℕ) : embed (fac i) = D (1+i) := by
  rw [fac, map_sub]
  change ((Polynomial.C _ : Polynomial ℚ) : ℚ⟦X⟧) - ((Polynomial.X : Polynomial ℚ) : ℚ⟦X⟧) = _
  rw [Polynomial.coe_C, Polynomial.coe_X, D]

/-- Removing one denominator factor. -/
theorem denom_factor {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (d : ℕ) :
    denom s d = denom (s.erase i) d * fac i ^ d := by
  exact (prod_erase_mul _ _ hi).symm

/-- The value away from all poles is nonzero. -/
theorem denom_ne {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (d : ℕ) :
    (denom s d).eval ((1+i : ℕ) : ℚ) ≠ 0 := by
  rw [denom, Polynomial.eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  rw [Polynomial.eval_pow, fac, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  apply pow_ne_zero
  apply sub_ne_zero.mpr
  intro h
  have he := Nat.cast_injective (R := ℚ) h
  exact hi ((Nat.add_left_cancel he) ▸ hj)

/-- Denominator evaluation at an included pole. -/
theorem denom_zero {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (d : ℕ) :
    (denom s (d+1)).eval ((1+i : ℕ) : ℚ) = 0 := by
  rw [denom_factor hi, Polynomial.eval_mul, Polynomial.eval_pow, fac,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_self,
    zero_pow (Nat.succ_ne_zero _), mul_zero]

/-- A variable-order fraction, using zero-based pole order h. -/
noncomputable def pfAt (n d : ℕ) (a : ArrayQ) : ℚ⟦X⟧ :=
  ∑ i ∈ range n, ∑ h ∈ range d, C (a i h) * pole (1+i) ^ (h+1)

/-- The cleared polynomial for one summand under common multiplicity d+1. -/
noncomputable def numerator (n d i h : ℕ) (a : ArrayQ) : Polynomial ℚ :=
  Polynomial.C (a i h) * denom ((range n).erase i) (d+1) * fac i ^ (d-h)

/-- Each individual denominator clears in the formal series ring. -/
theorem clear_one {n d i h : ℕ} (hi : i ∈ range n) (hh : h ≤ d) (a : ArrayQ) :
    embed (numerator n d i h a) =
      embed (denom (range n) (d+1)) * (C (a i h) * pole (1+i) ^ (h+1)) := by
  have e : embed (Polynomial.C (a i h)) = C (a i h) := Polynomial.coe_C _
  rw [numerator, denom_factor hi, map_mul, map_mul, e, map_pow, map_mul, map_pow, embed_fac]
  have ht : D (1+i) ^ (d+1) * pole (1+i) ^ (h+1) = D (1+i) ^ (d-h) := by
    rw [show d+1 = d-h+(h+1) by omega, pow_add, mul_assoc, ← mul_pow,
      D_pole (by omega), one_pow, mul_one]
  rw [← ht]
  ring

/-- The highest coefficient of a vanishing combination must vanish at
every one of the possible poles. -/
theorem highest_zero {n d : ℕ} {c : ℚ} {a : ArrayQ}
    (he : C c + pfAt n (d+1) a = 0) (i : ℕ) (hi : i ∈ range n) : a i d = 0 := by
  let P := Polynomial.C c * denom (range n) (d+1) +
    ∑ j ∈ range n, ∑ h ∈ range (d+1), numerator n d j h a
  have hemb : embed P = 0 := by
    have h : embed (Polynomial.C c) = C c := Polynomial.coe_C _
    unfold P
    rw [map_add, map_mul, h, map_sum, ← mul_zero (embed (denom (range n) (d+1))), ← he,
      mul_add, mul_comm (C c)]
    congr 1
    rw [pfAt, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [map_sum, mul_sum]
    exact sum_congr rfl (fun h hh => clear_one hj (Nat.le_of_lt_succ (mem_range.mp hh)) a)
  have hP : P = 0 := Polynomial.coe_injective ℚ (by
    change embed P = embed 0
    rw [hemb, map_zero])
  let y := ((1+i : ℕ) : ℚ)
  have heval : P.eval y = 0 := by rw [hP, Polynomial.eval_zero]
  unfold P y at heval
  rw [Polynomial.eval_add, Polynomial.eval_mul, denom_zero hi, mul_zero, zero_add,
    Polynomial.eval_finsetSum, sum_eq_single_of_mem i hi] at heval
  · rw [Polynomial.eval_finsetSum, sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_self d))]
      at heval
    · rw [numerator, Nat.sub_self, pow_zero, mul_one, Polynomial.eval_mul,
        Polynomial.eval_C] at heval
      exact (mul_eq_zero.mp heval).resolve_right (denom_ne (notMem_erase i _) _)
    · intro h hh hd
      have hlt := mem_range.mp hh
      rw [numerator, Polynomial.eval_mul, Polynomial.eval_pow, fac,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_self,
        zero_pow (by omega : d-h ≠ 0), mul_zero]
  · intro j _ hj
    rw [Polynomial.eval_finsetSum]
    apply sum_eq_zero
    intro h _
    rw [numerator, Polynomial.eval_mul, Polynomial.eval_mul,
      denom_zero (mem_erase.mpr ⟨Ne.symm hj,hi⟩), mul_zero, zero_mul]

/-- Uniqueness including all lower pole orders. -/
theorem pf_zero {n d : ℕ} {c : ℚ} {a : ArrayQ}
    (he : C c + pfAt n d a = 0) : c = 0 ∧ ∀ i < n, ∀ h < d, a i h = 0 := by
  induction d with
  | zero =>
    have h : C c = (0 : ℚ⟦X⟧) := by simpa [pfAt] using he
    exact ⟨C_injective (h.trans (map_zero C).symm), by simp⟩
  | succ d ih =>
    have ht := highest_zero he
    have e : pfAt n (d+1) a = pfAt n d a := by
      apply sum_congr rfl
      intro i hi
      rw [sum_range_succ, ht i hi, map_zero, zero_mul, add_zero]
    obtain ⟨hc, ha⟩ := ih (by rwa [e] at he)
    refine ⟨hc, ?_⟩
    intro i hi h hh
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hh) with hl | rfl
    · exact ha i hi h hl
    · exact ht i (mem_range.mpr hi)

/-- Uniqueness at order four. -/
theorem pf_unique {n : ℕ} {c : ℚ} {a b : ArrayQ}
    (he : C c + pf n a 1 = pf n b 1) : c = 0 ∧ ∀ i < n, ∀ h < 4, a i h = b i h := by
  have h : C c + pfAt n 4 (fun i h => a i h - b i h) = 0 := by
    simp only [pfAt, map_sub, sub_mul, sum_sub_distrib]
    change C c + (pf n a 1 - pf n b 1) = 0
    rw [← add_sub_assoc, he, sub_self]
  obtain ⟨hc, hz⟩ := pf_zero h
  exact ⟨hc, fun i hi j hj => sub_eq_zero.mp (hz i hi j hj)⟩

end OddZeta.Kernel

/-! ## Recovering the centered-derivative coefficients (§2)

The same rational kernel is expanded in two ways. First multiply the
original partial fractions by the linear factor. Then expand the
telescope. Uniqueness identifies the quotient, including its top coefficient.
-/

namespace OddZeta.Kernel
open PowerSeries Finset

/-- Principal coefficients of twice the centered derivative before dividing by h!. -/
noncomputable def center (n : ℕ) : ArrayQ := fun i h =>
  2 * A n i (h+1) + ((n : ℚ) - 2*i) * A n i h

/-- Multiplication by the centering factor at one pole. -/
theorem center_one (n i h u : ℕ) (hu : 0 < u) :
    (2 * D u + n) * (C (A n i h) * pole (u+i) ^ (h+1)) =
    C (2 * A n i h) * pole (u+i)^h +
      C (((n : ℚ) - 2*i) * A n i h) * pole (u+i) ^ (h+1) := by
  have e : D u = D (u+i) - i := by rw [D_add, add_sub_cancel_right]
  rw [e, pow_succ, map_mul, map_ofNat, map_mul, map_sub, map_natCast, map_mul, map_ofNat,
    map_natCast]
  linear_combination (2 * C (A n i h) * pole (u+i)^h) *
    D_pole (by omega : 0 < u+i)

/-- Include the constant left by the simple pole, then shift the order. -/
theorem center_row (n i u : ℕ) (hu : 0 < u) :
    (2 * D u + n) * (∑ h ∈ range 4, C (A n i h) * pole (u+i) ^ (h+1)) =
      C (2 * A n i 0) + ∑ h ∈ range 4, C (center n i h) * pole (u+i) ^ (h+1) := by
  rw [mul_sum]
  simp only [center_one n i _ u hu, center, map_add, add_mul, sum_add_distrib]
  let f := fun h => C (2 * A n i h) * pole (u+i)^h
  have e := sum_range_succ' f 4
  rw [sum_range_succ] at e
  have hz : f 4 = 0 := by
    simp only [f, A_vanish n i 4 (Or.inr le_rfl), mul_zero, map_zero, zero_mul]
  rw [hz, add_zero] at e
  unfold f at e
  rw [pow_zero, mul_one] at e
  rw [e]
  ac_rfl

/-- First expansion of twice the centered kernel. -/
theorem centered_pf (n : ℕ) {u : ℕ} (hu : 0 < u) :
    G n u = C (∑ i ∈ range (n+1), 2 * A n i 0) + pf (n+1) (center n) u := by
  rw [G, F_eq n hu, pf, mul_sum]
  simp only [center_row n _ u hu, sum_add_distrib, map_sum, pf]

/-- Backward shift with the zero boundary at the left endpoint. -/
def back (a : ArrayQ) : ArrayQ
  | 0, _ => 0
  | i+1, h => a i h

/-- The surviving coefficient. -/
def atom (n : ℕ) : ArrayQ := fun i h => if i = 0 ∧ h = 2 then 4 * Z n else 0

/-- The second expansion is one cubic pole and the forward difference. -/
noncomputable def difference (n : ℕ) : ArrayQ :=
  fun i h => atom n i h + L n i h - back (L n) i h

/-- The atom contributes a single cubic pole. -/
theorem atom_pf (n u : ℕ) : pf (n+1) (atom n) u = C (4 * Z n) * pole u ^ 3 := by
  rw [pf, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _))]
  · rw [sum_eq_single_of_mem 2 (mem_range.mpr (by decide : 2 < 4))]
    · simp [atom]
    · intro h _ hh
      simp [atom, hh]
  · intro i _ hi
    simp [atom, hi]

/-- Extra coefficient at the right is zero. -/
theorem extend_pf (n u : ℕ) : pf (n+1) (L n) u = pf n (L n) u := by
  simp [pf, sum_range_succ (n := n), L_vanish n n _ (Or.inl le_rfl)]

/-- Extra coefficient at the left shifts the evaluation point. -/
theorem back_pf (n u : ℕ) (a : ArrayQ) : pf (n+1) (back a) u = pf n a (u+1) := by
  unfold pf
  rw [sum_range_succ']
  simp [back, Nat.add_right_comm u 1, Nat.add_assoc]

/-- Second expansion of twice the centered kernel. -/
theorem difference_pf (n : ℕ) {u : ℕ} (hu : 0 < u) :
    G n u = pf (n+1) (difference n) u := by
  rw [telescope n hu, correction_eq n hu, correction_eq n (Nat.succ_pos u),
    ← atom_pf n u, ← extend_pf n u, ← back_pf n u]
  simp only [pf, difference, map_sub, map_add, sub_mul, add_mul, sum_sub_distrib,
    sum_add_distrib]

/-- Identification of the two arrays, and vanishing of the polynomial part. -/
theorem center_eq (n : ℕ) :
    (∑ i ∈ range (n+1), 2 * A n i 0) = 0 ∧
      ∀ i < n+1, ∀ h < 4, center n i h = difference n i h :=
  pf_unique ((centered_pf n (u := 1) (by decide)).symm.trans (difference_pf n (by decide)))

end OddZeta.Kernel

/-! ## The actual polynomial endpoint and quotient (§2)

The array index h corresponds to V_h, W_(h+1) and U_(h+1) in the paper.
-/

namespace OddZeta.Kernel
open Polynomial Finset

/-- Finite coefficient polynomial. -/
noncomputable def poly (n : ℕ) (a : ℕ → ℚ) : ℚ[X] :=
  ∑ i ∈ range n, C (a i) * X ^ i

/-- The polynomial realizes all the supplied coefficients when padded by zero. -/
theorem poly_coeff (n : ℕ) (a : ℕ → ℚ) (ha : ∀ i, n ≤ i → a i = 0) (i : ℕ) :
    (poly n a).coeff i = a i := by
  rw [poly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : i < n
  · simp [h]
  · simp [h, ha i (le_of_not_gt h)]

/-- Kernel polynomial in the inverse Laplace expansion. -/
noncomputable def V (n h : ℕ) : ℚ[X] :=
  poly (n+1) fun i => A n i h / h.factorial

/-- Centered derivative, with the pole order shifted by one. -/
noncomputable def W (n h : ℕ) : ℚ[X] :=
  C ((h+1 : ℕ) : ℚ) * V n (h+1) + (C ((n : ℚ)/2) * V n h - X * derivative (V n h))

/-- The quotient polynomial from the correction array. -/
noncomputable def quotient (n h : ℕ) : ℚ[X] :=
  poly n (fun i => U n i h)

/-- The kernel polynomial has the factorial-scaled coefficients. -/
theorem V_coeff (n h i : ℕ) : (V n h).coeff i = A n i h / h.factorial :=
  poly_coeff _ _ (fun j hj => by rw [A_vanish n j h (Or.inl hj), zero_div]) i

/-- Terms above the maximal order do not contribute. -/
theorem V_four (n : ℕ) : V n 4 = 0 := by
  ext i
  rw [V_coeff, A_vanish n i 4 (Or.inr le_rfl), zero_div, coeff_zero]

/-- The polynomial quotient has precisely the correction coefficients. -/
theorem quotient_coeff (n h i : ℕ) : (quotient n h).coeff i = U n i h :=
  poly_coeff _ _ (fun j hj => by rw [U, L_vanish n j h (Or.inl hj), zero_div]) i

/-- Euler operator on coefficients, including degree zero. -/
theorem euler_coeff (p : ℚ[X]) (i : ℕ) :
    (X * derivative p).coeff i = p.coeff i * i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

/-- The factor two in G and the factorials in V give precisely W. -/
theorem W_coeff (n h i : ℕ) :
    (W n h).coeff i = center n i h / (2 * h.factorial) := by
  rw [W, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, euler_coeff, V_coeff, V_coeff,
    center, Nat.factorial_succ, Nat.cast_mul]
  have hh : (h.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
  have h1 : ((h+1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- At the boundary, the shifted array is zero outside its assigned range. -/
theorem center_difference (n i h : ℕ) (hh : h < 4) :
    center n i h = difference n i h := by
  by_cases hi : i < n+1
  · exact (center_eq n).2 i hi h hh
  cases i with
  | zero => omega
  | succ i =>
    simp [center, A_vanish n (i+1) _ (Or.inl (by omega)), difference, atom, back,
      L_vanish n (i+1) h (Or.inl (by omega)), L_vanish n i h (Or.inl (by omega))]

/-- The isolated coefficient after factorial normalization. -/
theorem atom_scaled (n i h : ℕ) :
    atom n i h / (2 * h.factorial) = (C (if h = 2 then Z n else 0)).coeff i := by
  rw [coeff_C]
  by_cases hi : i = 0
  · subst i
    by_cases hh : h = 2
    · subst h
      norm_num [atom, Nat.factorial]
    · simp [atom, hh]
  · simp [atom, hi]

/-- The backward shift is precisely multiplication by X. -/
theorem quotient_shift (n i h : ℕ) :
    (X * quotient n h).coeff i = back (L n) i h / (2 * h.factorial) := by
  cases i with
  | zero => simp [back]
  | succ i => rw [coeff_X_mul, quotient_coeff, U, back]

/-- Division before evaluation, derived by the rational certificate. -/
theorem W_decomp (n h : ℕ) (hh : h < 4) :
    W n h = C (if h = 2 then Z n else 0) + (1-X) * quotient n h := by
  ext i
  rw [W_coeff, center_difference n i h hh, difference, sub_div, add_div, atom_scaled,
    sub_mul, one_mul, coeff_add, coeff_sub, quotient_coeff, U, quotient_shift]
  ring

/-- The only surviving coefficient is W₃(1) in the one-based notation. -/
theorem endpoint (n h : ℕ) (hh : h < 4) :
    (W n h).eval 1 = if h = 2 then Z n else 0 := by
  rw [W_decomp n h hh]
  simp

/-- The polynomial quotient identity with the actual endpoint. -/
theorem quotient_eq (n h : ℕ) (hh : h < 4) :
    W n h - C ((W n h).eval 1) = (1-X) * quotient n h := by
  rw [endpoint n h hh, W_decomp n h hh, add_sub_cancel_left]

end OddZeta.Kernel

/-! ## The actual fixed-quotient input and the exact sum (§2)

Here k = s - 3 and the coefficient extracted in Euclidean division
has index u + n - 2. The harmonic functional is evaluated on the
original polynomial over the rationals.
-/

namespace OddZeta.Kernel
open Polynomial Finset

/-- The polynomial fed to the reversed-kernel quotient. -/
noncomputable def input (k u n : ℕ) : ℚ[X] :=
  C (Z n) * X^(u-1) + (1-X) *
    ∑ i ∈ range n, C (c k n u i) * X^(u-1+i)

/-- Its degree bound for the prescribed quotient index. -/
theorem input_degree (k : ℕ) {u n : ℕ} (hu : 0 < u) (hn : 0 < n) :
    (input k u n).natDegree ≤ u+n-2+1 := by
  unfold input
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_C_mul_X_pow_le _ _).trans (by omega)) ?_
  apply natDegree_mul_le.trans
  have hd : (1-X : ℚ[X]).natDegree ≤ 1 := by
    simpa using (natDegree_sub_le (1 : ℚ[X]) X)
  refine (Nat.add_le_add hd
    (natDegree_sum_le_of_forall_le _ (n := u+n-2) _ ?_)).trans (by omega)
  intro i hi
  rw [mem_range] at hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- The exact endpoint coefficient for the reversed kernel. -/
theorem input_eval (k u n : ℕ) : (input k u n).eval 1 = Z n := by simp [input]

/-- Arbitrary scalar weight on the coefficients up to degree d-1. -/
noncomputable def moment (d : ℕ) (f : ℕ → ℚ) : ℚ[X] →+ ℚ where
  toFun p := ∑ i ∈ range d, p.coeff i * f i
  map_zero' := by simp
  map_add' p q := by simp [add_mul, sum_add_distrib]

/-- Value on one monomial. -/
theorem moment_mono {d j : ℕ} (f : ℕ → ℚ) (b : ℚ) (hj : j < d) :
    moment d f (C b * X^j) = b * f j := by
  change (∑ i ∈ range d, _ * f i) = _
  simp [ite_mul, hj]

/-- Multiplication by 1-X takes a difference of neighboring moments. -/
theorem moment_diff {d j : ℕ} (f : ℕ → ℚ) (b : ℚ) (hj : j+1 < d) :
    moment d f ((1-X) * (C b * X^j)) = b * (f j - f (j+1)) := by
  rw [sub_mul, one_mul, show X * (C b * X^j) = C b * X^(j+1) by rw [pow_succ]; ring,
    map_sub, moment_mono f b (by omega), moment_mono f b hj, mul_sub]

/-- A uniform formula for all linear statistics of this input. -/
theorem moment_input (k : ℕ) {u : ℕ} (n : ℕ) (hu : 0 < u) (f : ℕ → ℚ) :
    moment (u+n-2+2) f (input k u n) =
      Z n * f (u-1) + ∑ i ∈ range n,
        c k n u i * (f (u-1+i) - f (u-1+i+1)) := by
  rw [input, mul_sum, map_add, moment_mono f _ (by omega), map_sum]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  exact moment_diff f _ (by omega)

/-- The total coefficient equals the signed half central binomial. -/
theorem mass_input (k : ℕ) {u : ℕ} (n : ℕ) (hu : 0 < u) :
    (∑ i ∈ range (u+n-2+2), (input k u n).coeff i) = Z n := by
  simpa [moment] using moment_input k n hu (fun _ => 1)

/-- The harmonic moment equals exactly Z_n R, with no truncation error. -/
theorem harmonic_input (k : ℕ) {u : ℕ} (n : ℕ) (hu : 0 < u) :
    (∑ i ∈ range (u+n-2+2), (input k u n).coeff i * H (k+3) i) = Z n * R k u n := by
  change moment _ _ _ = _
  rw [moment_input k n hu, R, mul_sub, mul_div_cancel₀ _ (Z_ne n), edge_weights k n hu,
    sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [H, H, sum_range_succ, show ((u+i : ℕ) : ℚ) =
    ((u-1+i : ℕ) : ℚ)+1 by rw [← Nat.cast_succ, show (u-1+i).succ = u+i by omega]]
  ring

/-- Coefficients of the exact polynomial after scalar extension. -/
noncomputable def inputReal (k u n i : ℕ) : ℝ := (input k u n).coeff i

/-- Long division of the actual polynomial produces the positive error J.
In the finite sums the remainder is retained by 'finite_division'. -/
theorem quotient_actual (k : ℕ) {u : ℕ} (n : ℕ) (hu : 0 < u) :
    HasSum (fun j : ℕ =>
      ((kernel (inputReal k u n) (u+n-2) * (C (1 / ((j : ℝ)+1)^(k+3)) * X^j)) /ₘ
        (X - C 1)).coeff (u+n-2)) (J k u n) := by
  have e := quotient_zeta_series (k+3) (by omega) (inputReal k u n) (u+n-2)
  dsimp only at e
  have m := congrArg (Rat.cast : ℚ → ℝ) (mass_input k n hu)
  have h := congrArg (Rat.cast : ℚ → ℝ) (harmonic_input k n hu)
  unfold H at h
  push_cast at m h
  unfold inputReal at e
  rw [m, h, ← mul_sub] at e
  rw [rectangle k n hu]
  exact e

end OddZeta.Kernel

#lint+ docBlameThm
