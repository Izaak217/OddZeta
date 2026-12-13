module

import Batteries.Tactic.Lint
public import OddZeta.Fractions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.NormNum

/-! # OddZeta.Arithmetic · v0.2.0 -/

@[expose] public section

/-! ## The integral grid denominator (§§1, 4, 5) -/

namespace OddZeta.Kernel

/-- The positive denominator used to correct a diagonal row. -/
def gridSize (n : ℕ) : ℕ := n^4 * n.centralBinom^5 / 2

/-- The division by two has no remainder. -/
theorem gridSize_twice (n : ℕ) : 2 * gridSize n = n^4 * n.centralBinom^5 := by
  rw [gridSize, Nat.mul_div_cancel']
  cases n with
  | zero => simp
  | succ n =>
    exact dvd_mul_of_dvd_right
      (dvd_pow (Nat.two_dvd_centralBinom_of_one_le (Nat.succ_pos n)) (by decide)) _

/-- The grid has a positive integral denominator. -/
theorem gridSize_pos {n : ℕ} (hn : 0 < n) : 0 < gridSize n := by
  have hc := Nat.centralBinom_pos n
  have he : 0 < 2 * gridSize n := by rw [gridSize_twice]; positivity
  omega

/-- Value of the grid denominator after extension to the reals. -/
theorem gridSize_real (n : ℕ) :
    (gridSize n : ℝ) = (n : ℝ)^4 / 2 * (n.centralBinom : ℝ)^5 := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (gridSize_twice n)
  push_cast at h
  linarith

end OddZeta.Kernel

/-! ## Principal coefficients at all four orders (§2)

Clear denominators once in the polynomial ring. Translate to a pole,
then multiply by a product of ordinary geometric series to read the
four principal coefficients. The sign is that of the local variable
v = u + i, as in the paper.
-/

namespace OddZeta.Kernel.Den
open PowerSeries Finset

/-- A geometric series with ratio a times the formal variable. -/
noncomputable def geom (a : ℚ) : ℚ⟦X⟧ := mk (fun j => a^j)

/-- The local coordinate removes an individual factor except for its constant. -/
theorem geom_cancel (a : ℚ) (ha : a ≠ 0) :
    (C a + X) * geom ((-a)⁻¹) = C a := by
  ext j
  rw [add_mul, map_add, coeff_C_mul]
  cases j with
  | zero => rw [coeff_zero_X_mul, geom, coeff_mk, pow_zero, mul_one, add_zero, coeff_zero_C]
  | succ j =>
    rw [coeff_succ_X_mul, coeff_succ_C, geom, coeff_mk, coeff_mk, pow_succ]
    field_simp
    ring

/-- Product of all inverse linear factors at pole i, normalized to constant one. -/
noncomputable def regular (n i : ℕ) : ℚ⟦X⟧ :=
  ∏ j ∈ (range (n+1)).erase i, geom ((-((j : ℚ)-i))⁻¹) ^ 4

/-- Product of the fourth powers of all the differences from pole i. -/
noncomputable def leading (n i : ℕ) : ℚ :=
  ∏ j ∈ (range (n+1)).erase i, ((j : ℚ)-i)^4

/-- The constant from the two factorials on either side of the pole. -/
theorem leading_eq (n i : ℕ) (hi : i ≤ n) :
    leading n i = ((i.factorial : ℚ) * (n-i).factorial)^4 := by
  let f := fun j : ℕ => if j = i then (1 : ℚ) else ((j : ℚ)-i)^4
  have hold : leading n i = ∏ j ∈ range (n+1), f j := by
    rw [← prod_erase_mul _ f (mem_range.mpr (Nat.lt_succ_of_le hi)), show f i = 1 by simp [f],
      mul_one]
    exact prod_congr rfl (fun j hj => by simp only [f, ite_eq_right (mem_erase.mp hj).1])
  have left : (∏ j ∈ range i, f j) = (i.factorial : ℚ)^4 := by
    rw [← prod_range_reflect f, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
      ← prod_pow]
    apply prod_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show f (i-1-j) = (((i-1-j : ℕ) : ℚ)-i)^4 by simp [f, show i-1-j ≠ i by omega],
      Nat.cast_sub (by omega : j ≤ i-1), Nat.cast_sub (by omega : 1 ≤ i)]
    push_cast
    ring
  have right : (∏ j ∈ range (n-i), f (i+(j+1))) = ((n-i).factorial : ℚ)^4 := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, ← prod_pow]
    apply prod_congr rfl
    intro j _
    simp [f]
  rw [hold, show n+1 = i + (n-i+1) by omega, prod_range_add,
    prod_range_succ', left, right, add_zero, show f i = 1 by simp [f], mul_one, mul_pow]

/-- The leading constant is nonzero. -/
theorem leading_ne (n i : ℕ) (hi : i ≤ n) : leading n i ≠ 0 := by
  rw [leading_eq n i hi]
  exact pow_ne_zero _ (mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n-i))))

/-- Quotient of the two factorial powers at a pole. -/
theorem leading_choose (n i : ℕ) (hi : i ≤ n) :
    (n.factorial : ℚ)^4 = (n.choose i : ℚ)^4 * leading n i := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_factorial_mul_factorial hi)
  rw [Nat.cast_mul, Nat.cast_mul, mul_assoc] at h
  rw [leading_eq n i hi, ← mul_pow, h]

/-- The polynomial identity before expansion at a pole. -/
theorem factorial_identity (n : ℕ) :
    embed (denom (range (n+1)) 4) * F n 1 = C ((n.factorial : ℚ)^4) := by
  induction n with
  | zero =>
    rw [denom, prod_range_succ, prod_range_zero, one_mul, map_pow, embed_fac, F_zero,
      ← mul_pow, D_pole (by omega)]
    simp
  | succ n ih =>
    have he : denom (range (n+1+1)) 4 = denom (range (n+1)) 4 * fac (n+1)^4 :=
      prod_range_succ _ _
    rw [he, map_mul, map_pow, embed_fac, mul_assoc, F_last n 1,
      mul_left_comm, ih, Nat.factorial_succ, Nat.cast_mul, mul_pow, map_mul, map_pow,
      map_natCast, map_pow, map_natCast]

/-- An exact polynomial identity for all of the principal parts at once. -/
theorem cleared (n : ℕ) :
    Polynomial.C ((n.factorial : ℚ)^4) =
      ∑ j ∈ range (n+1), ∑ h ∈ range 4, numerator (n+1) 3 j h (A n) := by
  apply Polynomial.coe_injective ℚ
  change embed (Polynomial.C ((n.factorial : ℚ)^4)) =
    embed (∑ j ∈ range (n+1), ∑ h ∈ range 4, numerator (n+1) 3 j h (A n))
  have hc : embed (Polynomial.C ((n.factorial : ℚ)^4)) = C ((n.factorial : ℚ)^4) :=
    Polynomial.coe_C _
  rw [hc, ← factorial_identity, F_eq n (by decide : 0 < 1), pf, mul_sum, map_sum]
  apply sum_congr rfl
  intro j hj
  rw [map_sum, mul_sum]
  exact sum_congr rfl (fun h hh => (clear_one hj (Nat.le_of_lt_succ (mem_range.mp hh)) _).symm)

/-- Substitution X ↦ 1 + i - X, hence fac i ↦ X. -/
noncomputable def atPole (i : ℕ) : Polynomial ℚ →+* ℚ⟦X⟧ :=
  Polynomial.eval₂RingHom C (D (1+i))

/-- Constants are preserved under the shift. -/
theorem atPole_C (i : ℕ) (a : ℚ) : atPole i (Polynomial.C a) = C a :=
  Polynomial.eval₂_C _ _

/-- The linear factors after shifting. -/
theorem atPole_fac (i j : ℕ) : atPole i (fac j) = C ((j : ℚ)-i) + X := by
  have e : atPole i Polynomial.X = D (1+i) := Polynomial.eval₂_X _ _
  rw [fac, map_sub, atPole_C, e, D, Nat.cast_add, Nat.cast_add,
    map_add, map_add, map_sub]
  ring

/-- The distinguished linear factor. -/
theorem atPole_self (i : ℕ) : atPole i (fac i) = X := by
  rw [atPole_fac, sub_self, map_zero, zero_add]

/-- The regular series exactly inverts all linear factors away from the chosen pole. -/
theorem regular_cancel (n i : ℕ) :
    atPole i (denom ((range (n+1)).erase i) 4) * regular n i = C (leading n i) := by
  rw [denom, map_prod, regular, ← prod_mul_distrib, leading, map_prod]
  apply prod_congr rfl
  intro j hj
  rw [map_pow, atPole_fac, ← mul_pow, geom_cancel _ (sub_ne_zero.mpr
    (Nat.cast_injective.ne (mem_erase.mp hj).1)), map_pow]

/-- At any other pole the numerator still contains the fourth power of the
distinguished factor. It cannot affect the first four coefficients. -/
theorem other_zero (n i j h k : ℕ) (hi : i ≤ n) (hne : j ≠ i) (hk : k < 4) :
    coeff k (atPole i (numerator (n+1) 3 j h (A n)) * regular n i) = 0 := by
  have hh : i ∈ (range (n+1)).erase j :=
    mem_erase.mpr ⟨hne.symm,mem_range.mpr (Nat.lt_succ_of_le hi)⟩
  rw [numerator, denom_factor hh, map_mul (atPole i), map_mul (atPole i), map_mul (atPole i),
    map_pow (atPole i) (fac i), atPole_self]
  have he : ∀ a b c d : ℚ⟦X⟧,
      a * (b * X^(3+1)) * c * d = X^4 * (a*b*c*d) := by intros; ring
  rw [he, coeff_X_pow_mul', ite_eq_right (Nat.not_le.mpr hk)]

/-- The distinguished numerator after the regular factors are canceled. -/
theorem same_term (n i h k : ℕ) :
    coeff k (atPole i (numerator (n+1) 3 i h (A n)) * regular n i) =
      if k = 3-h then A n i h * leading n i else 0 := by
  rw [numerator, map_mul (atPole i), map_mul (atPole i), map_pow (atPole i), atPole_self, atPole_C,
    mul_right_comm _ (X^(3-h)), mul_assoc _ _ (regular n i), regular_cancel,
    ← map_mul, coeff_C_mul_X_pow]

/-- Formula G of the paper, with a zero-based pole index. -/
theorem principal (n i h : ℕ) (hi : i ≤ n) (hh : h < 4) :
    A n i h = (n.choose i : ℚ)^4 * coeff (3-h) (regular n i) := by
  have he := congrArg (fun P => coeff (3-h) (atPole i P * regular n i)) (cleared n)
  rw [atPole_C, coeff_C_mul, map_sum, sum_mul, map_sum,
    sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))] at he
  · rw [map_sum, sum_mul, map_sum, sum_eq_single_of_mem h (mem_range.mpr hh)] at he
    · rw [same_term, ite_eq_left rfl, leading_choose n i hi] at he
      apply mul_right_cancel₀ (leading_ne n i hi)
      rw [← he]
      ring
    · intro j hj hjh
      rw [mem_range] at hj
      rw [same_term, ite_eq_right (by omega : 3-h ≠ 3-j)]
  · intro j _ hj
    rw [map_sum, sum_mul, map_sum]
    exact sum_eq_zero fun l _ => other_zero n i j l (3-h) hi hj (by omega)

end OddZeta.Kernel.Den

/-! ## Rescaling the full Taylor series (§5)

Normalize F by its constant term before reducing coefficients at p.
Both the adjacent-row and the varying-order calculations use the
same geometric product.
-/

namespace OddZeta.Kernel.Den
open Finset PowerSeries

/-- Normalized product for a window of length q starting at u. -/
noncomputable def band (d : ℚ) (u q : ℕ) : ℚ⟦X⟧ :=
  ∏ i ∈ range q, geom (d / ((u+i : ℕ) : ℚ)) ^ 4

/-- An unraised constant factor. -/
def factor (n u : ℕ) : ℚ := ((u : ℚ) * ((u+n).choose n : ℚ))⁻¹

/-- A single simple pole after rescaling. -/
theorem pole_rescale (d : ℚ) (u : ℕ) :
    rescale d (pole u) = C ((u : ℚ)⁻¹) * geom (d / u) := by
  ext j
  rw [coeff_rescale, pole_coeff, coeff_C_mul, geom, coeff_mk, pow_succ, div_pow]
  simp only [div_eq_mul_inv, one_mul, mul_inv]
  ring

/-- Moving the upper end of the window by one. -/
theorem factor_succ (n : ℕ) {u : ℕ} (hu : 0 < u) :
    factor (n+1) u = ((n+1 : ℕ) : ℚ) * ((u+(n+1) : ℕ) : ℚ)⁻¹ * factor n u := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (u+n) n)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.add_assoc] at h
  have hn : ((u+n).choose n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hs : ((u+(n+1)).choose (n+1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  unfold factor
  field_simp
  exact h

/-- The same constant in the order-step parametrization. -/
theorem factor_order (u q : ℕ) (hq : 0 < q) :
    factor (q-1) (u+1) = ((q : ℚ) * ((u+q).choose q : ℚ))⁻¹ := by
  obtain _ | q := q
  · omega
  have h := Nat.choose_mul_succ_eq (u+q) q
  rw [show u+q+1-q = u+1 by omega, mul_comm _ (u+q+1),
    Nat.add_one_mul_choose_eq] at h
  have he : (u+1) * (u+1+q).choose q = (q+1) * (u+(q+1)).choose (q+1) := by
    rw [show u+1+q = u+q+1 by omega, ← Nat.add_assoc, mul_comm (u+1), ← h, mul_comm]
  rw [factor, Nat.add_sub_cancel, ← Nat.cast_mul, he, Nat.cast_mul]

/-- A rescaling of F at every coefficient, including zero. -/
theorem F_rescale (d : ℚ) (n : ℕ) {u : ℕ} (hu : 0 < u) :
    rescale d (F n u) = C ((factor n u)^4) * band d u (n+1) := by
  induction n with
  | zero =>
    rw [F_zero, map_pow, pole_rescale, mul_pow, map_pow]
    simp [factor, band]
  | succ n ih =>
    have he : band d u (n+1+1) =
        band d u (n+1) * geom (d / ((u+(n+1) : ℕ) : ℚ)) ^ 4 := prod_range_succ _ _
    rw [F_succ, map_mul, map_mul, map_pow, map_natCast, map_pow, pole_rescale, ih,
      factor_succ n hu, map_pow, map_pow, map_mul, map_mul, map_natCast, he]
    ring

/-- The order-step variant of the normalized product. -/
theorem F_order (d : ℚ) (q u : ℕ) (hq : 0 < q) :
    rescale d (F (q-1) (u+1)) =
      C ((((q : ℚ) * ((u+q).choose q : ℚ))⁻¹)^4) * band d (u+1) q := by
  rw [F_rescale d _ (by omega), factor_order u q hq, Nat.sub_add_cancel hq]

/-- Specialization at d=1 does not change the series. -/
theorem F_order_one (q u : ℕ) (hq : 0 < q) :
    F (q-1) (u+1) = C ((((q : ℚ) * ((u+q).choose q : ℚ))⁻¹)^4) * band 1 (u+1) q := by
  simpa only [rescale_one, RingHom.id_apply] using F_order 1 q u hq

end OddZeta.Kernel.Den

/-! ## Integer bounds for the partial fraction arrays (§2) -/

namespace OddZeta.Kernel.Den
open Finset PowerSeries

/-- LCM of u,u+1,...,u+n-1. -/
def window (u n : ℕ) : ℕ := (range n).lcm (fun i => u+i)

/-- Each abscissa divides this product. -/
theorem divides_window {i n : ℕ} (u : ℕ) (hi : i < n) : u+i ∣ window u n :=
  dvd_lcm (f := fun j => u+j) (mem_range.mpr hi)

/-- Every positive integer at most the window length divides the LCM. -/
theorem short_divides {a n : ℕ} (u : ℕ) (ha : 0 < a) (hle : a ≤ n) :
    a ∣ window u n := by
  have hm := Nat.mod_lt u ha
  by_cases hz : u % a = 0
  · have he : a ∣ u+0 := by simpa using Nat.dvd_of_mod_eq_zero hz
    exact he.trans (divides_window u (by omega))
  · have he : a ∣ u + (a - u%a) := by
      rw [show u + (a-u%a) = (u-u%a) + a by have := Nat.mod_le u a; omega]
      exact dvd_add (Nat.dvd_sub_mod u) dvd_rfl
    exact he.trans (divides_window u (by omega))

/-- The inclusion of the initial LCM in every complete window. -/
theorem initial_divides (u n : ℕ) : window 1 n ∣ window u n := by
  apply Finset.lcm_dvd
  intro i hi
  rw [mem_range] at hi
  exact short_divides u (a := 1+i) (by omega) (by omega)

/-- A rational series represented over a particular subring. -/
def Over (S : Subring ℚ) (f : ℚ⟦X⟧) : Prop := ∀ j, coeff j f ∈ S

namespace Over

variable {S : Subring ℚ} {f g : ℚ⟦X⟧}

/-- The constant one has integral coefficients. -/
theorem one : Over S 1 := by
  intro j
  rw [coeff_one]
  split <;> first | exact S.one_mem | exact S.zero_mem

/-- Integral coefficients are stable under the Cauchy product. -/
theorem mul (hf : Over S f) (hg : Over S g) : Over S (f*g) := by
  intro j
  rw [coeff_mul]
  exact S.sum_mem (fun c _ => S.mul_mem (hf c.1) (hg c.2))

/-- Integral coefficients are stable under powers. -/
theorem pow (hf : Over S f) (n : ℕ) : Over S (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

/-- Integral coefficients are stable under finite products. -/
theorem prod {s : Finset ℕ} {f : ℕ → ℚ⟦X⟧} (hf : ∀ i ∈ s, Over S (f i)) :
    Over S (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (hf i (mem_insert_self _ _)).mul (ih fun j hj =>
      hf j (mem_insert_of_mem hj))

/-- Rescaling a geometric series to a ratio in the coefficient ring. -/
theorem rescale_geom {d a : ℚ} (h : d*a ∈ S) : Over S (rescale d (geom a)) := by
  intro j
  rw [coeff_rescale, geom, coeff_mk, ← mul_pow]
  exact S.pow_mem h j

end Over

/-- The rational integers as a subring of ℚ. -/
noncomputable def whole : Subring ℚ := (Int.castRingHom ℚ).range

/-- Natural numbers define rational integers. -/
theorem whole_nat (k : ℕ) : (k : ℚ) ∈ whole :=
  ⟨k, by simp⟩

/-- A rational factor of two. -/
theorem whole_two : (2 : ℚ) ∈ whole := by simp

/-- Integer quotient in rational arithmetic. -/
theorem quotient_whole {m d : ℕ} (hd : d ≠ 0) (h : d ∣ m) : (m : ℚ) / d ∈ whole := by
  obtain ⟨q,rfl⟩ := h
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd)]
  exact whole_nat q

/-- A scaled reciprocal of a nonzero difference in the window. -/
theorem difference_whole (u n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hne : j ≠ i) :
    (window u n : ℚ) * (-((j : ℚ)-i))⁻¹ ∈ whole := by
  rw [neg_sub, ← div_eq_mul_inv]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← Nat.cast_sub h.le]
    exact quotient_whole (by omega) (short_divides u (by omega) (by omega))
  · rw [← neg_sub (j : ℚ), ← Nat.cast_sub h.le, div_neg]
    exact whole.neg_mem (quotient_whole (by omega) (short_divides u (by omega) (by omega)))

/-- Every normalized regular factor has integral scaled coefficients. -/
theorem regular_whole (u n i : ℕ) (hi : i ≤ n) :
    Over whole (rescale (window u n : ℚ) (regular n i)) := by
  rw [regular, map_prod]
  apply Over.prod
  intro j hj
  rw [map_pow]
  obtain ⟨hne,hmem⟩ := mem_erase.mp hj
  exact (Over.rescale_geom (difference_whole u n i j hi
    (Nat.le_of_lt_succ (mem_range.mp hmem)) hne)).pow 4

/-- Exact coefficient denominator bound, including the zero-padded entries. -/
theorem A_whole (u n i h : ℕ) :
    (window u n : ℚ)^(3-h) * A n i h ∈ whole := by
  by_cases hc : i ≤ n ∧ h < 4
  · obtain ⟨hi,hh⟩ := hc
    have he := regular_whole u n i hi (3-h)
    rw [coeff_rescale] at he
    rw [principal n i h hi hh, mul_left_comm]
    exact whole.mul_mem (whole.pow_mem (whole_nat _) _) he
  · rw [A_vanish _ _ _ (by omega), mul_zero]
    exact whole.zero_mem

/-- Extending a clearing exponent preserves integrality. -/
theorem raise_power {a b d : ℕ} {x : ℚ} (hab : a ≤ b) (hx : (d : ℚ)^a * x ∈ whole) :
    (d : ℚ)^b * x ∈ whole := by
  rw [show b = (b-a)+a by omega, pow_add, mul_assoc]
  exact whole.mul_mem (whole.pow_mem (whole_nat d) _) hx

/-- The centered coefficients have the same bound, with factor two built in. -/
theorem center_whole (u n i h : ℕ) :
    (window u n : ℚ)^(3-h) * center n i h ∈ whole := by
  rw [center, mul_add, mul_left_comm _ 2, mul_left_comm _ ((n : ℚ) - 2*i)]
  have ht : (2 : ℚ) ∈ whole := whole_two
  exact whole.add_mem (whole.mul_mem ht (raise_power (by omega) (A_whole u n i (h+1))))
    (whole.mul_mem (whole.sub_mem (whole_nat n)
      (whole.mul_mem ht (whole_nat i))) (A_whole u n i h))

/-- A doubled signed half central binomial is an integer. -/
theorem twice_Z (n : ℕ) : 2 * Z n ∈ whole := by
  rw [Z, mul_div_cancel₀ _ (by norm_num : (2 : ℚ) ≠ 0)]
  exact whole.mul_mem (whole.pow_mem (whole.neg_mem whole.one_mem) _) (whole_nat _)

/-- The coefficient concentrated at i=0 also has this denominator bound. -/
theorem atom_whole (u n i h : ℕ) :
    (window u n : ℚ)^(3-h) * atom n i h ∈ whole := by
  apply whole.mul_mem (whole.pow_mem (whole_nat _) _)
  rw [atom]
  split
  · rw [show 4 * Z n = 2 * (2 * Z n) by ring]
    exact whole.mul_mem (whole_two) (twice_Z n)
  · exact whole.zero_mem

/-- The corresponding coefficient of the forward-difference primitive. -/
theorem L_whole (u n i h : ℕ) (hh : h < 4) :
    (window u n : ℚ)^(3-h) * L n i h ∈ whole := by
  have step (j : ℕ) : L n j h = center n j h - atom n j h + back (L n) j h := by
    rw [center_difference n j h hh, difference]
    ring
  induction i with
  | zero =>
    rw [step, back, add_zero, mul_sub]
    exact whole.sub_mem (center_whole u n 0 h) (atom_whole u n 0 h)
  | succ i ih =>
    rw [step (i+1), back, mul_add, mul_sub]
    exact whole.add_mem (whole.sub_mem (center_whole u n (i+1) h) (atom_whole u n (i+1) h)) ih

end OddZeta.Kernel.Den

/-! ## The actual integer clearing factor (§2)

The factorial quotient in beta_U gives the coefficient 2(s−1)(s−2).
The theorem integer_form applies to this coefficient and to every multiple.
-/

namespace OddZeta.Kernel.Den
open Finset

/-- The common LCM of the two powers of interval LCMs. -/
def common (k u n : ℕ) : ℕ :=
  Nat.lcm ((window 1 (u-1))^(k+3)) ((window u n)^(k+4))

/-- The integer version of the coefficient scale. -/
def orderScale (k : ℕ) : ℕ := 2 * ((k+1)*(k+2))

/-- Its image is the scale of the extracted power series coefficient. -/
theorem scale_eq (k : ℕ) : (orderScale k : ℚ) = scale k := by
  unfold orderScale scale
  push_cast
  ring

/-- Increasing a clearing multiplier by divisibility preserves integrality. -/
theorem more {a d : ℕ} {x : ℚ} (h : a ∣ d) (hx : (a : ℚ) * x ∈ whole) :
    (d : ℚ) * x ∈ whole := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul, mul_comm (a : ℚ), mul_assoc]
  exact whole.mul_mem (whole_nat k) hx

/-- The complete harmonic part has the expected denominator. -/
theorem H_whole (s u : ℕ) : ((window 1 u : ℚ)^s) * H s u ∈ whole := by
  rw [H, mul_sum]
  apply whole.sum_mem
  intro j hj
  have he : j+1 ∣ window 1 u := by
    rw [Nat.add_comm]
    exact divides_window _ (mem_range.mp hj)
  have hq := whole.pow_mem (quotient_whole (by omega) he) s
  rw [div_pow, Nat.cast_add, Nat.cast_one] at hq
  rw [mul_one_div]
  exact hq

/-- A single edge contribution has exponent k+4 independently of pole order. -/
theorem edge_piece (k n : ℕ) {u i h : ℕ} (hu : 0 < u) (hi : i < n) (hh : h < 4) :
    (window u n : ℚ)^(k+4) * (scale k *
      (beta k h * U n i h / ((u+i : ℕ) : ℚ) ^ (k+h+1))) ∈ whole := by
  rw [beta_U, ← mul_div_assoc, mul_div_cancel₀ _ (scale_pos k).ne']
  have hw := whole.mul_mem (whole.mul_mem (L_whole u n i h hh) (whole_nat ((h+k).choose h)))
    (whole.pow_mem (quotient_whole (by omega : u+i ≠ 0) (divides_window u hi)) (k+h+1))
  rw [div_pow, ← mul_div_assoc, mul_assoc _ (L n i h), mul_right_comm _ _
    ((window u n : ℚ)^(k+h+1)), ← pow_add, show 3-h+(k+h+1) = k+4 by omega] at hw
  rw [← mul_div_assoc]
  exact hw

/-- The complete edge has the same denominator. -/
theorem edge_whole (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    (window u n : ℚ)^(k+4) * (scale k * edge k n u) ∈ whole := by
  rw [edge_finite k n hu]
  simp only [mul_sum]
  exact whole.sum_mem (fun i hi => whole.sum_mem
    (fun h hh => edge_piece k n hu (mem_range.mp hi) (mem_range.mp hh)))

/-- An explicit multiplier clears both rational coefficients of the linear form. -/
theorem clears (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    let a := ((orderScale k * common k u n : ℕ) : ℚ)
    a * Z n ∈ whole ∧ a * Z n * R k u n ∈ whole := by
  intro a
  have hz : (orderScale k : ℚ) * Z n ∈ whole := by
    exact more (dvd_mul_right _ _) (show ((2 : ℕ) : ℚ) * Z n ∈ whole by
      rw [Nat.cast_ofNat]; exact twice_Z n)
  have hh : (common k u n : ℚ) * H (k+3) (u-1) ∈ whole :=
    more (Nat.dvd_lcm_left _ _) (by rw [Nat.cast_pow]; exact H_whole _ _)
  have he : (common k u n : ℚ) * (scale k * edge k n u) ∈ whole :=
    more (Nat.dvd_lcm_right _ _) (by rw [Nat.cast_pow]; exact edge_whole _ _ hu)
  constructor
  · unfold a
    rw [Nat.cast_mul, mul_comm (orderScale k : ℚ), mul_assoc]
    exact whole.mul_mem (whole_nat _) hz
  · have e : a * Z n * R k u n =
        ((orderScale k : ℚ) * Z n) * ((common k u n : ℚ) * H (k+3) (u-1)) -
        (common k u n : ℚ) * (scale k * edge k n u) := by
      unfold a
      rw [R, Nat.cast_mul, scale_eq]
      have hZ := Z_ne n
      field_simp
    rw [e]
    exact whole.sub_mem (whole.mul_mem hz hh) he

/-- The sharper coefficient 2(s-1)(s-2) or any of its multiples suffices. -/
theorem integer_form (k n : ℕ) {u b : ℕ} (hu : 0 < u) (hb : orderScale k ∣ b) :
    ∃ x y : ℤ, ((b * common k u n : ℕ) : ℝ) * J k u n =
      (x : ℝ) + (y : ℝ) * zetaReal (k+3) := by
  obtain ⟨hz,hr⟩ := clears k n hu
  have hb' := Nat.mul_dvd_mul_right hb (common k u n)
  obtain ⟨y,hy⟩ := more hb' hz
  rw [mul_assoc] at hr
  obtain ⟨x,hx⟩ := more hb' hr
  change (x : ℚ) = _ at hx
  change (y : ℚ) = _ at hy
  have hx' := congrArg (Rat.cast : ℚ → ℝ) hx
  have hy' := congrArg (Rat.cast : ℚ → ℝ) hy
  push_cast at hx' hy'
  refine ⟨-x,y,?_⟩
  rw [rectangle k n hu]
  push_cast
  rw [hx', hy']
  ring

end OddZeta.Kernel.Den

/-! ## Two directions of differences in the actual rational rectangle (§5)

The horizontal difference uses the centered kernel. The vertical
difference uses the quadratic certificate, which vanishes to order
two at the origin in (q,x−1).
-/

namespace OddZeta.Kernel.Den
open Finset PowerSeries

/-- Difference in the starting index of the actual seventh-order rational. -/
noncomputable def horizontal (u n : ℕ) : ℚ := R 4 (u+1) n - R 4 u n

/-- Difference in the order of the actual seventh-order rational, for q positive. -/
noncomputable def vertical (u q : ℕ) : ℚ := R 4 u q - R 4 u (q-1)

/-- The series in the numerator of a vertical difference. -/
noncomputable def stepSeries (u q : ℕ) : ℚ⟦X⟧ :=
  cert (q : ℚ⟦X⟧) (D u) * F (q-1) u

/-- The Taylor normalization at s = 7. -/
theorem scale_four : scale 4 = 60 := by norm_num [scale]

/-- Horizontal difference as a single Taylor coefficient. -/
theorem horizontal_eq {u : ℕ} (hu : 0 < u) (n : ℕ) :
    horizontal u n = coeff 4 (G n u) / (60 * Z n) := by
  have ht := term_eq 4 n hu
  rw [term, scale_four] at ht
  have he : H 7 u = H 7 (u-1) + 1 / (u : ℚ)^7 := by
    obtain _ | u := u
    · omega
    rw [H, H, Nat.add_sub_cancel, sum_range_succ, Nat.cast_succ]
  rw [horizontal, R, R, Nat.add_sub_cancel, show 4+3 = 7 by rfl, he,
    div_mul_eq_div_div, ht]
  have hz := Z_ne n
  field_simp
  ring

/-- Difference in the convolution order as a single Taylor coefficient. -/
theorem vertical_eq (u : ℕ) {q : ℕ} (hq : 0 < q) :
    vertical u q = -coeff 4 (stepSeries u q) / (60 * q * Z q) := by
  obtain _ | n := q
  · omega
  have he := congrArg (coeff 4) (correction_step n u)
  have hz := Z_rec n
  have hz0 := Z_ne n
  have hz1 := Z_ne (n+1)
  have hmul (x : ℚ⟦X⟧) : -(4*((n+1 : ℕ) : ℚ⟦X⟧)-2) * x =
      C (-(4*((n+1 : ℕ) : ℚ)-2)) * x := by
    rw [map_neg, map_sub, map_mul, map_ofNat, map_natCast, map_ofNat]
  rw [hmul, map_add, coeff_natCast_mul, coeff_C_mul] at he
  rw [vertical, Nat.add_sub_cancel, R, R, edge, edge, scale_four, stepSeries,
    Nat.add_sub_cancel]
  field_simp
  linear_combination -(Z n)*he + coeff 4 (correction n u)*hz

/-- Base of the order telescoping. -/
theorem R_zero (u : ℕ) : R 4 (u+1) 0 = H 7 u := by
  simp [R,edge,correction]

/-- Summing all positive-order differences recovers the desired rational row. -/
theorem R_vertical (u n : ℕ) :
    R 4 (u+1) n = H 7 u + ∑ j ∈ range n, vertical (u+1) (j+1) := by
  induction n with
  | zero => rw [sum_range_zero, add_zero, R_zero]
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, vertical, Nat.add_sub_cancel]
    ring

/-- Summing the horizontal differences between two positive starts. -/
theorem R_horizontal (u n r : ℕ) :
    R 4 (u+r) n = R 4 u n + ∑ j ∈ range r, horizontal (u+j) n := by
  induction r with
  | zero => rw [sum_range_zero, add_zero, add_zero]
  | succ r ih =>
    rw [sum_range_succ, ← add_assoc (R 4 u n), ← ih, horizontal, ← Nat.add_assoc]
    ring

/-- Exact homogeneity of the quadratic certificate after translating x by one. -/
theorem cert_homogeneous {B : Type} [CommRing B] (p q x : B) :
    cert (p*q) (1+p*(x-1)) = p^2 * cert q x := by unfold cert; ring

/-- The linear factor after substitution X ↦ pX. -/
theorem rescale_D (d u : ℕ) : rescale (d : ℚ) (D u) = (u : ℚ⟦X⟧) - C (d : ℚ) * X := by
  rw [D, map_natCast, map_sub, map_natCast, rescale_X]

/-- The homogeneity applies in the formal series ring without any approximation. -/
theorem cert_rescale (p m l : ℕ) :
    rescale (p : ℚ) (cert ((p*l : ℕ) : ℚ⟦X⟧) (D (p*m+1))) =
      C ((p : ℚ)^2) * cert (l : ℚ⟦X⟧) (D (m+1)) := by
  have he : ∀ q x : ℚ⟦X⟧, rescale (p : ℚ) (cert q x) =
      cert (rescale (p : ℚ) q) (rescale (p : ℚ) x) := by
    intros
    simp only [cert, map_add, map_mul, map_pow, map_ofNat, map_sub]
  rw [he, map_natCast, rescale_D, Nat.cast_mul, map_pow, map_natCast, D, map_natCast]
  push_cast
  unfold cert
  ring

end OddZeta.Kernel.Den

/-! ## Both finite differences at arbitrary coefficient order (§2) -/

namespace OddZeta.Kernel.Den
open Finset PowerSeries

/-- The exact multiplier 2(s−1)(s−2) of the integer clearing lemma. -/
theorem clearing_factor (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    ∃ x y : ℤ, ((2*((k+1)*(k+2))*common k u n : ℕ):ℝ) * J k u n =
      (x:ℝ) + y * zetaReal (k+3) :=
  integer_form k n hu (dvd_refl _)

/-- The quadratic polynomial in its translated form. -/
theorem cert_shifted {A : Type} [CommRing A] (n x : A) :
    cert n x = 2*(x-1)^2 + 6*n*(x-1) + 5*n^2 := by
  rw [cert]
  ring

/-- Difference in the starting index at every order s=k+3. -/
theorem step_start (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    scale k * Z n * (R k (u+1) n - R k u n) = coeff k (G n u) := by
  have ht := term_eq k n hu
  rw [term, div_eq_iff (scale_pos k).ne'] at ht
  have he : H (k+3) u = H (k+3) (u-1) + 1 / (u:ℚ)^(k+3) := by
    obtain _ | u := u
    · omega
    rw [H, H, Nat.add_sub_cancel, sum_range_succ, Nat.cast_succ]
  rw [R, R, Nat.add_sub_cancel, he, ht]
  have hz := Z_ne n
  field_simp
  ring

/-- Difference in the convolution order with the coefficient normalization cleared. -/
theorem step_order (k u : ℕ) {q : ℕ} (hq : 0 < q) :
    scale k * q * Z q * (R k u q - R k u (q-1)) = -coeff k (stepSeries u q) := by
  obtain _ | n := q
  · omega
  have he := congrArg (coeff k) (correction_step n u)
  have hz := Z_rec n
  have hz0 := Z_ne n
  have hz1 := Z_ne (n+1)
  have hs := (scale_pos k).ne'
  have hmul (x : ℚ⟦X⟧) : -(4*((n+1 : ℕ) : ℚ⟦X⟧)-2) * x =
      C (-(4*((n+1 : ℕ) : ℚ)-2)) * x := by
    rw [map_neg, map_sub, map_mul, map_ofNat, map_natCast, map_ofNat]
  rw [hmul, map_add, coeff_natCast_mul, coeff_C_mul] at he
  rw [Nat.add_sub_cancel, R, R, edge, edge, stepSeries, Nat.add_sub_cancel]
  field_simp
  linear_combination -(Z n)*he + coeff k (correction n u)*hz

/-- Ordinary coefficient of the truncated accelerated series after inserting
the shifted abscissa u−X. The q indices start at one. -/
noncomputable def accelerated (u q : ℕ) : ℚ⟦X⟧ :=
  C (-1 / (4*q*Z q)) * stepSeries u q

/-- The two normalizations differ by precisely four. -/
theorem scale_binom (k : ℕ) : scale k = 4 * ((k+2).choose 2:ℚ) := by
  rw [scale, Nat.cast_choose_two]
  push_cast
  ring

/-- Exact term of the order recursion as the normalized Taylor coefficient. -/
theorem step_normalized (k u : ℕ) {q : ℕ} (hq : 0 < q) :
    R k u q - R k u (q-1) = coeff k (accelerated u q) / ((k+2).choose 2:ℚ) := by
  have hc : 0 < (k+2).choose 2 := Nat.choose_pos (by omega)
  have hz := Z_ne q
  have he := step_order k u hq
  rw [scale_binom] at he
  rw [accelerated, coeff_C_mul]
  field_simp
  linear_combination he

/-- The polynomial construction selects exactly the first n accelerated terms. -/
theorem truncation (k u n : ℕ) :
    R k u n = H (k+3) (u-1) +
      coeff k (∑ j ∈ range n, accelerated u (j+1)) / ((k+2).choose 2:ℚ) := by
  induction n with
  | zero => simp [R, edge, correction]
  | succ n ih =>
    have he := step_normalized k u (by omega : 0 < n+1)
    rw [Nat.add_sub_cancel] at he
    rw [sum_range_succ, map_add, add_div, ← add_assoc, ← ih, ← he]
    ring

end OddZeta.Kernel.Den

/-! ## Exact verification of the two rational examples (§2)

The numerical values are computed from the coefficients of the finite
order difference, avoiding the noncomputable choice of partial fractions.
-/

namespace OddZeta.Kernel.Den
open Finset PowerSeries

/-- The fourth coefficient of the quadratic times the kernel. -/
theorem step_four (u q : ℕ) :
    coeff 4 (stepSeries u q) = cert (q:ℚ) (u:ℚ) * coeff 4 (F (q-1) u) -
      (4*(u:ℚ)+6*q-4) * coeff 3 (F (q-1) u) + 2 * coeff 2 (F (q-1) u) := by
  have he : cert (q:ℚ⟦X⟧) (D u) =
      C (cert (q:ℚ) (u:ℚ)) - C (4*(u:ℚ)+6*q-4) * X + C 2 * X^2 := by
    simp only [cert, D, map_mul, map_add, map_sub, map_ofNat, map_natCast, map_pow]
    ring
  rw [stepSeries, he, add_mul, sub_mul, mul_assoc (C (4*(u:ℚ)+6*q-4)),
    mul_assoc (C (2:ℚ)), map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_succ_X_mul 3, coeff_X_pow_mul _ 2 2]

/-- The three coefficient values needed in the second example. -/
theorem row_one_coeff (j : ℕ) :
    coeff j (F 1 2) =
      ∑ i ∈ range (j+1), (((3+i).choose 3 : ℚ) / (3:ℚ)^(4+i)) *
        (((3+(j-i)).choose 3 : ℚ) / (2:ℚ)^(4+(j-i))) := by
  rw [show (1:ℕ) = 0+1 by rfl, F_succ, F_zero, Nat.cast_add_one, Nat.cast_zero,
    zero_add, one_pow, one_mul, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      coeff a (pole (2+(0+1))^4) * coeff b (pole 2^4))]
  apply sum_congr rfl
  intro i _
  rw [pole_pow 3, pole_pow 3]
  norm_num

/-- The first three order differences at the required abscissas. -/
theorem sample_coefficients :
    coeff 4 (stepSeries 1 1) = 75 ∧
    coeff 4 (stepSeries 2 1) = 135/256 ∧
    coeff 4 (stepSeries 2 2) = 141931/839808 := by
  rw [step_four, step_four, step_four]
  norm_num [F_zero, pole_pow 3, row_one_coeff, cert, Nat.choose, sum_range_succ]

/-- The first signed endpoint. -/
theorem Z_one : Z 1 = -1 := by norm_num [Z, Nat.centralBinom, Nat.choose]

/-- The first rational approximation. -/
theorem R_one : R 4 1 1 = 5/4 := by
  have he := step_order 4 1 (by decide : 0 < 1)
  rw [sample_coefficients.1, scale_four, Z_one, Nat.sub_self,
    show R 4 1 0 = 0 by simp [R, H, edge, correction]] at he
  norm_num at he
  linarith

/-- The second rational approximation, obtained without any floating-point evaluation. -/
theorem R_two : R 4 2 2 = 152423077 / 151165440 := by
  have h₁ := step_order 4 2 (by decide : 0 < 1)
  have h₂ := step_order 4 2 (by decide : 0 < 2)
  rw [sample_coefficients.2.1, scale_four, Z_one, Nat.sub_self,
    show R 4 2 0 = 1 by norm_num [R, H, edge, correction, sum_range_succ]] at h₁
  rw [sample_coefficients.2.2, scale_four, show Z 2 = 3 by
    norm_num [Z, Nat.centralBinom, Nat.choose], show 2-1 = 1 by decide] at h₂
  norm_num at h₁ h₂
  linarith

/-- In the first example the input polynomial is −1 + (5/4)(1−X). -/
theorem input_one : input 4 1 1 = -1 + Polynomial.C (5/4:ℚ) * (1-Polynomial.X) := by
  have he := R_one
  rw [R, edge_weights 4 1 (by decide : 0 < 1), Z_one] at he
  norm_num [H, sum_range_succ] at he
  have hc : c 4 1 1 0 = 5/4 := by linarith
  rw [input, Z_one, sum_range_one, hc]
  simp only [Nat.sub_self, add_zero, pow_zero, mul_one, map_neg, map_one]
  ring

/-- The coefficient sequence starts at 1/4 and then equals −1 forever. -/
theorem weights_one (j : ℕ) :
    OddZeta.weight (inputReal 4 1 1) 0 j = if j = 0 then 1/4 else -1 := by
  have he : input 4 1 1 = Polynomial.C (1/4:ℚ) - Polynomial.C (5/4:ℚ) * Polynomial.X := by
    rw [input_one, mul_sub, mul_one, ← add_sub_assoc, ← map_one Polynomial.C,
      ← map_neg, ← map_add]
    norm_num
  cases j with
  | zero => norm_num [OddZeta.weight, inputReal, he, sum_range_succ]
  | succ j => norm_num [OddZeta.weight, inputReal, he, sum_range_succ]

/-- The actual first error integral equals the stated linear form. -/
theorem J_one : J 4 1 1 = 5/4 - zetaReal 7 := by
  rw [rectangle 4 1 (by decide), R_one, Z_one]
  norm_num

end OddZeta.Kernel.Den

#lint+ docBlameThm
