module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientInverse
public import OddZeta.V3.QuotientSeparation
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientModes · v3.0.0

Shift windows §4.1. Expand the entire inverse numerator over one index
per filter factor, allowing repetitions. Group by the rational exponential
base. Separation applies directly to the classes modulo the short space.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

variable {ι : Type*} [Fintype ι] {s m : ℕ}

/-- Filter in the forward variable, with repeated factors listed separately. -/
def product (r : ι → ℕ) (a : ι → F) : F[X] :=
  ∏ i, (1 - C (a i) * X ^ r i)

/-- Finite numerator clearing that filter in the circle quotient. -/
def clearProduct (m : ℕ) (r : ι → ℕ) (a : ι → F) : F[X] :=
  ∏ i, numerator m (C (a i)) (X ^ r i)

omit [Fintype ι] in
/-- Multiplication preserves congruence over a finite set of factors. -/
theorem product_congr {J : F[X]} (T : Finset ι) (P Q : ι → F[X])
    (h : ∀ i ∈ T, J ∣ P i - Q i) : J ∣ (∏ i ∈ T, P i) - ∏ i ∈ T, Q i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have ht := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [show P i * (∏ j ∈ T, P j) - Q i * (∏ j ∈ T, Q j) =
      (P i - Q i) * (∏ j ∈ T, P j) + Q i * ((∏ j ∈ T, P j) - ∏ j ∈ T, Q j) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (h i (mem_insert_self _ _)) _)
      (dvd_mul_of_dvd_right ht _)

/-- Scalar denominator identity for the entire product. -/
theorem clear_all (m : ℕ) (r : ι → ℕ) (a : ι → F) :
    circle F m ∣ clearProduct m r a * product r a - C (∏ i, (1 - a i ^ 4) ^ m) := by
  rw [clearProduct, product, ← prod_mul_distrib, map_prod]
  exact product_congr _ _ _ (fun i _ => clear_circle m (r i) (a i))

/-- Any preimage lying in the short space forces the cleared numerator
times the target into that same space. -/
theorem cleared_short {r : ι → ℕ} {a : ι → F} {Q U V : F[X]}
    (hq : Q ∈ short s (circle F m) V) (he : circle F m ∣ product r a * Q - U) :
    clearProduct m r a * U ∈ short s (circle F m) V := by
  let c := ∏ i, (1 - a i ^ 4) ^ m
  have hc := (short s (circle F m) V).smul_mem c hq
  apply short_congr _ hc
  rw [smul_eq_C_mul, show C c * Q - clearProduct m r a * U =
    clearProduct m r a * (product r a * Q - U) -
      (clearProduct m r a * product r a - C c) * Q by ring]
  exact dvd_sub (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_left (clear_all m r a) _)

/-- Rational base of one term in the expanded numerator. -/
def base (x : ι → ℚ) (p : ι → Mode m) : ℚ := ∏ i, x i ^ weight (p i)

/-- Total shift in that term. -/
def shift (r : ι → ℕ) (p : ι → Mode m) : ℕ := ∑ i, r i * (p i).2.val

/-- Fixed polynomial factor multiplying the exponential term. -/
def factor (F : Type*) [Field F] (r : ι → ℕ) (p : ι → Mode m) : F[X] :=
  (∏ i, sign F[X] (p i)) * X ^ shift r p

variable [CharZero F] [DecidableEq ι]

/-- Exact finite expansion. The exponent h appears only in the damping factors. -/
theorem expand_all (m h : ℕ) (r : ι → ℕ) (x : ι → ℚ) (U : F[X]) :
    clearProduct m r (fun i => (x i : F) ^ h) * U =
      ∑ p : ι → Mode m, base x p ^ h • (factor F r p * U) := by
  unfold clearProduct numerator
  rw [Fintype.prod_sum, sum_mul]
  apply sum_congr rfl
  intro p _
  rw [prod_mul_distrib, prod_mul_distrib, factor, shift, ← prod_pow_eq_pow_sum,
    base, ← algebraMap_smul F, smul_eq_C_mul, ← mul_assoc, ← mul_assoc]
  have hh : C (algebraMap ℚ F ((∏ i, x i ^ weight (p i)) ^ h)) =
      ∏ i, C ((x i : F) ^ h) ^ weight (p i) := by
    rw [← Finset.prod_pow, map_prod, map_prod]
    apply prod_congr rfl
    intro i _
    simp only [map_pow, ← pow_mul]
    rw [Nat.mul_comm _ h]
    rfl
  rw [hh]
  simp_rw [← pow_mul]
  ring

/-- The vanishing relation on short classes separates into one equation
for each rational base, including all mixed products with that base. -/
theorem separate_product {h : ℕ → ℕ} (hh : Filter.Tendsto h Filter.atTop Filter.atTop)
    {r : ι → ℕ} {x : ι → ℚ} (hx : ∀ i, 0 < x i)
    {U : ℕ → F[X]} (hu : Moving h U) (V : F[X])
    (he : ∀ᶠ n in Filter.atTop, ∃ Q ∈ short s (circle F m) V,
      circle F m ∣ product r (fun i => (x i : F) ^ h n) * Q - U n) :
    ∀ᶠ n in Filter.atTop, ∀ a ∈ (univ : Finset (ι → Mode m)).image (base x),
      ∑ p : ι → Mode m with base x p = a, factor F r p * U n ∈ short s (circle F m) V := by
  classical
  apply separate_mod univ hh (base x) _ (fun p n => factor F r p * U n) _
    ((short s (circle F m) V).restrictScalars ℚ)
  · filter_upwards [he] with n hn
    obtain ⟨Q, hq, hd⟩ := hn
    have hv := cleared_short hq hd
    rw [expand_all] at hv
    exact hv
  · exact fun p _ => prod_pos (fun i _ => pow_pos (hx i) _)
  · exact fun p _ => hu.map (LinearMap.mulLeft ℚ (factor F r p))

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
