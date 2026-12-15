module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import OddZeta.WitnessCount
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.WitnessBounds · v0.3.1

The free-delay product estimate gives both lower bounds uniformly.
On a single row with a common upper bound it also precludes one
exceptionally small coordinate.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Witness

open Asym Curve Approx Kernel Filter Finset
open scoped Topology

variable {ι : Type} [Fintype ι] {S : Finset Nat.Primes}
    {y : ℕ → ι → ℕ → ℝ}

/-- The exact pointwise input from §6, for arbitrary nonzero corrections
and separately chosen delays. -/
def FreeProduct (S : Finset Nat.Primes) (y : ℕ → ι → ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ (e : ι → ℕ) (a : ι → ℤ),
    (∀ i, a i ≠ 0) →
      (n:ℝ)^(-1-η) * (sPart S n : ℝ) * (∏ i, (sPart S (a i).natAbs : ℝ)) <
        ∏ i, |y n i (e i) - a i|

/-- Conversion to dyadic blocks preserves the full finite factors without
requiring compatibility, support assumptions or a modulus cutoff. -/
theorem FreeProduct.block (h : FreeProduct S y) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (D : ℕ) (P : ι → ℕ) (n : ℕ), n ∈ Ico X (2*X) →
      ∀ (e : ι → ℕ) (a : ι → ℤ), (∀ i, a i ≠ 0) → sPart S n = D →
      (∀ i, sPart S (a i).natAbs = P i) →
        localMass D P/X * (X:ℝ)^(-ε) < ∏ i, |y n i (e i) - a i| := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h (ε/3) (by positivity))
  filter_upwards [eventually_ge_atTop (2:ℕ), eventually_ge_atTop N,
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop
      (by positivity : 0 < ε/3)).eventually (eventually_ge_atTop 2))] with X hx hN' ht
  intro D P n hn e a hz hd hp
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hx₀ : (0:ℝ) < X := by linarith
  have hn' : (0:ℝ) < n := hx₀.trans_le (Nat.cast_le.mpr hl)
  have hu' : (n:ℝ) ≤ 2*X := by exact_mod_cast hu.le
  have hv := hN n (hN'.trans hl) e a hz
  rw [show -1-ε/3 = -(ε/3)-1 by ring,Real.rpow_sub_one hn'.ne', hd, mul_assoc] at hv
  simp only [hp] at hv
  have ha := dyadic_loss he hx' ht hn' hu'
  have hnX : (n:ℝ)/(X:ℝ) ≤ 2 := (div_le_iff₀ hx₀).mpr hu'
  refine lt_of_le_of_lt ?_ hv
  rw [div_mul_eq_mul_div _ _ ((D:ℝ) * ∏ i, (P i:ℝ)), le_div_iff₀ hn']
  calc
    _ = ((n:ℝ)/X * (X:ℝ)^(-ε)) * localMass D P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hnX (by positivity)).trans ha) (localMass_nonneg D P)

/-- A bound for all factors controls the entire product. -/
theorem product_cap {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} (h : ∀ i, a i ≤ t) :
    (∏ i, a i) ≤ t ^ Fintype.card ι := by
  simpa only [prod_const,card_univ] using
    (prod_le_prod₀ (s := univ) (f := a) (g := fun _ => t)
      (fun i _ => ha i) (fun i _ => h i))

variable [Nonempty ι]

/-- A product lower bound yields the requested lower bound on the largest
error, uniformly even when the delays and corrections vary with the row. -/
theorem max_lower {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {A X ε : ℝ}
    (hA : 0 ≤ A) (hx : 1 ≤ X) (he : 0 < ε)
    (hl : A * X^(-ε) < ∏ i, a i) :
    ∃ i, A^(1/(Fintype.card ι:ℝ)) * X^(-ε) < a i := by
  by_contra! h
  have ht := dim_root (Fintype.card_ne_zero (α := ι)) hA hx he
  exact hl.not_ge ((product_cap ha h).trans ht.2)

/-- The upper bound on the diameter gives both requested upper exponents. -/
theorem both_upper {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {M X κ ε : ℝ}
    (hM : 0 ≤ M) (hx : 1 ≤ X) (he : 0 < ε) (hk : κ ≤ ε)
    (hu : ∀ i, a i ≤ width (Fintype.card ι) M X κ) :
    (∏ i, a i) ≤ M/X * X^ε ∧
      ∀ i, a i ≤ (M/X)^(1/(Fintype.card ι:ℝ)) * X^ε := by
  have hx' := zero_lt_one.trans_le hx
  have hA := div_nonneg hM hx'.le
  have ht := dim_root (Fintype.card_ne_zero (α := ι)) hA hx he
  have hh : ∀ i, a i ≤ (M/X * X^ε)^(1/(Fintype.card ι:ℝ)) :=
    fun i => (hu i).trans (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hk) hA) (by positivity))
  refine ⟨(product_cap ha hh).trans_eq ?_,fun i => (hh i).trans ht.1⟩
  rw [one_div, Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]

/-- Each individual coordinate at the common witness has the predicted
scale. The proof allows κ up to ε/2 and uses the product at loss ε/2. -/
theorem every_lower {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {M X κ ε : ℝ}
    (hM : 0 ≤ M) (hx : 1 ≤ X) (hκ : 0 < κ) (hk : κ ≤ ε/2)
    (hl : M/X * X^(-(ε/2)) < ∏ i, a i)
    (hu : ∀ i, a i ≤ width (Fintype.card ι) M X κ) :
    ∀ i, (M/X)^(1/(Fintype.card ι:ℝ)) * X^(-ε) < a i := by
  classical
  intro j
  by_contra! hj
  have hx' := zero_lt_one.trans_le hx
  let t := width (Fintype.card ι) M X κ
  have ht : (M/X)^(1/(Fintype.card ι:ℝ)) ≤ t :=
    Real.rpow_le_rpow (by positivity)
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx hκ.le)) (by positivity)
  have hp : (∏ i, a i) ≤ ∏ i : ι, t * (if i = j then X^(-ε) else 1) := by
    refine prod_le_prod₀ (fun i _ => ha i) ?_
    intro i _
    by_cases hij : i = j
    · rw [ite_eq_left hij,hij]
      exact hj.trans (mul_le_mul_of_nonneg_right ht (by positivity))
    · rw [ite_eq_right hij,mul_one]
      exact hu i
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.prod_ite_eq' j (fun _ => X^(-ε))] at hp
  have ht' : t^Fintype.card ι = M/X * X^κ := by
    unfold t width
    rw [one_div,Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]
  rw [ht',mul_assoc,← Real.rpow_add hx'] at hp
  exact hl.not_ge (hp.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hk])) (by positivity)))

end OddZeta.Witness
end

#lint+ docBlameThm
