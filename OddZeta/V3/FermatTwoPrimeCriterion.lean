module

import Batteries.Tactic.Lint
public import OddZeta.V3.FermatDiskBound
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Sections 7.5–7.6: two-prime Fermat criterion, disk nonvanishing, and Corollary 7.5 sequence · v3.0.8

Internal algebraic and `p`-adic components of Proposition 7.4 and Corollary 7.5:
1. Cusp polynomial factorization `Y^q - 1 = ∏_{k < q} (Y - ξ^k)` behind the
   `q`-torsion divisor identity `div((y - ξ^j)/(y - 1)) = q ((0, ξ^j) - (0, 1))`.
2. Eisenstein irreducibility of `d X^q - c` over `ℤ` (and `X^q - c/d` over `ℚ`)
   when a prime `p` divides `c` to exact exponent `1` and does not divide `d`.
3. Complete `ℓ`-adic unit nonvanishing of the Fermat disk abelian integral
   series (7.8) via `FermatDisk.coefficient_bound` and ultrametric partial sums:
   for `ℓ > 2q`, `1 ≤ a < q`, `‖t‖_ℓ ≤ 1/ℓ`, and `z = b/q - 1 ∈ ℤ_ℓ`, the series
   converges in `ℚ_ℓ` and has exact `ℓ`-adic norm `1`, hence is nonzero.
4. Explicit infinite sequence construction for Corollary 7.5: for any sequence
   of levels `q_i ≥ 3`, there exist primes `ℓ_i, r_i` with `t_i = ℓ_i / (ℓ_i + r_i)`
   satisfying (7.7) and pairwise coprimality of `ℓ_i` to all earlier levels and
   earlier numerators/denominators of `t_j, 1 - t_j`.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.FermatTwoPrime

open Polynomial Finset Filter Topology FermatDisk
open scoped Classical

section CuspDivisor

/-- Polynomial factorization `X^q - 1 = ∏_{k ∈ range q} (X - ξ^k)` for a
primitive `q`-th root of unity `ξ` in a field `K` (underlying the `q`-torsion
identity `div((y - ξ^j)/(y - 1)) = q ((0, ξ^j) - (0, 1))` on `x^q + y^q = 1`). -/
theorem X_pow_sub_one_eq_prod {K : Type} [Field K] {q : ℕ} (hq : 0 < q)
    {ξ : K} (hξ : IsPrimitiveRoot ξ q) :
    (X : K[X]) ^ q - 1 = ∏ k ∈ Finset.range q, (X - C (ξ ^ k)) := by
  let P : K[X] := ∏ k ∈ Finset.range q, (X - C (ξ ^ k))
  have hmon1 : ((X : K[X]) ^ q - 1).Monic := monic_X_pow_sub_C 1 hq.ne'
  have hmon2 : P.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (ξ ^ k)
  have hdeg1 : ((X : K[X]) ^ q - 1).natDegree = q := by
    simpa only [map_one] using natDegree_X_pow_sub_C (n := q) (a := (1 : K))
  have hdeg2 : P.natDegree = q := by
    unfold P
    rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C (ξ ^ k),
      Finset.sum_congr rfl (fun k _ => natDegree_X_sub_C (ξ ^ k)),
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hdvd : P ∣ (X : K[X]) ^ q - 1 := by
    unfold P
    have hcop : (Finset.range q : Set ℕ).Pairwise
        (fun i j => IsCoprime (X - C (ξ ^ i)) (X - C (ξ ^ j))) := by
      intro i hi j hj hij
      apply isCoprime_X_sub_C_of_isUnit_sub
      apply IsUnit.mk0
      rw [sub_ne_zero]
      intro heq
      exact hij (hξ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq)
    refine Finset.prod_dvd_of_coprime hcop fun k _ => ?_
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
      ← pow_mul, mul_comm k q, pow_mul, hξ.pow_eq_one, one_pow, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact hmon1.ne_zero hr
  have hr_deg : r.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hr
    rw [hdeg1, natDegree_mul hmon2.ne_zero hr_ne, hdeg2] at h
    omega
  have hr_mon : r.Monic := by
    have h := congrArg Polynomial.leadingCoeff hr
    rw [hmon1.leadingCoeff, leadingCoeff_mul, hmon2.leadingCoeff, one_mul] at h
    exact h.symm
  have hr_eq : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr_mon hr_deg
  rw [hr, hr_eq, mul_one]

/-- Evaluation form on the Fermat curve `x^q + y^q = 1`:
`x^q = 1 - y^q = - ∏_{k ∈ range q} (y - ξ^k)`. -/
theorem fermat_x_pow_factor {K : Type} [Field K] {q : ℕ} (hq : 0 < q)
    {ξ x y : K} (hξ : IsPrimitiveRoot ξ q) (hcurve : x ^ q + y ^ q = 1) :
    x ^ q = - ∏ k ∈ Finset.range q, (y - ξ ^ k) := by
  have heval := congrArg (Polynomial.eval y) (X_pow_sub_one_eq_prod hq hξ)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at heval
  have hx : x ^ q = -(y ^ q - 1) := by
    calc x ^ q = 1 - y ^ q := eq_sub_of_add_eq hcurve
      _ = -(y ^ q - 1) := by ring
  rw [hx, heval]

end CuspDivisor

section EisensteinIrreducibility

/-- Primitivity of the integer binomial `d X^q - c` when `gcd(c, d) = 1` and `q ≥ 1`. -/
theorem binom_isPrimitive {q : ℕ} (hq : 1 ≤ q) {c d : ℤ} (hcop : IsCoprime c d) :
    (C d * (X : ℤ[X]) ^ q - C c).IsPrimitive := by
  let f : ℤ[X] := C d * X ^ q - C c
  have hcoeff0 : f.coeff 0 = -c := by
    simp only [f, coeff_sub, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : 0 ≠ q),
      mul_zero, coeff_C_zero, zero_sub]
  have hcoeffq : f.coeff q = d := by
    simp only [f, coeff_sub, coeff_C_mul, coeff_X_pow_self, mul_one, coeff_C,
      ite_eq_right (by omega : q ≠ 0), sub_zero]
  intro r hr
  obtain ⟨g, hg⟩ := hr
  have h0 : r ∣ c := by
    have hc : r ∣ f.coeff 0 := ⟨g.coeff 0, by dsimp only [f]; rw [hg, coeff_C_mul]⟩
    rw [hcoeff0] at hc
    exact dvd_neg.mp hc
  have h1 : r ∣ d := by
    have hd : r ∣ f.coeff q := ⟨g.coeff q, by dsimp only [f]; rw [hg, coeff_C_mul]⟩
    rw [hcoeffq] at hd
    exact hd
  exact hcop.isUnit_of_dvd' h0 h1

/-- Section 7.5 Eisenstein criterion: if a prime `p` divides `c` to exact exponent `1`
(`p ∣ c`, `¬ p^2 ∣ c`) and does not divide `d` (`¬ p ∣ d`), with `gcd(c, d) = 1` and
`q ≥ 1`, then `d X^q - c` is irreducible in `ℤ[X]`. -/
theorem eisenstein_binom_irreducible_int {p q : ℕ} (hp : Nat.Prime p) (hq : 1 ≤ q)
    {c d : ℤ} (hpdvd : (p : ℤ) ∣ c) (hp2 : ¬ ((p : ℤ) ^ 2 ∣ c))
    (hndvd : ¬ ((p : ℤ) ∣ d)) (hcop : IsCoprime c d) :
    Irreducible (C d * (X : ℤ[X]) ^ q - C c) := by
  let f : ℤ[X] := C d * X ^ q - C c
  have hd_ne : d ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
  have hdeg : f.natDegree = q := by
    have h1 : (C d * (X : ℤ[X]) ^ q).natDegree = q := by
      rw [natDegree_C_mul hd_ne, natDegree_X_pow]
    have h2 : (C c : ℤ[X]).natDegree < (C d * (X : ℤ[X]) ^ q).natDegree := by
      rw [natDegree_C, h1]; omega
    exact (natDegree_sub_eq_left_of_natDegree_lt h2).trans h1
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hdeg_pos : 0 < f.degree := by
    rw [degree_eq_natDegree hf_ne, hdeg]
    exact_mod_cast hq
  have hlead : f.leadingCoeff = d := by
    rw [leadingCoeff, hdeg]
    simp only [f, coeff_sub, coeff_C_mul, coeff_X_pow_self, mul_one, coeff_C,
      ite_eq_right (by omega : q ≠ 0), sub_zero]
  have hcoeff0 : f.coeff 0 = -c := by
    simp only [f, coeff_sub, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : 0 ≠ q),
      mul_zero, coeff_C_zero, zero_sub]
  have hprim : f.IsPrimitive := binom_isPrimitive hq hcop
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP_prime : P.IsPrime := by
    rw [Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hp
  apply Polynomial.irreducible_of_eisenstein_criterion (P := P) hP_prime
  · rw [hlead, Ideal.mem_span_singleton]
    exact hndvd
  · intro n hn
    change (n : WithBot ℕ) < f.degree at hn
    rw [degree_eq_natDegree hf_ne, hdeg] at hn
    have hnq : n < q := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow, ite_eq_right hnq.ne, mul_zero, zero_sub,
      coeff_C]
    by_cases hn0 : n = 0
    · rw [ite_eq_left hn0]; exact dvd_neg.mpr hpdvd
    · rw [ite_eq_right hn0, neg_zero]; exact dvd_zero _
  · exact hdeg_pos
  · rw [hcoeff0, sq, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton, ← sq]
    exact fun h => hp2 (dvd_neg.mp h)
  · exact hprim

/-- Over `ℚ`, `X^q - (c / d)` is irreducible whenever `v_p(c / d) = 1` for some prime `p`. -/
theorem eisenstein_binom_irreducible_rat {p q : ℕ} (hp : Nat.Prime p) (hq : 1 ≤ q)
    {c d : ℤ} (hpdvd : (p : ℤ) ∣ c) (hp2 : ¬ ((p : ℤ) ^ 2 ∣ c))
    (hndvd : ¬ ((p : ℤ) ∣ d)) (hcop : IsCoprime c d) :
    Irreducible ((X : ℚ[X]) ^ q - C ((c : ℚ) / (d : ℚ))) := by
  have hd_ne : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hndvd (h0 ▸ dvd_zero _)
  have hint := eisenstein_binom_irreducible_int hp hq hpdvd hp2 hndvd hcop
  have hprim := binom_isPrimitive hq hcop
  have hirr_map : Irreducible ((C d * (X : ℤ[X]) ^ q - C c).map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hint
  have hmap_eq : (C d * (X : ℤ[X]) ^ q - C c).map (Int.castRingHom ℚ) =
      C (d : ℚ) * ((X : ℚ[X]) ^ q - C ((c : ℚ) / (d : ℚ))) := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, eq_intCast, eq_intCast, mul_sub, ← C_mul,
      mul_div_cancel₀ _ hd_ne]
  rw [hmap_eq] at hirr_map
  have hu : IsUnit (C (d : ℚ) : ℚ[X]) := isUnit_C.mpr (IsUnit.mk0 _ hd_ne)
  exact (associated_unit_mul_left _ _ hu).irreducible_iff.mp hirr_map

end EisensteinIrreducibility

section PadicDiskNonvanishing

/-- Every natural number has `ℓ`-adic norm at most `1`. -/
theorem padic_norm_nat_le_one (ℓ b : ℕ) [Fact ℓ.Prime] : ‖(b : ℚ_[ℓ])‖ ≤ 1 := by
  by_cases hb : b = 0
  · simp [hb]
  have hb_ne : (b : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [Padic.norm_eq_zpow_neg_valuation hb_ne, Padic.valuation_natCast, zpow_neg, zpow_natCast]
  have hℓ : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_le
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hℓ)

/-- For any prime `ℓ` not dividing `q`, the rational number `b / q - 1` lies in `ℤ_[ℓ]`
(i.e. has `ℓ`-adic norm `≤ 1`). -/
theorem param_mem_padicInt {ℓ q b : ℕ} [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ q) :
    ‖((b : ℚ_[ℓ]) / (q : ℚ_[ℓ]) - 1)‖ ≤ 1 := by
  have hq0 : q ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
  have hqnorm : ‖(q : ℚ_[ℓ])‖ = 1 := by
    have hqcast : (q : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    rw [Padic.norm_eq_zpow_neg_valuation hqcast, Padic.valuation_natCast]
    have hmult : multiplicity ℓ q = 0 := by
      rw [Nat.multiplicity_eq_zero_iff]
      exact .inr (.inr hndvd)
    simp [hmult]
  have hbnorm : ‖(b : ℚ_[ℓ])‖ ≤ 1 := padic_norm_nat_le_one ℓ b
  have hdiv : ‖(b : ℚ_[ℓ]) / (q : ℚ_[ℓ])‖ ≤ 1 := by
    rw [norm_div, hqnorm, div_one]
    exact hbnorm
  have hsub : ‖(b : ℚ_[ℓ]) / (q : ℚ_[ℓ]) - 1‖ ≤ max ‖(b : ℚ_[ℓ]) / (q : ℚ_[ℓ])‖ ‖(1 : ℚ_[ℓ])‖ := by
    rw [sub_eq_add_neg]
    simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max ((b : ℚ_[ℓ]) / (q : ℚ_[ℓ])) (-1)
  calc ‖(b : ℚ_[ℓ]) / (q : ℚ_[ℓ]) - 1‖
      ≤ max ‖(b : ℚ_[ℓ]) / (q : ℚ_[ℓ])‖ ‖(1 : ℚ_[ℓ])‖ := hsub
    _ ≤ max 1 1 := max_le_max hdiv (by simp)
    _ = 1 := max_self 1

/-- Ultrametric bound on finite sums in `ℚ_[ℓ]`: if every term has norm `≤ R`
(`R ≥ 0`), then their sum has norm `≤ R`. -/
theorem norm_finset_sum_le_of_forall {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type}
    (s : Finset ι) (f : ι → ℚ_[ℓ]) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) :
    ‖∑ i ∈ s, f i‖ ≤ R := by
  induction s using Finset.induction_on with
  | empty => simpa using hR
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hf i (Finset.mem_insert_self i s)
    · exact ih fun j hj => hf j (Finset.mem_insert_of_mem hj)

/-- Ultrametric bound on convergent infinite sums in `ℚ_[ℓ]`: if `f` is summable
and `‖f n‖ ≤ R` for all `n` (`R ≥ 0`), then `‖∑' n, f n‖ ≤ R`. -/
theorem norm_tsum_le_of_forall {ℓ : ℕ} [Fact ℓ.Prime] {f : ℕ → ℚ_[ℓ]}
    (hf : Summable f) {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ n, ‖f n‖ ≤ R) :
    ‖∑' n : ℕ, f n‖ ≤ R := by
  have hhas : HasSum f (∑' n : ℕ, f n) := hf.hasSum
  have htend : Tendsto (fun s : Finset ℕ => ‖∑ n ∈ s, f n‖) atTop (𝓝 ‖∑' n : ℕ, f n‖) :=
    (continuous_norm.tendsto _).comp hhas
  exact le_of_tendsto htend (Eventually.of_forall fun s =>
    norm_finset_sum_le_of_forall s f hR fun n _ => hbound n)

/-- **Section 7.5 eq. (7.8) convergence and `ℓ`-adic unit theorem**:
For a prime `ℓ > 2q`, `1 ≤ a < q`, `‖t‖_ℓ ≤ 1/ℓ`, and any `z : ℤ_[ℓ]`
(in particular `z = b/q - 1`), the local abelian integral series
`∑_{n ≥ 0} C(z, n) (-t)^n / (a + qn)` converges in `ℚ_[ℓ]` and has exact
`ℓ`-adic norm `1`, hence is nonzero. -/
theorem disk_series_summable_and_unit {ℓ q a : ℕ} [Fact ℓ.Prime]
    (hq : 2 * q < ℓ) (ha : 0 < a) (haq : a < q)
    {t : ℚ_[ℓ]} (ht : ‖t‖ ≤ (ℓ : ℝ)⁻¹) (z : ℤ_[ℓ]) :
    Summable (summand q a t z) ∧
      ‖∑' n : ℕ, summand q a t z n‖ = 1 ∧
      (∑' n : ℕ, summand q a t z n) ≠ 0 := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).pos
  have hr_lt : (2 * (q : ℝ)) / (ℓ : ℝ) < 1 := by
    rw [div_lt_one hℓ_pos]
    exact_mod_cast hq
  have hr_nonneg : 0 ≤ (2 * (q : ℝ)) / (ℓ : ℝ) := by positivity
  have htail_bound : ∀ n : ℕ, ‖summand q a t z (n + 1)‖ ≤ ((2 * (q : ℝ)) / (ℓ : ℝ)) ^ (n + 1) :=
    fun n => coefficient_bound ha haq ht z (Nat.succ_pos n)
  have htail_le_r : ∀ n : ℕ, ‖summand q a t z (n + 1)‖ ≤ (2 * (q : ℝ)) / (ℓ : ℝ) := by
    intro n
    calc ‖summand q a t z (n + 1)‖
        ≤ ((2 * (q : ℝ)) / (ℓ : ℝ)) ^ (n + 1) := htail_bound n
      _ ≤ ((2 * (q : ℝ)) / (ℓ : ℝ)) ^ 1 :=
          pow_le_pow_of_le_one hr_nonneg hr_lt.le (Nat.succ_pos n)
      _ = (2 * (q : ℝ)) / (ℓ : ℝ) := pow_one _
  have hgeom : Summable (fun n : ℕ => ((2 * (q : ℝ)) / (ℓ : ℝ)) ^ (n + 1)) := by
    simpa only [pow_succ'] using
      (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left ((2 * (q : ℝ)) / (ℓ : ℝ))
  have hsum_tail : Summable (fun n : ℕ => summand q a t z (n + 1)) :=
    Summable.of_norm_bounded hgeom htail_bound
  have hsum : Summable (summand q a t z) := (summable_nat_add_iff 1).mp hsum_tail
  have htail_norm : ‖∑' n : ℕ, summand q a t z (n + 1)‖ ≤ (2 * (q : ℝ)) / (ℓ : ℝ) :=
    norm_tsum_le_of_forall hsum_tail hr_nonneg htail_le_r
  have h0_eq : summand q a t z 0 = 1 / (a : ℚ_[ℓ]) := by
    simp [summand]
  have h0_norm : ‖summand q a t z 0‖ = 1 := by
    rw [h0_eq, norm_div, norm_one]
    have ha_ne : (a : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hndvd_a : ¬ ℓ ∣ a := Nat.not_dvd_of_pos_of_lt ha (by omega)
    have hmult : multiplicity ℓ a = 0 :=
      Nat.multiplicity_eq_zero_iff.mpr (.inr (.inr hndvd_a))
    rw [Padic.norm_eq_zpow_neg_valuation ha_ne, Padic.valuation_natCast, hmult]
    simp
  have hsplit : (∑' n : ℕ, summand q a t z n) =
      summand q a t z 0 + ∑' n : ℕ, summand q a t z (n + 1) :=
    hsum.tsum_eq_zero_add
  have hnorm_lt : ‖∑' n : ℕ, summand q a t z (n + 1)‖ < ‖summand q a t z 0‖ := by
    rw [h0_norm]
    exact htail_norm.trans_lt hr_lt
  have hnorm_eq : ‖∑' n : ℕ, summand q a t z n‖ = 1 := by
    rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hnorm_lt.ne',
      max_eq_left hnorm_lt.le, h0_norm]
  have hne : (∑' n : ℕ, summand q a t z n) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_eq
    norm_num at hnorm_eq
  exact ⟨hsum, hnorm_eq, hne⟩

end PadicDiskNonvanishing

section Corollary75Sequence

/-- Recursive step choosing a prime `ℓ > max (2 * q) prevBound`, a prime `r > max q ℓ`,
and updating the running upper bound `max prevBound (q + ℓ + r)`. -/
def stepCor75 (qi prevBound : ℕ) : ℕ × ℕ × ℕ :=
  let ℓi := Classical.choose (Nat.exists_infinite_primes (max (2 * qi) prevBound + 1))
  let ri := Classical.choose (Nat.exists_infinite_primes (max qi ℓi + 1))
  (ℓi, ri, max prevBound (qi + ℓi + ri))

/-- Recursive state sequence for Corollary 7.5. -/
def seqCor75 (q : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => stepCor75 (q 0) 0
  | i + 1 => stepCor75 (q (i + 1)) (seqCor75 q i).2.2

/-- Properties of a single `stepCor75` call. -/
theorem stepCor75_spec (qi prevBound : ℕ) :
    let st := stepCor75 qi prevBound
    Nat.Prime st.1 ∧ Nat.Prime st.2.1 ∧
      2 * qi < st.1 ∧ prevBound < st.1 ∧
      qi < st.2.1 ∧ st.1 < st.2.1 ∧
      prevBound ≤ st.2.2 ∧ qi + st.1 + st.2.1 ≤ st.2.2 := by
  dsimp only [stepCor75]
  have hℓ := Classical.choose_spec (Nat.exists_infinite_primes (max (2 * qi) prevBound + 1))
  have hr := Classical.choose_spec (Nat.exists_infinite_primes
    (max qi (Classical.choose (Nat.exists_infinite_primes (max (2 * qi) prevBound + 1))) + 1))
  refine ⟨hℓ.2, hr.2, ?_, ?_, ?_, ?_, le_max_left _ _, le_max_right _ _⟩ <;> omega

/-- Monotonicity of the running upper bound in `seqCor75`. -/
theorem seqCor75_bound_mono (q : ℕ → ℕ) {j k : ℕ} (hjk : j ≤ k) :
    (seqCor75 q j).2.2 ≤ (seqCor75 q k).2.2 := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have hstep := stepCor75_spec (q (m + 1)) (seqCor75 q m).2.2
    exact ih.trans hstep.2.2.2.2.2.2.1

/-- **Corollary 7.5 explicit infinite sequence**: for any sequence of Fermat levels
`q : ℕ → ℕ` with `q i ≥ 3`, there exist sequences of primes `ℓ, r : ℕ → ℕ` such that
setting `t_i = ℓ_i / (ℓ_i + r_i) ∈ ℚ ∩ (0, 1)`:
- `ℓ_i` and `r_i` are distinct primes with `ℓ_i > 2 q_i` and `r_i ∤ q_i`,
- `gcd(ℓ_i, ℓ_i + r_i) = 1` and `gcd(r_i, ℓ_i + r_i) = 1`,
- for every `j < i`, `ℓ_i` is coprime to `q_j`, `ℓ_j`, `r_j`, and `ℓ_j + r_j`. -/
theorem cor75_sequence_exists (q : ℕ → ℕ) (hq : ∀ i, 3 ≤ q i) :
    ∃ (ℓ r : ℕ → ℕ),
      (∀ i, Nat.Prime (ℓ i)) ∧
      (∀ i, Nat.Prime (r i)) ∧
      (∀ i, 2 * q i < ℓ i) ∧
      (∀ i, ¬ r i ∣ q i) ∧
      (∀ i, ℓ i ≠ r i) ∧
      (∀ i, Nat.Coprime (ℓ i) (ℓ i + r i)) ∧
      (∀ i, Nat.Coprime (r i) (ℓ i + r i)) ∧
      (∀ i j, j < i →
        Nat.Coprime (ℓ i) (q j) ∧
        Nat.Coprime (ℓ i) (ℓ j) ∧
        Nat.Coprime (ℓ i) (r j) ∧
        Nat.Coprime (ℓ i) (ℓ j + r j)) := by
  let ℓ : ℕ → ℕ := fun i => (seqCor75 q i).1
  let r : ℕ → ℕ := fun i => (seqCor75 q i).2.1
  have hspec : ∀ i, Nat.Prime (ℓ i) ∧ Nat.Prime (r i) ∧ 2 * q i < ℓ i ∧
      q i < r i ∧ ℓ i < r i ∧ q i + ℓ i + r i ≤ (seqCor75 q i).2.2 := by
    intro i
    cases i with
    | zero =>
      have h := stepCor75_spec (q 0) 0
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    | succ k =>
      have h := stepCor75_spec (q (k + 1)) (seqCor75 q k).2.2
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  have hℓ_prime : ∀ i, Nat.Prime (ℓ i) := fun i => (hspec i).1
  have hr_prime : ∀ i, Nat.Prime (r i) := fun i => (hspec i).2.1
  have hℓ_gt : ∀ i, 2 * q i < ℓ i := fun i => (hspec i).2.2.1
  have hr_gt_q : ∀ i, q i < r i := fun i => (hspec i).2.2.2.1
  have hr_gt_ℓ : ∀ i, ℓ i < r i := fun i => (hspec i).2.2.2.2.1
  have hne : ∀ i, ℓ i ≠ r i := fun i => (hr_gt_ℓ i).ne
  have hr_ndvd : ∀ i, ¬ r i ∣ q i := fun i =>
    Nat.not_dvd_of_pos_of_lt (by have := hq i; omega) (hr_gt_q i)
  have hcop_ℓ : ∀ i, Nat.Coprime (ℓ i) (ℓ i + r i) := fun i => by
    rw [Nat.coprime_self_add_right]
    exact (Nat.coprime_primes (hℓ_prime i) (hr_prime i)).mpr (hne i)
  have hcop_r : ∀ i, Nat.Coprime (r i) (ℓ i + r i) := fun i => by
    rw [add_comm, Nat.coprime_self_add_right]
    exact (Nat.coprime_primes (hr_prime i) (hℓ_prime i)).mpr (hne i).symm
  refine ⟨ℓ, r, hℓ_prime, hr_prime, hℓ_gt, hr_ndvd, hne, hcop_ℓ, hcop_r, ?_⟩
  intro i j hji
  cases i with
  | zero => omega
  | succ k =>
    have hstep := stepCor75_spec (q (k + 1)) (seqCor75 q k).2.2
    have hmono := seqCor75_bound_mono q (by omega : j ≤ k)
    have hprev := (hspec j).2.2.2.2.2
    have hbig : q j + ℓ j + r j < ℓ (k + 1) := lt_of_le_of_lt (hprev.trans hmono) hstep.2.2.2.1
    have hqj_pos : 0 < q j := by have := hq j; omega
    have hℓj_pos : 0 < ℓ j := (hℓ_prime j).pos
    have hrj_pos : 0 < r j := (hr_prime j).pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hℓ_prime (k + 1)).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hqj_pos (by omega))
    · exact (hℓ_prime (k + 1)).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hℓj_pos (by omega))
    · exact (hℓ_prime (k + 1)).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hrj_pos (by omega))
    · exact (hℓ_prime (k + 1)).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

end Corollary75Sequence

end OddZeta.V3.FermatTwoPrime

end

#lint+ docBlameThm
