module

import Batteries.Tactic.Lint
public import OddZeta.CurvePeriods
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Int.GCD
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.EReal.Basic
public import OddZeta.Fractions

/-! # OddZeta.Subspace · v0.2.0 -/

@[expose] public section

/-! ## Exact external boundary for (C) (§§6–9)

The field is defined in OddZeta.CurvePeriods. The first proposition
has the statement of OpenAI, math, revision
0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean,
lines 186–197. Its coordinate specialization is proved below. Both
use the Pi sup norm on exactly the same type of integer vectors.
-/

noncomputable section
namespace OddZeta.Curve

/-- Supply the primality instance used for the local absolute value. -/
local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- The full external integer subspace inequality, recorded as an input. -/
structure IntegerSubspace : Prop where
  /-- At the finite places the coefficients may be arbitrary algebraic numbers. -/
  integer_subspace (S : Finset Nat.Primes) (d : Type) [Fintype d]
    (hd : 2 ≤ Fintype.card d) (A : Matrix d d ℂ) (B : ∀ p : S, Matrix d d (PadicAlgCl p.val.val))
    (ha : LinearIndependent ℂ A.row)
    (hb : ∀ p, LinearIndependent (PadicAlgCl p.val.val) (B p).row)
    (hA : ∀ i j, A i j ∈ curvePeriodField)
    (hB : ∀ p i j, IsAlgebraic ℚ (B p i j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Finset (Submodule ℚ (d → ℚ)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → ℤ, x ≠ 0 →
        (∏ i, ‖A.mulVec (fun j => x j) i‖) *
          (∏ p : S, ∏ i, ‖(B p).mulVec (fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
        ∃ W ∈ U, (fun j => (x j : ℚ)) ∈ W

/-- Hypothesis (C), retaining only coordinate forms at the finite places. -/
structure CoordinateSubspace : Prop where
  /-- Same ambient norm and threshold, with the p-adic coordinate factors. -/
  coordinate (S : Finset Nat.Primes) (d : Type) [Fintype d]
    (hd : 2 ≤ Fintype.card d) (A : Matrix d d ℂ)
    (ha : LinearIndependent ℂ A.row)
    (hA : ∀ i j, A i j ∈ curvePeriodField) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Finset (Submodule ℚ (d → ℚ)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → ℤ, x ≠ 0 →
        (∏ i, ‖A.mulVec (fun j => x j) i‖) *
          (∏ p : S, ∏ i, ‖(x i : ℚ_[p.val.val])‖) ≤ ‖x‖ ^ (-ε) →
        ∃ W ∈ U, (fun j => (x j : ℚ)) ∈ W

/-- Extension of the p-adic norm does not change any integer factor. -/
theorem padic_integer_norm (p : Nat.Primes) (x : ℤ) :
    ‖(x : PadicAlgCl p.val)‖ = ‖(x : ℚ_[p.val])‖ := by
  rw [← map_intCast (algebraMap ℚ_[p.val] (PadicAlgCl p.val))]
  exact PadicAlgCl.norm_extends _ _

/-- The external assertion implies precisely the version used here. -/
theorem IntegerSubspace.toCoordinate (hyp : IntegerSubspace) : CoordinateSubspace := by
  classical
  constructor
  intro S d _ hd A ha hA ε hε
  let B := fun p : S => (1 : Matrix d d (PadicAlgCl p.val.val))
  have hb (p : S) : LinearIndependent (PadicAlgCl p.val.val) (B p).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero (by simp [B])
  have hB (p : S) (i j : d) : IsAlgebraic ℚ (B p i j) := by
    rw [show B p = 1 from rfl, Matrix.one_apply]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  obtain ⟨U,hU,h⟩ := hyp.integer_subspace S d hd A B ha hb hA hB ε hε
  refine ⟨U,hU,fun x hx he => h x hx ?_⟩
  simpa only [B, Matrix.one_mulVec, padic_integer_norm] using he

/-- The archimedean special case with the empty product removed. -/
theorem CoordinateSubspace.arch (hyp : CoordinateSubspace) (d : Type) [Fintype d]
    (hd : 2 ≤ Fintype.card d) (A : Matrix d d ℂ)
    (ha : LinearIndependent ℂ A.row) (hA : ∀ i j, A i j ∈ curvePeriodField)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Finset (Submodule ℚ (d → ℚ)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → ℤ, x ≠ 0 →
        (∏ i, ‖A.mulVec (fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
        ∃ W ∈ U, (fun j => (x j : ℚ)) ∈ W := by
  simpa using hyp.coordinate ∅ d hd A ha hA ε hε

end OddZeta.Curve
end

/-! ## Uniform separation from a finite union of rational lines (§§8–9) -/

noncomputable section
namespace OddZeta.Curve

/-- A nonzero rational linear functional evaluated in the coordinate basis. -/
theorem linear_two (f : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) (x : Fin 2 → ℚ) :
    f x = x 0 * f ![1,0] + x 1 * f ![0,1] := by
  have he : x = x 0 • ![(1 : ℚ),0] + x 1 • ![(0 : ℚ),1] := by
    funext i
    fin_cases i <;> simp
  exact (congrArg f he).trans (by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul])

/-- On a proper rational subspace, either all first coordinates vanish or
the other coordinate is a fixed rational multiple of the first. -/
theorem rational_slope (W : Submodule ℚ (Fin 2 → ℚ)) (hw : W ≠ ⊤) :
    ∃ r : ℚ, ∀ x ∈ W, x 0 ≠ 0 → x 1 = x 0 * r := by
  obtain ⟨f,hf,hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hw)
  let a : ℚ := f ![1,0]
  let b : ℚ := f ![0,1]
  have h (x : Fin 2 → ℚ) : f x = x 0 * a + x 1 * b := linear_two f x
  refine ⟨-a/b, fun x hx hx0 => ?_⟩
  have he := LinearMap.mem_ker.mp (hker hx)
  rw [h x] at he
  have hb : b ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at he
    have ha := (mul_eq_zero.mp he).resolve_left hx0
    apply hf
    apply LinearMap.ext
    intro y
    rw [h y, ha, h0, mul_zero, mul_zero, add_zero]
    rfl
  rw [← mul_div_assoc, eq_div_iff hb, mul_neg]
  exact eq_neg_of_add_eq_zero_right he

/-- On the exceptional lines the irrational slope gives a positive,
uniform linear lower bound, without any asymptotic notation. -/
theorem union_separation {ξ : ℝ} (hi : Irrational ξ)
    (U : Finset (Submodule ℚ (Fin 2 → ℚ))) (hU : ∀ W ∈ U, W ≠ ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∀ q p : ℤ, q ≠ 0 →
      (∃ W ∈ U, ![(q : ℚ), (p : ℚ)] ∈ W) →
      c * |(q : ℝ)| ≤ |(q : ℝ) * ξ - p| := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert W U _ ih =>
    obtain ⟨r,hr⟩ := rational_slope W (hU W (Finset.mem_insert_self _ _))
    obtain ⟨c,hc,h⟩ := ih (fun V hV => hU V (Finset.mem_insert_of_mem hV))
    refine ⟨min |ξ - (r : ℝ)| c, lt_min (abs_pos.mpr (sub_ne_zero.mpr (hi.ne_rat r))) hc,
      fun q p hq he => ?_⟩
    obtain ⟨V,hV,hx⟩ := he
    rcases Finset.mem_insert.mp hV with rfl | hV
    · have ee : (p : ℚ) = (q : ℚ) * r := hr _ hx (Int.cast_ne_zero.mpr hq)
      have ee' : (p : ℝ) = (q : ℝ) * r := by exact_mod_cast ee
      rw [ee', ← mul_sub, abs_mul, mul_comm |(q : ℝ)|]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
        (h q p hq ⟨V,hV,hx⟩)

/-- A nonzero integer has absolute value at least one in the reals. -/
theorem one_le_abs_cast {q : ℤ} (hq : q ≠ 0) : 1 ≤ |(q : ℝ)| := by
  have h : (1 : ℤ) ≤ |q| := Int.add_one_le_of_lt (abs_pos.mpr hq)
  exact_mod_cast h

/-- The height bound on the strip is uniform for arbitrary signs of both inputs. -/
theorem strip_height {ξ : ℝ} {q p : ℤ} (hq : q ≠ 0)
    (hs : |(q : ℝ) * ξ - p| ≤ 3) :
    ‖![q,p]‖ ≤ (|ξ| + 3) * |(q : ℝ)| := by
  have h1 := one_le_abs_cast hq
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖q‖ ≤ _
    rw [Int.norm_eq_abs]
    nlinarith [mul_nonneg (abs_nonneg ξ) (abs_nonneg (q : ℝ))]
  · change ‖p‖ ≤ _
    have h := abs_sub_le (p : ℝ) ((q : ℝ)*ξ) 0
    rw [sub_zero, sub_zero, abs_sub_comm, abs_mul] at h
    rw [Int.norm_eq_abs]
    linarith

end OddZeta.Curve
end

/-! ## Exact S-parts and the finite-place norms (§§7–9) -/

noncomputable section
namespace OddZeta.Curve

open Finset

/-- Supply the primality instance used for the local absolute value. -/
local instance primeFactLocal (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- Product of the indicated primes with their full exponents in a natural number.
The value at zero uses the Mathlib convention for factorization. -/
def sPart (S : Finset Nat.Primes) (n : ℕ) : ℕ :=
  ∏ p ∈ S, p.val ^ n.factorization p.val

/-- Squarefree product of the primes in S. -/
def primeBase (S : Finset Nat.Primes) : ℕ := ∏ p ∈ S, p.val

/-- The squarefree modulus is always positive, also for the empty set. -/
theorem primeBase_pos (S : Finset Nat.Primes) : 0 < primeBase S :=
  prod_pos (fun p _ => p.property.pos)

/-- The product of prime powers is positive. -/
theorem sPart_pos (S : Finset Nat.Primes) (n : ℕ) : 0 < sPart S n :=
  prod_pos (fun p _ => pow_pos p.property.pos _)

/-- The empty set of places gives the trivial part. -/
@[simp] theorem sPart_empty (n : ℕ) : sPart ∅ n = 1 := by simp [sPart]

/-- Multiplicity is additive on nonzero products. -/
theorem sPart_mul (S : Finset Nat.Primes) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sPart S (a*b) = sPart S a * sPart S b := by
  simp only [sPart, Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add, prod_mul_distrib]

/-- The S-part preserves divisibility for positive numbers. -/
theorem sPart_dvd_sPart (S : Finset Nat.Primes) {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) :
    sPart S d ∣ sPart S n := by
  have he := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn hd) hn).mpr hd
  exact prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow _ (he p.val))

/-- At each prime in S the original multiplicity is retained. -/
theorem sPart_factor (S : Finset Nat.Primes) (n : ℕ) (p : Nat.Primes) :
    (sPart S n).factorization p.val = if p ∈ S then n.factorization p.val else 0 := by
  rw [sPart, Nat.factorization_prod_apply (fun q _ => pow_ne_zero _ q.property.ne_zero)]
  have h (q : Nat.Primes) :
      (q.val ^ n.factorization q.val).factorization p.val =
        if q = p then n.factorization q.val else 0 := by
    rw [q.property.factorization_pow, Finsupp.single_apply]
    have e : q.val = p.val ↔ q = p := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [e]
  simp only [h, sum_ite_eq']

/-- The local product is a divisor of the original integer. -/
theorem sPart_dvd (S : Finset Nat.Primes) (n : ℕ) : sPart S n ∣ n := by
  by_cases h : n = 0
  · rw [h]
    exact dvd_zero _
  refine (Nat.factorization_le_iff_dvd (sPart_pos S n).ne' h).mp ?_
  intro k
  by_cases hk : k.Prime
  · have he := sPart_factor S n ⟨k,hk⟩
    dsimp only at he
    rw [he]
    split
    · exact le_rfl
    · exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hk]
    exact Nat.zero_le _

/-- Equality to the specified S-part is equivalent to removing all the
primes in S from the quotient. -/
theorem sPart_eq_one_iff (S : Finset Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    sPart S n = 1 ↔ n.Coprime (primeBase S) := by
  rw [primeBase, Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    rw [Nat.coprime_comm, p.property.coprime_iff_not_dvd]
    intro hd
    have he := sPart_factor S n p
    rw [h, Nat.factorization_one, Finsupp.zero_apply, ite_eq_left hp] at he
    exact (p.property.factorization_pos_of_dvd hn hd).ne he
  · intro h
    refine prod_eq_one ?_
    intro p hp
    have he := p.property.coprime_iff_not_dvd.mp (h p hp).symm
    rw [Nat.factorization_eq_zero_of_not_dvd he, pow_zero]

/-- Multiplication by a supported integer fixes the prescribed powers
exactly when the residual factor is prime to the modulus. -/
theorem sPart_exact (S : Finset Nat.Primes) {P a : ℕ} (hP : sPart S P = P) (ha : a ≠ 0) :
    sPart S (P*a) = P ↔ a.Coprime (primeBase S) := by
  have hp : 0 < P := hP ▸ sPart_pos S P
  rw [sPart_mul S hp.ne' ha, hP, ← sPart_eq_one_iff S ha]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hp (h.trans (mul_one _).symm),
    fun h => by rw [h, mul_one]⟩

/-- The rational local norm at a single prime is the reciprocal of its full power. -/
theorem local_factor (p : Nat.Primes) {n : ℤ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p.val])‖ = ((p.val : ℝ)^n.natAbs.factorization p.val)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hn), Padic.valuation_intCast,
    zpow_neg, zpow_natCast, Nat.factorization_def _ p.property]
  rfl

/-- The finite-place product in the coordinate subspace theorem. -/
theorem local_product (S : Finset Nat.Primes) {n : ℤ} (hn : n ≠ 0) :
    (∏ p : S, ‖(n : ℚ_[p.val.val])‖) = (sPart S n.natAbs : ℝ)⁻¹ := by
  simp only [local_factor _ hn, sPart, Nat.cast_prod, Nat.cast_pow, prod_inv_distrib]
  rw [← prod_coe_sort S]

end OddZeta.Curve
end

/-! ## From the integer subspace input to the full quantitative strip (§9) -/

noncomputable section
namespace OddZeta.Curve

open Finset Matrix

/-- Supply the primality instance used for the local absolute value. -/
local instance primeFactRidout (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- The two real linear forms, in the order q,p. -/
def pairForms (ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![1,0; (ξ : ℂ),-1]

/-- Independence of the two forms over the complex numbers. -/
theorem pair_independent (ξ : ℝ) : LinearIndependent ℂ (pairForms ξ).row :=
  linearIndependent_rows_of_det_ne_zero (by simp [det_fin_two, pairForms])

/-- Every required coefficient is in the specified field. -/
theorem pair_coeff {ξ : ℝ} (hx : (ξ : ℂ) ∈ curvePeriodField) :
    ∀ i j, pairForms ξ i j ∈ curvePeriodField := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact curvePeriodField.one_mem
  · exact curvePeriodField.zero_mem
  · exact hx
  · exact curvePeriodField.neg_mem curvePeriodField.one_mem

/-- Exact value of the archimedean product. -/
theorem pair_arch (ξ : ℝ) (q p : ℤ) :
    (∏ i, ‖(pairForms ξ).mulVec (fun j => (![q,p] j : ℂ)) i‖) =
      |(q : ℝ)| * |(q : ℝ)*ξ-p| := by
  rw [Fin.prod_univ_two]
  have h1 : (pairForms ξ).mulVec (fun j => (![q,p] j : ℂ)) 0 = ((q : ℝ) : ℂ) := by
    simp [pairForms, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : (pairForms ξ).mulVec (fun j => (![q,p] j : ℂ)) 1 = (((q : ℝ)*ξ-p : ℝ) : ℂ) := by
    simp [pairForms, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [h1,h2,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]

/-- Exact product over the finite places. -/
theorem pair_finite (S : Finset Nat.Primes) {q p : ℤ} (hq : q ≠ 0) (hp : p ≠ 0) :
    (∏ r : S, ∏ i, ‖(![q,p] i : ℚ_[r.val.val])‖) =
      (sPart S (p*q).natAbs : ℝ)⁻¹ := by
  rw [← local_product S (mul_ne_zero hp hq)]
  apply prod_congr rfl
  intro r _
  rw [Fin.prod_univ_two, Int.cast_mul, norm_mul, mul_comm]
  rfl

/-- Comparison between the archimedean size of a product and its S-part. -/
theorem sPart_pair_bound (S : Finset Nat.Primes) {ξ : ℝ} {q p : ℤ}
    (hq : q ≠ 0) (hp : p ≠ 0) (hs : |(q : ℝ)*ξ-p| ≤ 3) :
    (sPart S (p*q).natAbs : ℝ) ≤ (|ξ|+3) * |(q : ℝ)| * |(q : ℝ)| := by
  have h : (sPart S (p*q).natAbs : ℝ) ≤ ((p*q).natAbs : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hp hq)) (sPart_dvd S _))
  have h1 : ‖p‖ ≤ (|ξ|+3) * |(q : ℝ)| := le_trans (norm_le_pi_norm ![q,p] 1) (strip_height hq hs)
  rw [Int.norm_eq_abs] at h1
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))

/-- The exact two-variable property used in the counting argument. -/
def RidoutStrip (S : Finset Nat.Primes) (ξ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ p q : ℤ, p ≠ 0 → q ≠ 0 →
    |(q : ℝ)*ξ-p| ≤ 3 →
    c * (sPart S (p*q).natAbs : ℝ) * |(q : ℝ)| ^ (-η) ≤ |(q : ℝ)| * |(q : ℝ)*ξ-p|

/-- Full strip estimate, including nonprimitive pairs, with a positive constant
independent of the prescribed prime powers. -/
theorem CoordinateSubspace.ridout (hyp : CoordinateSubspace) (S : Finset Nat.Primes)
    {ξ : ℝ} (hx : (ξ : ℂ) ∈ curvePeriodField) (hi : Irrational ξ) : RidoutStrip S ξ := by
  intro η hη
  obtain ⟨U,hU,covered⟩ := hyp.coordinate S (Fin 2) (by simp) (pairForms ξ)
    (pair_independent ξ) (pair_coeff hx) η hη
  obtain ⟨d,hd,separate⟩ := union_separation hi U hU
  let K := |ξ|+3
  have hK : 0 < K := by unfold K; positivity
  refine ⟨min (d/K) (K ^ (-η)), lt_min (div_pos hd hK) (Real.rpow_pos_of_pos hK _),
    fun p q hp hq hs => ?_⟩
  have hpos : 0 < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq)
  have hpart : 0 < (sPart S (p*q).natAbs : ℝ) := Nat.cast_pos.mpr (sPart_pos S _)
  have hq0 : ![q,p] ≠ (0 : Fin 2 → ℤ) := fun h => hq (congrFun h 0)
  by_cases he : |(q : ℝ)| * |(q : ℝ)*ξ-p| * (sPart S (p*q).natAbs : ℝ)⁻¹ ≤
      ‖![q,p]‖ ^ (-η)
  · have hw := covered ![q,p] hq0 (by rw [pair_arch, pair_finite S hq hp]; exact he)
    have e : (fun j => (![q,p] j : ℚ)) = ![(q : ℚ),(p : ℚ)] := by
      funext j
      fin_cases j <;> rfl
    rw [e] at hw
    have hb := separate q p hq hw
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos (one_le_abs_cast hq) (neg_nonpos.mpr hη.le)
    calc
      _ ≤ (d/K) * (K * |(q : ℝ)| * |(q : ℝ)|) * 1 :=
        mul_le_mul (mul_le_mul (min_le_left _ _) (sPart_pair_bound S hq hp hs)
          hpart.le (by positivity)) hpow (by positivity) (by positivity)
      _ = |(q : ℝ)| * (d * |(q : ℝ)|) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hpos.le
  · have htop : (K * |(q : ℝ)|) ^ (-η) ≤ ‖![q,p]‖ ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hq0) (strip_height hq hs) (neg_nonpos.mpr hη.le)
    rw [Real.mul_rpow hK.le hpos.le] at htop
    have hg := htop.trans (le_of_not_ge he)
    rw [← div_eq_mul_inv, le_div_iff₀ hpart] at hg
    rw [mul_right_comm]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hpart.le) hg

end OddZeta.Curve
end

/-! ## From primitive Ridout pairs to the unrestricted strip (§8) -/

noncomputable section
namespace OddZeta.Curve

/-- Removing a common positive factor gives a primitive pair in the same quadrant. -/
theorem primitive_pair {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ (g : ℕ) (a b : ℤ), 0 < g ∧ a ≠ 0 ∧ b ≠ 0 ∧
      a.natAbs.Coprime b.natAbs ∧ p = g*a ∧ q = g*b := by
  let g := p.natAbs.gcd q.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hp))
  obtain ⟨a,ha⟩ := Int.natCast_dvd.mpr (show g ∣ p.natAbs from Nat.gcd_dvd_left _ _)
  obtain ⟨b,hb⟩ := Int.natCast_dvd.mpr (show g ∣ q.natAbs from Nat.gcd_dvd_right _ _)
  refine ⟨g,a,b,hg,fun h => hp (by rw [ha,h,mul_zero]),
    fun h => hq (by rw [hb,h,mul_zero]),?_,ha,hb⟩
  have he : g = p.natAbs.gcd q.natAbs := rfl
  rw [ha,hb,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left] at he
  exact Nat.eq_of_mul_eq_mul_left hg (he.symm.trans (Nat.mul_one g).symm)

/-- The local product gains at most the square of the common factor. -/
theorem scaled_product_part (S : Finset Nat.Primes) {a b : ℤ} {g : ℕ}
    (hg : 0 < g) (ha : a ≠ 0) (hb : b ≠ 0) :
    (sPart S ((g*a)*(g*b)).natAbs : ℝ) ≤
      (g : ℝ)^2 * sPart S (a*b).natAbs := by
  have h1 := Int.natAbs_ne_zero.mpr (mul_ne_zero ha hb)
  have ht : sPart S (g^2) ≤ g^2 := Nat.le_of_dvd (by positivity) (sPart_dvd _ _)
  rw [show (g*a)*(g*b) = ((g^2 : ℕ) : ℤ)*(a*b) by push_cast; ring,
    Int.natAbs_mul, Int.natAbs_natCast,sPart_mul S (pow_ne_zero _ hg.ne') h1]
  exact_mod_cast Nat.mul_le_mul_right _ ht

/-- In the two-variable strip estimate it is equivalent to restrict to
primitive pairs. The same constant works after removing a common factor. -/
theorem ridout_iff_primitive (S : Finset Nat.Primes) (ξ : ℝ) :
    RidoutStrip S ξ ↔ ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧
      ∀ p q : ℤ, p ≠ 0 → q ≠ 0 → p.natAbs.Coprime q.natAbs →
      |(q : ℝ)*ξ-p| ≤ 3 →
      c * (sPart S (p*q).natAbs : ℝ) * |(q : ℝ)| ^ (-η) ≤ |(q : ℝ)| * |(q : ℝ)*ξ-p| := by
  constructor
  · intro h η hη
    obtain ⟨c,hc,hg⟩ := h η hη
    exact ⟨c,hc,fun p q hp hq _ => hg p q hp hq⟩
  intro h η hη
  obtain ⟨c,hc,hg⟩ := h η hη
  refine ⟨c,hc,?_⟩
  intro p q hp hq hstrip
  obtain ⟨g,a,b,hg0,ha,hb,hab,rfl,rfl⟩ := primitive_pair hp hq
  have h1 : 1 ≤ (g : ℝ) := by exact_mod_cast hg0
  have hgp := zero_lt_one.trans_le h1
  have he : |(((g : ℤ)*b : ℤ) : ℝ)*ξ - (((g : ℤ)*a : ℤ) : ℝ)| =
      g * |(b : ℝ)*ξ - a| := by
    push_cast
    rw [mul_assoc,← mul_sub,abs_mul, abs_of_pos hgp]
  have hq' : |(((g : ℤ)*b : ℤ) : ℝ)| = g * |(b : ℝ)| := by
    push_cast
    rw [abs_mul,abs_of_pos hgp]
  rw [he] at hstrip
  have hu := hg a b ha hb hab ((le_mul_of_one_le_left (abs_nonneg _) h1).trans hstrip)
  have ht := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (Int.cast_ne_zero.mpr hb))
    (le_mul_of_one_le_left (abs_nonneg _) h1) (neg_nonpos.mpr hη.le)
  rw [he,hq']
  calc
    _ ≤ c * ((g : ℝ)^2 * sPart S (a*b).natAbs) * |(b : ℝ)| ^ (-η) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (scaled_product_part S hg0 ha hb) hc.le)
        ht (by positivity) (by positivity)
    _ = (g : ℝ)^2 * (c * sPart S (a*b).natAbs * |(b : ℝ)| ^ (-η)) := by ring
    _ ≤ (g : ℝ)^2 * (|(b : ℝ)| * |(b : ℝ)*ξ-a|) :=
      mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ = _ := by ring

end OddZeta.Curve
end

/-! ## The two conventions for the irrationality exponent (§9)

The unrestricted expression agrees syntactically after unfolding with
the left side of OpenAI's irrationality_exponent. A separate supremum
uses distinct reduced rational numbers as in the article.
-/

noncomputable section
namespace OddZeta.Curve
open Filter Topology

/-- The set of reduced fractions represented canonically by rationals. -/
def approxSet (ξ w : ℝ) : Set ℚ :=
  {r | ξ ≠ r ∧ |ξ - r| < (r.den : ℝ) ^ (-w)}

/-- Infinite approximation by distinct reduced fractions. -/
def reducedExponent (ξ : ℝ) : EReal :=
  ⨆ w : ℝ, ⨆ (_ : (approxSet ξ w).Infinite), (w : EReal)

/-- The frequently-at-top convention of the cited field theorem. -/
def irrationalityExponent (ξ : ℝ) : EReal :=
  ⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
    ξ ≠ m / n ∧ |ξ - m / n| < (n : ℝ) ^ (-w)), (w : EReal)

/-- Distinct sufficiently good reduced approximations have unbounded denominators.
A bounded denominator also bounds the numerator in absolute value. -/
theorem reduced_frequent {ξ w : ℝ} (hw : 0 ≤ w) (hi : (approxSet ξ w).Infinite) :
    ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, ξ ≠ m / n ∧ |ξ - m / n| < (n : ℝ) ^ (-w) := by
  rw [frequently_atTop]
  intro N
  obtain ⟨K,hK⟩ := exists_int_gt ((|ξ|+1) * (N : ℝ))
  let S := Set.Icc (-K) K ×ˢ Set.Icc 0 N
  have hf : S.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  obtain ⟨r,hr,hnot⟩ := hi.exists_notMem_finite
    (hf.image (fun a : ℤ × ℕ => (a.1 : ℚ) / a.2))
  change ξ ≠ (r : ℝ) ∧ |ξ - r| < (r.den : ℝ) ^ (-w) at hr
  have hn : N ≤ r.den := by
    by_contra! hden
    have hd : 1 ≤ (r.den : ℝ) := Nat.one_le_cast.mpr r.den_pos
    have he := hr.2.trans_le (Real.rpow_le_one_of_one_le_of_nonpos hd (neg_nonpos.mpr hw))
    have hb : |(r : ℝ)| ≤ |ξ|+1 := by
      have h := abs_sub_le (r : ℝ) ξ 0
      rw [sub_zero, sub_zero, abs_sub_comm] at h
      linarith
    have hnum : |(r.num : ℝ)| ≤ (K : ℝ) := by
      rw [Rat.cast_def, abs_div, abs_of_pos (show (0 : ℝ) < r.den by linarith)] at hb
      exact le_trans ((div_le_iff₀ (by linarith : (0 : ℝ) < r.den)).mp hb)
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hden.le) (by positivity)).trans hK.le)
    have hk : |r.num| ≤ K := by exact_mod_cast hnum
    apply hnot
    exact ⟨(r.num,r.den),⟨abs_le.mp hk, Nat.zero_le _, hden.le⟩, Rat.num_div_den _⟩
  refine ⟨r.den,hn,r.num,?_⟩
  rw [← Rat.cast_def r]
  exact hr

/-- Dirichlet's lower bound with infinitely many distinct reduced rationals. -/
theorem lower_two {ξ : ℝ} (hi : Irrational ξ) : (approxSet ξ 2).Infinite := by
  apply (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hi).mono
  intro r hr
  refine ⟨hi.ne_rat _,?_⟩
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← one_div]
  exact hr

/-- Both suprema are at least two, with no external input. -/
theorem exponent_lower {ξ : ℝ} (hi : Irrational ξ) :
    2 ≤ reducedExponent ξ ∧ 2 ≤ irrationalityExponent ξ := by
  constructor
  · exact le_iSup₂_of_le (2 : ℝ) (lower_two hi) le_rfl
  · exact le_iSup₂_of_le (2 : ℝ) (reduced_frequent (by norm_num) (lower_two hi)) le_rfl

/-- A single upper exclusion on positive integer denominators suffices for
both definitions because positive exponents bound the approximation error. -/
theorem exponent_eq_of_upper {ξ : ℝ} (hi : Irrational ξ)
    (upper : ∀ w : ℝ, 2 < w → ∀ᶠ n : ℕ in atTop, ∀ m : ℤ,
      (n : ℝ) ^ (-w) ≤ |ξ - m / n|) :
    reducedExponent ξ = 2 ∧ irrationalityExponent ξ = 2 := by
  have h (w : ℝ) (he : 2 < w) (hf : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      ξ ≠ m / n ∧ |ξ - m / n| < (n : ℝ) ^ (-w)) : False := by
    obtain ⟨n,⟨m,_,hlt⟩,hu⟩ := (hf.and_eventually (upper w he)).exists
    exact hlt.not_ge (hu m)
  obtain ⟨h1,h2⟩ := exponent_lower hi
  refine ⟨le_antisymm (iSup₂_le ?_) h1, le_antisymm (iSup₂_le ?_) h2⟩
  · intro w hw
    have he : w ≤ 2 := le_of_not_gt (fun he => h w he (reduced_frequent (by linarith) hw))
    exact EReal.coe_le_coe he
  · intro w hw
    have he : w ≤ 2 := le_of_not_gt (fun he => h w he hw)
    exact EReal.coe_le_coe he

end OddZeta.Curve
end

/-! ## Irrationality exponent two from the precise coordinate subspace input (§9) -/

noncomputable section
namespace OddZeta.Curve

open Filter Topology

/-- An elementary identity comparing the unscaled rational error and the
product of the two archimedean linear forms. -/
theorem strip_rescale (ξ : ℝ) {n : ℕ} (hn : 0 < n) (m : ℤ) :
    |(n : ℝ)*ξ - m| = (n : ℝ) * |ξ - m/n| := by
  nth_rw 2 [← abs_of_pos (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)]
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- The archimedean strip rules out every exponent greater than two.
The denominator is arbitrary and need not be reduced. -/
theorem RidoutStrip.upper {ξ : ℝ} (h : RidoutStrip ∅ ξ) (hξ : ξ ≠ 0)
    (w : ℝ) (hw : 2 < w) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, (n : ℝ)^(-w) ≤ |ξ - m/n| := by
  let η := (w-2)/2
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨c,hc,hc'⟩ := h η hη
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^(-η)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (n : ℝ)^(-w)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < w by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds hc),
    hu.eventually (gt_mem_nhds (abs_pos.mpr hξ))] with n hn hsmall hx
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn0 : 0 < (n : ℝ) := by linarith
  intro m
  by_contra! hgood
  have hm : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_div, sub_zero] at hgood
    exact hgood.not_ge hx.le
  have h2 : (n : ℝ) * |(n : ℝ)*ξ - m| < (n : ℝ)^(-η) * (n : ℝ)^(-η) := by
    rw [strip_rescale ξ hn m, ← mul_assoc, ← sq, ← Real.rpow_add hn0,
      ← Real.rpow_two, show -η + -η = 2 + -w by unfold η; ring, Real.rpow_add hn0]
    exact mul_lt_mul_of_pos_left hgood (by positivity)
  have hstrip : |(n : ℝ)*ξ - m| ≤ 3 := by
    have hle := Real.rpow_le_one_of_one_le_of_nonpos hn' (neg_nonpos.mpr hη.le)
    calc
      _ ≤ (n : ℝ) * |(n : ℝ)*ξ - m| := le_mul_of_one_le_left (abs_nonneg _) hn'
      _ ≤ 1 * 1 := h2.le.trans (mul_le_mul hle hle (by positivity) zero_le_one)
      _ ≤ _ := by norm_num
  have hstrip' : |((n : ℤ) : ℝ)*ξ - m| ≤ 3 := by simpa using hstrip
  have hbound := hc' m n hm (Int.natCast_ne_zero.mpr (by omega)) hstrip'
  rw [sPart_empty, Nat.cast_one, mul_one, Int.cast_natCast, abs_of_pos hn0] at hbound
  exact (hbound.trans_lt h2).not_ge (mul_le_mul_of_nonneg_right hsmall.le (by positivity))

/-- Hypothesis (C) alone gives the upper bound when the slope is an
irrational real curve period. Dirichlet supplies the lower bound. -/
theorem CoordinateSubspace.exponent (hyp : CoordinateSubspace) {ξ : ℝ}
    (hx : (ξ : ℂ) ∈ curvePeriodField) (hi : Irrational ξ) :
    reducedExponent ξ = 2 ∧ irrationalityExponent ξ = 2 :=
  exponent_eq_of_upper hi ((hyp.ridout ∅ hx hi).upper hi.ne_zero)

/-- Formulation with exactly the real approximation and supremum from
the cited external release, deduced from its integer subspace assertion. -/
theorem IntegerSubspace.irrationality_exponent (hyp : IntegerSubspace) (ξ : ℝ)
    (hx : (ξ : ℂ) ∈ curvePeriodField) (hi : Irrational ξ) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      ξ ≠ m / n ∧ |ξ - m / n| < n ^ (-w)), (w : EReal)) = 2 :=
  (hyp.toCoordinate.exponent hx hi).2

end OddZeta.Curve
end

/-! ## Joint slopes for the final application (§9) -/

noncomputable section
namespace OddZeta.Curve

open PrimeLogs

/-- The two slopes in the concluding application. -/
def slopes : Fin 2 → ℝ := ![zetaReal 7, kappa7]

/-- Under the fixed-line input, both slopes are jointly algebraically independent. -/
theorem slopes_independent {R : RowTheory Gamma ℚ_[2]} (E : GeometricInput R)
    (test : R.FixedLine) : AlgebraicIndependent ℚ slopes := by
  let order7 : Order := ⟨7, by decide, ⟨3,rfl⟩⟩
  have h := E.change test (p := fun _ : Unit => two) (s := fun _ : Unit => order7)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => 1) (fun _ => 0) (fun _ => one_ne_zero) true
  let f : Fin 2 → Option (Unit ⊕ Unit) := ![some (.inr ()),some (.inl ())]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f]
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  apply AlgebraicIndependent.restrictScalars (algebraMap ℚ AlgNumbers).injective
  convert h.comp f hf using 1
  funext i
  fin_cases i <;> simp [slopes, f, order7, logValue]

open MvPolynomial in
/-- An algebraically independent family remains linearly independent
when the constant one is added. -/
theorem linear_with_one {ι : Type} [Fintype ι] {v : ι → ℝ}
    (h : AlgebraicIndependent ℚ v) : LinearIndependent ℚ (fun i : Option ι => i.elim 1 v) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let p : MvPolynomial ι ℚ := C (g none) + ∑ i, C (g (some i)) * X i
  have hp : p = 0 := by
    apply (algebraicIndependent_iff.mp h)
    simp only [p, map_add, map_sum, map_mul, aeval_C, aeval_X]
    simpa only [Fintype.sum_option, Option.elim_none, Option.elim_some, Algebra.smul_def, mul_one]
      using hg
  have he (x : ι → ℚ) : g none + ∑ i, g (some i) * x i = 0 := by
    have e := congrArg (eval x) hp
    simpa only [p, map_add, map_sum, map_mul, eval_C, eval_X, map_zero] using e
  have h0 : g none = 0 := by simpa using he 0
  rintro (_ | i)
  · exact h0
  · simpa [h0, Pi.single_apply] using he (Pi.single i 1)

/-- The three numbers in the simultaneous approximation hypothesis are
rationally linearly independent. -/
theorem slopes_linear {R : RowTheory Gamma ℚ_[2]} (E : GeometricInput R)
    (test : R.FixedLine) :
    LinearIndependent ℚ (fun i : Option (Fin 2) => i.elim 1 slopes) :=
  linear_with_one (slopes_independent E test)

end OddZeta.Curve
end

/-! ## The concrete zeta, slope and error applications (§9) -/

noncomputable section
namespace OddZeta.Curve

open PrimeLogs Kernel

/-- The real number π is obtained by dividing the Tate period by 2i. -/
theorem pi_mem : (Real.pi : ℂ) ∈ curvePeriodField := by
  have hi : Complex.I ∈ curvePeriodField := curvePeriodField.algebraMap_mem algI
  have ht : (2 : ℂ) ∈ curvePeriodField := by simp
  have he : (Real.pi : ℂ) = tau / (2 * Complex.I) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero), tau]
    ring
  rw [he]
  exact curvePeriodField.div_mem tau_mem (curvePeriodField.mul_mem ht hi)

/-- Membership of every member of the entire real family, unconditionally. -/
theorem joint_mem (i : Option (Nat.Primes ⊕ Order)) :
    (realValues i : ℂ) ∈ curvePeriodField := by
  rcases i with (_ | (p | s))
  · exact pi_mem
  · exact log_mem p.property.pos
  · exact zeta_mem s.property.1

/-- Rational approximant errors for all orders and every positive starting index. -/
theorem error_mem (k n : ℕ) {u : ℕ} (hu : 0 < u) : (J k u n : ℂ) ∈ curvePeriodField := by
  rw [rectangle k n hu]
  exact rational_error_mem (zeta_mem (by omega : 1 < k+3)) _ _

/-- The leading slope at order seven belongs to the field, without a fixed-line input. -/
theorem kappa7_mem : (kappa7 : ℂ) ∈ curvePeriodField := by
  have hz : (Real.log 2 : ℂ) ∈ curvePeriodField := by
    simpa using log_mem (by decide : 0 < 2)
  have he : (kappa7 : ℂ) = ((128/225 : ℚ) : ℂ) * (Real.log 2 : ℂ)^4 := by
    norm_num [kappa7]
  rw [he]
  exact curvePeriodField.mul_mem (SubfieldClass.ratCast_mem _ _) (pow_mem hz _)

/-- Both slopes of the final application belong to the field. -/
theorem slopes_mem (i : Fin 2) : (slopes i : ℂ) ∈ curvePeriodField := by
  fin_cases i
  · exact zeta_mem (by decide : 1 < 7)
  · exact kappa7_mem

/-- Under (C), irrationality of the single value suffices to determine both exponents. -/
theorem CoordinateSubspace.seven_of_irrational (hyp : CoordinateSubspace)
    (hi : Irrational (zetaReal 7)) :
    reducedExponent (zetaReal 7) = 2 ∧ irrationalityExponent (zetaReal 7) = 2 :=
  hyp.exponent (zeta_mem (by decide)) hi

variable {T : RowTheory Gamma ℚ_[2]}

/-- The two exponents of the seventh value under the stated geometric assumptions,
fixed-line criterion and (C). -/
theorem CoordinateSubspace.seven (hyp : CoordinateSubspace) (E : GeometricInput T)
    (test : T.FixedLine) :
    reducedExponent (zetaReal 7) = 2 ∧ irrationalityExponent (zetaReal 7) = 2 :=
  hyp.seven_of_irrational (E.seventh test).2.2

/-- The same conclusion simultaneously for the entire independent real family. -/
theorem CoordinateSubspace.joint_exponent (hyp : CoordinateSubspace) (E : GeometricInput T)
    (test : T.FixedLine) (i : Option (Nat.Primes ⊕ Order)) :
    reducedExponent (realValues i) = 2 ∧ irrationalityExponent (realValues i) = 2 :=
  hyp.exponent (joint_mem i) ((E.joint_real test).transcendental i).irrational

/-- The same conclusion for every fixed normalized error at order seven. -/
theorem CoordinateSubspace.seven_errors (hyp : CoordinateSubspace) (E : GeometricInput T)
    (test : T.FixedLine) (n : ℕ) {u : ℕ} (hu : 0 < u) :
    reducedExponent (J 4 u n) = 2 ∧ irrationalityExponent (J 4 u n) = 2 :=
  hyp.exponent (error_mem 4 n hu) (Kernel.seven_errors E test n hu).irrational

/-- The two slopes satisfy all the field, transcendence and independence inputs
of the simultaneous estimate. -/
theorem slope_inputs (E : GeometricInput T) (test : T.FixedLine) :
    LinearIndependent ℚ (fun i : Option (Fin 2) => i.elim 1 slopes) ∧
    ∀ i, (slopes i : ℂ) ∈ curvePeriodField ∧ Transcendental ℚ (slopes i) :=
  ⟨slopes_linear E test, fun i => ⟨slopes_mem i, (slopes_independent E test).transcendental i⟩⟩

end OddZeta.Curve
end

#lint+ docBlameThm
