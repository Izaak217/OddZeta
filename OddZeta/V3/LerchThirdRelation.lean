module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchThree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The simultaneous order-one relation at 2, 7 and 11 · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped ComplexConjugate

/-- Complement of the positive imaginary phase in the logarithm. -/
def thirdFactor (p : ℕ) : ℂ := 1 - (p : ℂ)⁻¹ * omegaThree

/-- The principal logarithms of the two phases are conjugates, since every complement
lies in the right half-plane. -/
theorem thirdFactor_pos (p : ℕ) : 0 < (thirdFactor p).re := by
  have he : omegaThree.re = -(1 / 2) := by norm_num [omegaThree, Complex.div_re]
  rw [thirdFactor, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.sub_re,
    Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, he, mul_neg, sub_neg_eq_add]
  positivity

/-- The signed logarithm combination for the whole shift, with the index-zero convention
fixed by the character expansion. -/
theorem chiThree_at_one {p : ℕ} (hp : 1 < p) :
    (omegaThree - conj omegaThree) * (dirichlet chiThree p 1 1 / (p : ℂ)) =
      omegaThree * conj (Complex.log (thirdFactor p)) -
        conj omegaThree * Complex.log (thirdFactor p) := by
  have he := chiThree_li (norm_reciprocal_lt_one hp) 1
  have h₁ : ‖(p : ℂ)⁻¹ * omegaThree‖ < 1 := by
    rw [norm_mul, omegaThree_norm, mul_one]
    exact norm_reciprocal_lt_one hp
  have h₂ : ‖(p : ℂ)⁻¹ * conj omegaThree‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj, omegaThree_norm, mul_one]
    exact norm_reciprocal_lt_one hp
  have harg : (thirdFactor p).arg ≠ Real.pi := by
    have h := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (thirdFactor_pos p))
    linarith [Real.pi_pos]
  rw [dirichlet, div_eq_inv_mul, he, li_one h₁, li_one h₂, ← Complex.log_conj _ harg]
  simp only [thirdFactor, map_sub, map_one, map_mul, map_inv₀, map_natCast]
  ring

/-- Right-half-plane factors have additive principal logarithms, without a branch shift. -/
theorem log_mul_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.log (x * y) = Complex.log x + Complex.log y := by
  have hx0 : x ≠ 0 := fun h => hx.ne' (by rw [h, Complex.zero_re])
  have hy0 : y ≠ 0 := fun h => hy.ne' (by rw [h, Complex.zero_re])
  apply (Complex.log_mul_eq_add_log_iff hx0 hy0).mpr
  have h₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hx))
  have h₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hy))
  exact ⟨by linarith, by linarith⟩

/-- The special factorization responsible for the cross-prime relation. -/
theorem thirdFactor_product :
    thirdFactor 2 * thirdFactor 7 * thirdFactor 11 =
      (19 / 22 : ℂ) * (1 - omegaThree) := by
  have he : omegaThree ^ 2 + omegaThree + 1 = 0 := by
    rw [omegaThree_sq, add_comm (conj omegaThree), omegaThree_sum, neg_add_cancel]
  norm_num only [thirdFactor, Nat.cast_ofNat]
  linear_combination ((21 - omegaThree) / 154) * he

/-- The angle of the final complement is exactly minus π/6. -/
theorem thirdFactor_polar :
    1 - omegaThree = (Real.sqrt 3 : ℂ) *
      Complex.exp (((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I) := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six, omegaThree]
  push_cast
  linear_combination -(1 / 2 : ℂ) * hs

/-- Evaluation of the three principal logarithms, with the intermediate angle checked
separately before using the product identity. -/
theorem third_log_sum :
    Complex.log (thirdFactor 2) + Complex.log (thirdFactor 7) + Complex.log (thirdFactor 11) =
      (Real.log (19 / 22) : ℂ) + Real.log 3 / 2 - (Real.pi : ℂ) / 6 * Complex.I := by
  have hp : 0 < (thirdFactor 2 * thirdFactor 7).re := by
    have he : thirdFactor 2 * thirdFactor 7 = (13 - 10 * omegaThree) / 14 := by
      have h : omegaThree ^ 2 + omegaThree + 1 = 0 := by
        rw [omegaThree_sq, add_comm (conj omegaThree), omegaThree_sum, neg_add_cancel]
      norm_num only [thirdFactor, Nat.cast_ofNat]
      linear_combination (1 / 14 : ℂ) * h
    rw [he]
    norm_num [omegaThree, Complex.div_re]
  have him : (((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I).im = -(Real.pi / 6) := by simp
  have hs : 0 < Real.sqrt 3 := by positivity
  have hx : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [← log_mul_of_re_pos (thirdFactor_pos 2) (thirdFactor_pos 7),
    ← log_mul_of_re_pos hp (thirdFactor_pos 11), thirdFactor_product, thirdFactor_polar,
    ← Complex.ofReal_ofNat 19, ← Complex.ofReal_ofNat 22, ← Complex.ofReal_div,
    Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 19 / 22)
      (mul_ne_zero hx (Complex.exp_ne_zero _)),
    Complex.log_ofReal_mul hs (Complex.exp_ne_zero _),
    Complex.log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos]),
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  push_cast
  ring

/-- The third unconditional obstruction in the synthesis, as an equality of the
three original damped Dirichlet series. -/
theorem cross_prime_two_seven_eleven :
    dirichlet chiThree 2 1 1 / 2 + dirichlet chiThree 7 1 1 / 7 +
      dirichlet chiThree 11 1 1 / 11 =
    (Real.log (19 / 22) : ℂ) + Real.log 3 / 2 -
      (Real.pi : ℂ) / (6 * (Real.sqrt 3 : ℂ)) := by
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hd : omegaThree - conj omegaThree ≠ 0 := by
    rw [show omegaThree - conj omegaThree = (Real.sqrt 3 : ℂ) * Complex.I by
      simp only [omegaThree, map_div₀, map_add, map_neg, map_one, map_mul, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I]
      ring]
    exact mul_ne_zero hs Complex.I_ne_zero
  have h (p : ℕ) (hp : 1 < p) := chiThree_at_one hp
  have h₂ := h 2 (by decide)
  have h₇ := h 7 (by decide)
  have h₁₁ := h 11 (by decide)
  norm_num only [Nat.cast_ofNat] at h₂ h₇ h₁₁
  apply mul_left_cancel₀ hd
  rw [mul_add, mul_add, h₂, h₇, h₁₁, ← add_sub_add_comm, ← add_sub_add_comm,
    ← mul_add, ← mul_add, ← mul_add, ← mul_add, ← map_add, ← map_add, third_log_sum]
  simp only [omegaThree, map_div₀, map_add, map_sub, map_neg, map_one, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  field_simp
  ring

/-- The right side is a benchmark constant. The factor 22 uses both of its prime
logarithms, so the coefficient field is taken before the three-prime test. -/
theorem third_constant_mem :
    (Real.log (19 / 22) : ℂ) + Real.log 3 / 2 -
      (Real.pi : ℂ) / (6 * (Real.sqrt 3 : ℂ)) ∈ comparisonField := by
  have hl (n : ℕ) : (Real.log n : ℂ) ∈ comparisonField :=
    log_nat_mem (U := comparisonField.toSubalgebra)
      (fun p hp => values_mem_comparison (some (.inl ⟨p, hp⟩))) n
  have hs := inv_mem (radial_mem 3 2)
  rw [radial_two, inv_inv, Nat.cast_ofNat] at hs
  rw [Real.log_div (by norm_num) (by norm_num), Complex.ofReal_sub]
  refine sub_mem (add_mem (sub_mem ?_ ?_) (div_mem ?_ (by norm_num)))
    (div_mem (values_mem_comparison none) (mul_mem (by norm_num) (algebraics_le_comparison hs)))
  · exact_mod_cast hl 19
  · exact_mod_cast hl 22
  · exact_mod_cast hl 3

/-- Treating the primes as independent blocks would miss this dependence of the
three actual values over the comparison field. -/
theorem not_independent_three_primes :
    ¬ AlgebraicIndependent comparisonField
      (fun t : Option Bool => t.elim (dirichlet chiThree 2 1 1)
        (fun b => if b then dirichlet chiThree 7 1 1 else dirichlet chiThree 11 1 1)) := by
  intro hi
  let z := fun b : Bool => if b then dirichlet chiThree 7 1 1 else dirichlet chiThree 11 1 1
  let U := Algebra.adjoin comparisonField (Set.range z)
  have hv (n : ℕ) : (n : ℂ)⁻¹ ∈ U := by
    have ht := U.algebraMap_mem ((n : comparisonField)⁻¹)
    rw [map_inv₀, map_natCast] at ht
    exact ht
  have h7 : dirichlet chiThree 7 1 1 / 7 ∈ U := by
    rw [div_eq_mul_inv]
    exact mul_mem (Algebra.subset_adjoin ⟨true, rfl⟩) (by simpa only [Nat.cast_ofNat] using hv 7)
  have h11 : dirichlet chiThree 11 1 1 / 11 ∈ U := by
    rw [div_eq_mul_inv]
    exact mul_mem (Algebra.subset_adjoin ⟨false, rfl⟩) (by simpa only [Nat.cast_ofNat] using hv 11)
  have hm : dirichlet chiThree 2 1 1 ∈ U := by
    have hx := U.algebraMap_mem (⟨_, third_constant_mem⟩ : comparisonField)
    have hc := mul_mem (by norm_num : (2 : ℂ) ∈ U) (sub_mem (sub_mem hx h11) h7)
    convert hc using 1
    change _ = 2 * (((Real.log (19 / 22) : ℂ) + Real.log 3 / 2 -
      (Real.pi : ℂ) / (6 * (Real.sqrt 3 : ℂ)) - _) - _)
    rw [← cross_prime_two_seven_eleven]
    ring
  exact (AlgebraicIndependent.option_iff.mp hi).2
    (isAlgebraic_algebraMap (⟨_, hm⟩ : U))

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
