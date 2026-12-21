module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDilog
public import OddZeta.V3.LerchObstructions
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An unconditional relation between two damping factors · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset DirichletCharacter

/-- The standard quadratic character of negative discriminant four. -/
def chiFour : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Even natural indices vanish, starting with the actual index zero. -/
theorem chiFour_even (m : ℕ) : chiFour ((m * 2 : ℕ) : ZMod 4) = 0 := by
  change ((ZMod.χ₄ ((m * 2 : ℕ) : ZMod 4) : ℤ) : ℂ) = 0
  rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega), Int.cast_zero]

/-- Alternation starts with the positive term at index one. -/
theorem chiFour_odd (m : ℕ) : chiFour ((m * 2 + 1 : ℕ) : ZMod 4) = (-1 : ℂ) ^ m := by
  change ((ZMod.χ₄ ((m * 2 + 1 : ℕ) : ZMod 4) : ℤ) : ℂ) = _
  rw [ZMod.χ₄_eq_neg_one_pow (by omega), show (m * 2 + 1) / 2 = m by omega,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- The negative sign at three excludes every proper divisor of the modulus. -/
theorem chiFour_primitive : chiFour.IsPrimitive := by
  rw [isPrimitive_def]
  by_contra hne
  have hd : chiFour.conductor ∣ 2 := by
    have hle := Nat.le_of_dvd (by norm_num : 0 < 4) chiFour.conductor_dvd_level
    have hn := chiFour.conductor_ne_zero
    have hn3 : chiFour.conductor ≠ 3 := by
      intro he
      have h := chiFour.conductor_dvd_level
      rw [he] at h
      norm_num at h
    rcases (show chiFour.conductor = 1 ∨ chiFour.conductor = 2 by omega) with he | he <;>
      simp [he]
  have hcast : ((3 : ℕ) : ZMod chiFour.conductor) = 1 := by
    obtain ⟨t, ht⟩ := hd
    rw [show 3 = chiFour.conductor * t + 1 by omega, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, Nat.cast_one, zero_add]
  obtain ⟨hdf, χ, he⟩ := chiFour.factorsThrough_conductor
  have hh := changeLevel_eq_cast_of_dvd χ hdf (ZMod.unitOfCoprime 3 (by decide))
  rw [← he, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hdf, hcast, map_one] at hh
  have hn := chiFour_odd 1
  norm_num at hn hh
  exact (by norm_num : (-1 : ℂ) ≠ 1) (hn.symm.trans hh)

/-- Sort by parity before applying the two-term dilogarithm transformation. -/
theorem chiFour_twist {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (k : ℕ) :
    twist chiFour z k 1 = -(z⁻¹ * (2 : ℂ)⁻¹ ^ k) * li (-(z ^ 2)) k := by
  rw [twist, tsum_residues 2 (summable_twist chiFour hz k (by norm_num : (0 : ℝ) < 1)),
    sum_signs]
  simp only [ZMod.val_zero, ZMod.val_one, Nat.add_zero, chiFour_even, zero_mul, tsum_zero,
    zero_add, chiFour_odd, Complex.ofReal_one]
  rw [li, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have he : (m : ℂ) * 2 + 1 + 1 = 2 * (m + 1) := by ring
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, he, mul_pow, pow_succ,
    Nat.mul_comm m 2, pow_mul, pow_succ (-(z ^ 2)), neg_pow, inv_pow]
  field_simp
  ring

/-- A whole-shift quadratic twist and a different damping denominator. At any integral
p above one the two rational arguments are related by Landen's substitution. -/
theorem chiFour_damping_relation {p : ℕ} (hp : 1 < p) :
    dirichlet chiFour p 2 1 =
      (p : ℂ) / (4 * ((p : ℂ) ^ 2 + 1)) *
        dirichlet (1 : DirichletCharacter ℂ 1) (p ^ 2 + 1) 2 1 +
      (p : ℂ) / 8 * (Real.log ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 1)) : ℂ) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hq : 1 < p ^ 2 + 1 := by
    have : 0 < p ^ 2 := by positivity
    omega
  have ht : ((p : ℝ) ^ 2 + 1)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hf : fraction (((p : ℝ) ^ 2 + 1)⁻¹) = -((p : ℝ)⁻¹ ^ 2) := by
    rw [fraction]
    have hpos : 0 < 1 - ((p : ℝ) ^ 2 + 1)⁻¹ := by linarith
    field_simp
    ring
  have he := realLi_two_fraction (by positivity) ht
  rw [hf, show 1 - ((p : ℝ) ^ 2 + 1)⁻¹ = (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 1) by
    field_simp; ring] at he
  have hre : realLi 2 (-((p : ℝ)⁻¹ ^ 2)) =
      -realLi 2 (((p : ℝ) ^ 2 + 1)⁻¹) -
        Real.log ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 1)) ^ 2 / 2 := by linarith
  have he' := congrArg Complex.ofReal hre
  simp only [realLi_coe, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_ofNat] at he'
  have hc : (p : ℂ) ^ 2 + 1 ≠ 0 := by
    exact_mod_cast (show p ^ 2 + 1 ≠ 0 by omega)
  rw [dirichlet, chiFour_twist (norm_reciprocal_lt_one hp) (inv_ne_zero hn) 2,
    dirichlet_eq_realLi hq, inv_inv, he', realLi_coe]
  push_cast
  field_simp
  ring

/-- The explicit cross-prime correction from §8.422, as an equality of actual values. -/
theorem cross_prime_two_five :
    dirichlet chiFour 2 2 1 = dirichlet (1 : DirichletCharacter ℂ 1) 5 2 1 / 10 +
      (Real.log (4 / 5) : ℂ) ^ 2 / 4 := by
  have he := chiFour_damping_relation (p := 2) (by norm_num)
  norm_num at he
  rw [he]
  ring

/-- The elementary correction at 2 and 5 already belongs to any comparison field
containing their two prime logarithms. -/
theorem correction_mem {K : IntermediateField ℚ ℂ}
    (h2 : (Real.log 2 : ℂ) ∈ K) (h5 : (Real.log 5 : ℂ) ∈ K) :
    (Real.log (4 / 5) : ℂ) ^ 2 / 4 ∈ K := by
  rw [Real.log_div (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_ofNat]
  exact div_mem (pow_mem (sub_mem (mul_mem (by norm_num) h2) h5) 2) (by norm_num)

/-- The two actual entries, one at each prime, cannot be simultaneously independent
relative to the common comparison field. -/
theorem not_independent_cross_prime {K : IntermediateField ℚ ℂ}
    (h2 : (Real.log 2 : ℂ) ∈ K) (h5 : (Real.log 5 : ℂ) ∈ K) :
    ¬ AlgebraicIndependent K (fun i : Option Unit => i.elim (dirichlet chiFour 2 2 1)
      (fun _ => dirichlet (1 : DirichletCharacter ℂ 1) 5 2 1)) := by
  intro hi
  let v := fun _ : Unit => dirichlet (1 : DirichletCharacter ℂ 1) 5 2 1
  let U := Algebra.adjoin K (Set.range v)
  have hmem : dirichlet chiFour 2 2 1 ∈ U := by
    have hb : v () ∈ U := Algebra.subset_adjoin ⟨(), rfl⟩
    have h10 : (10 : ℂ)⁻¹ ∈ U := by
      have hh := U.algebraMap_mem ((10 : K)⁻¹)
      rw [map_inv₀, map_ofNat] at hh
      exact hh
    rw [cross_prime_two_five, div_eq_mul_inv]
    exact add_mem (mul_mem hb h10) (U.algebraMap_mem (⟨_, correction_mem h2 h5⟩ : K))
  exact (AlgebraicIndependent.option_iff.mp hi).2
    (isAlgebraic_algebraMap (⟨_, hmem⟩ : U))

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
