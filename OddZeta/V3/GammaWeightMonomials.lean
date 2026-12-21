module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arbitrary signed Gamma monomials over a field containing pi · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


open OddZeta.V3.GammaWeight.Dist

variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Numerical Laurent monomial in Gamma arguments on a common level. -/
def monomial (a : κ → Num N) (e : κ → ℤ) : ℂ := ∏ i, gamma (a i) ^ e i

/-- Its rational weight keeps all signs, repetitions and zero exponents. -/
def monomialWeight (a : κ → Num N) (e : κ → ℤ) : (ZMod N)ˣ → ℚ :=
  ∑ i, (e i : ℚ) • weight (a i)

/-- A signed sum of real logarithmic readings. -/
def monomialLog (a : κ → Num N) (e : κ → ℤ) : ℝ :=
  ∑ i, (e i : ℚ) • reading (a i)

omit [Fintype κ] in
/-- Additive exponents give a finite product of powers at a nonzero point. -/
theorem pow_sum {z : ℂ} (hz : z ≠ 0) (e : κ → ℤ) (s : Finset κ) :
    z ^ (∑ i ∈ s, e i) = ∏ i ∈ s, z ^ e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,zpow_add₀ hz,ih]

/-- The exact normalization for a Laurent monomial, including negative powers. -/
theorem monomial_exp (a : κ → Num N) (e : κ → ℤ) :
    Complex.exp (monomialLog a e : ℂ) =
      monomial a e ^ 2 / ((2*(Real.pi : ℂ)) ^ ∑ i, e i) := by
  rw [monomialLog,Complex.ofReal_sum,Complex.exp_sum,monomial]
  simp only [Rat.smul_def,Rat.cast_intCast,Complex.ofReal_mul,
    Complex.ofReal_intCast,Complex.exp_int_mul,reading_exp,div_zpow,prod_div_distrib]
  have hn : (2*(Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [pow_sum hn,← prod_pow]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm]

/-- A relation among signed weights can be expanded before applying
the scalar Koblitz–Ogus implication. -/
theorem monomial_relation [NeZero N] (a : κ → Num N) (e : ι → κ → ℤ)
    (q : ι → ℚ) (hq : ∑ i, q i • monomialWeight a (e i) = 0) :
    (∑ i, q i • monomialLog a (e i)) ∈ logs := by
  simp only [monomialWeight,monomialLog,smul_sum,smul_smul] at hq ⊢
  rw [sum_comm] at hq ⊢
  simp only [← sum_smul] at hq ⊢
  exact log_relation a (fun j ↦ ∑ i, q i * e i j) hq

/-- The same upper bound for any finite family of signed Laurent
monomials, with the full weight matrix on that family. -/
theorem monomial_trdeg_le [NeZero N] (K : IntermediateField ℚ ℂ)
    (hπ : (Real.pi : ℂ) ∈ K) (a : κ → Num N) (e : ι → κ → ℤ) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (monomial a ∘ e))) ≤
      (Module.finrank ℚ (Submodule.span ℚ (Set.range (monomialWeight a ∘ e))) : Cardinal) := by
  refine rank_bound K (monomialWeight a ∘ e) (monomial a ∘ e) (monomialLog a ∘ e)
    (monomial_relation a e) ?_
  intro F i
  have hp : IsAlgebraic F ((2*(Real.pi : ℂ)) ^ ∑ j, e i j) :=
    isAlgebraic_algebraMap (A := ℂ) (⟨_,F.pow_mem (two_pi_mem hπ F) _⟩ : F)
  have hn : (2*(Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact reading_iff hp (zpow_ne_zero _ hn) (monomial_exp a (e i))


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
