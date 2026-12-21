module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchSmallEndpoints
public import OddZeta.V3.LerchTrilog
public import OddZeta.V3.CharacterJoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All ordinary exceptions inside the noncritical comparison algebra · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Character

/-- At conductor one the trivial character at order three is part of the benchmark. -/
def cubicIndex : Character.Index where
  j := 3
  f := 1
  χ := 1
  hj := by norm_num
  hf := by norm_num
  prim := DirichletCharacter.isPrimitive_one_level_one
  parity := by
    rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
    norm_num
  regular := .inr (by norm_num)

/-- The corresponding value is the actual complex Riemann zeta value. -/
theorem cubicIndex_value : cubicIndex.value = riemannZeta 3 := by
  have he := (cubicIndex.at_one rfl 0).2.2.2
  change cubicIndex.value = riemannZeta ((3 : ℕ) : ℂ) at he
  simpa only [Nat.cast_ofNat] using he

/-- The six cases of Complete Lerch (2), with the whole order-one case parameterized
by its damping denominator. -/
def OrdinaryException (p k : ℕ) (a : ℝ) : Prop :=
  (k = 1 ∧ a = 1) ∨
  (k = 1 ∧ a = 1 / 2 ∧ (p = 2 ∨ p = 3 ∨ p = 5)) ∨
  (p = 2 ∧ a = 1 ∧ (k = 2 ∨ k = 3))

/-- Rational division is available already in a rational algebra of complex numbers. -/
theorem div_nat_mem {U : Subalgebra ℚ ℂ} {x : ℂ} (hx : x ∈ U) (n : ℕ) :
    x / (n : ℂ) ∈ U := by
  rw [div_eq_mul_inv]
  exact mul_mem hx (by simpa using U.algebraMap_mem ((n : ℚ)⁻¹))

/-- Every ordinary exception lies in the rational algebra of the whole indexed benchmark.
This uses the proven analytic identities and is independent of any fixed-line assertion. -/
theorem exception_mem {U : Subalgebra ℚ ℂ} (hU : ∀ i, Character.values i ∈ U)
    {p k : ℕ} {a : ℝ} (hp : 1 < p) (he : OrdinaryException p k a) :
    dirichlet (1 : DirichletCharacter ℂ 1) p k a ∈ U := by
  have hpi : (Real.pi : ℂ) ∈ U := hU none
  have hlog (q : ℕ) (hq : q.Prime) : (Real.log q : ℂ) ∈ U := hU (some (.inl ⟨q, hq⟩))
  have h2 : (Real.log 2 : ℂ) ∈ U := by
    simpa only [Nat.cast_ofNat] using hlog 2 Nat.prime_two
  have hz : riemannZeta 3 ∈ U := by
    rw [← cubicIndex_value]
    exact hU (some (.inr cubicIndex))
  have hc : (Real.pi : ℂ) ^ 2 / 6 ∈ U := by
    simpa only [Nat.cast_ofNat] using div_nat_mem (pow_mem hpi 2) 6
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hs⟩ | ⟨rfl, rfl, rfl | rfl⟩
  · exact whole_mem hlog hp
  · exact small_half_mem (fun i => hU (some (.inr i))) hs
  · rw [dirichlet_two_two]
    push_cast
    exact sub_mem hc (pow_mem h2 2)
  · rw [dirichlet_two_three]
    have h7 : (7 / 4 : ℂ) ∈ U := by
      simpa using U.algebraMap_mem (7 / 4 : ℚ)
    have hl : (Real.log 2 : ℂ) ^ 3 / 3 ∈ U := by
      simpa only [Nat.cast_ofNat] using div_nat_mem (pow_mem h2 3) 3
    exact add_mem (sub_mem (mul_mem h7 hz) (mul_mem hc h2)) hl


/-- Adjoining even one exceptional value to the original list creates a polynomial relation
over the rationals, with no assumptions on the original list. -/
theorem not_independent_exception {p k : ℕ} {a : ℝ} (hp : 1 < p) (he : OrdinaryException p k a) :
    ¬ AlgebraicIndependent ℚ (fun j : Option (Option (Nat.Primes ⊕ Character.Index)) =>
      j.elim (dirichlet (1 : DirichletCharacter ℂ 1) p k a) Character.values) := by
  intro hi
  have hu (i) : Character.values i ∈ Algebra.adjoin ℚ (Set.range Character.values) :=
    Algebra.subset_adjoin ⟨i, rfl⟩
  have hm := exception_mem hu hp he
  exact (AlgebraicIndependent.option_iff.mp hi).2
    (isAlgebraic_algebraMap (⟨_, hm⟩ : Algebra.adjoin ℚ (Set.range Character.values)))

/-- Benchmark field containing the algebraic numbers, π, the prime logarithms, and all
noncritical primitive Dirichlet values in the indicated parity. -/
def comparisonField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ((algebraicClosure ℚ ℂ : Set ℂ) ∪ Set.range Character.values)

/-- The coefficient field includes the algebraic closure of the rationals inside ℂ. -/
theorem algebraics_le_comparison : algebraicClosure ℚ ℂ ≤ comparisonField :=
  fun _ hx => IntermediateField.subset_adjoin ℚ _ (.inl hx)

/-- Every element of the benchmark occurs in the defining set. -/
theorem values_mem_comparison (i) : Character.values i ∈ comparisonField :=
  IntermediateField.subset_adjoin ℚ _ (.inr ⟨i, rfl⟩)

/-- All ordinary exceptions are constants over the benchmark field. -/
theorem exception_mem_comparison {p k : ℕ} {a : ℝ} (hp : 1 < p) (he : OrdinaryException p k a) :
    dirichlet (1 : DirichletCharacter ℂ 1) p k a ∈ comparisonField :=
  exception_mem (U := comparisonField.toSubalgebra) values_mem_comparison hp he

/-- Any proposed independent family over the benchmark must omit these entries. -/
theorem not_independent_exception_over_comparison {ι : Type*} (x : ι → ℂ)
    (i : ι) {p k : ℕ} {a : ℝ} (hp : 1 < p) (he : OrdinaryException p k a)
    (hi : x i = dirichlet (1 : DirichletCharacter ℂ 1) p k a) :
    ¬ AlgebraicIndependent comparisonField x := by
  intro hx
  have hm : x i ∈ comparisonField := hi.symm ▸ exception_mem_comparison hp he
  exact hx.transcendental i (isAlgebraic_algebraMap (⟨_, hm⟩ : comparisonField))

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
