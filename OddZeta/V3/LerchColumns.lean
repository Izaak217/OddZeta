module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRank

/-! # Actual endpoint matrices and the two residual symbol comparisons · v3.0.0

Each comparison concerns individual logarithms or dilogarithms at algebraic arguments.
The finite sum over phases and signs is performed here, with all coefficients lifted to
the algebraic numbers before applying a kernel comparison.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped Classical

/-- Arguments permitted in the two low-order comparisons. They have positive prime
damping denominator and both square-root signs occur. -/
def EndpointArgument (x : ℂ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ η : ℂ, (∃ n : ℕ, 0 < n ∧ η ^ n = 1) ∧ x = radial p 2 * η

/-- The single-argument arithmetic input for one order. Coefficients range over the
algebraic numbers. The arguments need not be distinct. -/
def SymbolComparison {V : Type} [AddCommGroup V] [Module AlgNumbers V]
    (n : ℕ) (s : ℂ → V) : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → ℂ) (_ : ∀ i, EndpointArgument (x i))
    (a : I → AlgNumbers), (∑ i, a i • s (x i)) = 0 →
      (∑ i, a i • li (x i) n) ∈ comparisonField

namespace Index

variable (i : Index)

/-- Every phase has exactly two square roots at the endpoints. -/
abbrev Signs := ZMod i.f × ZMod 2

/-- The actual argument at the chosen phase and sign. -/
def argument (b : i.Signs) : ℂ := radial i.p 2 * phaseRoot b.1 b.2

/-- The comparison applies to each argument in an endpoint row. -/
theorem argument_mem (b : i.Signs) : EndpointArgument (i.argument b) := by
  refine ⟨i.p, i.hp, phaseRoot b.1 b.2, ⟨2 * i.f, Nat.mul_pos (by decide) i.hf, ?_⟩, rfl⟩
  rw [pow_mul, phaseRoot_pow, phase_pow_period]

/-- Algebraic numerical coefficient at one sign of one phase. -/
def weight (n : ℕ) (b : i.Signs) : AlgNumbers :=
  ⟨((2 : ℂ) ^ (n - 1) * (Real.sqrt i.p : ℂ) ^ i.h) *
    (coefficients i.f i.χ b.1 * (phaseRoot b.1 b.2 ^ i.h)⁻¹), by
    have hs := inv_mem (radial_mem i.p 2)
    rw [radial_two, inv_inv] at hs
    exact mul_mem (mul_mem (pow_mem (by norm_num) _) (pow_mem hs _))
      (mul_mem (coefficients_mem le_rfl (character_mem i.χ) b.1)
        (inv_mem (pow_mem (phaseRoot_mem b.1 b.2) _)))⟩

/-- Evaluate the same row on an arbitrary symbol over the algebraic numbers. -/
def evaluate {V : Type} [AddCommGroup V] [Module AlgNumbers V] (n : ℕ) (s : ℂ → V) : V :=
  ∑ b : i.Signs, i.weight n b • s (i.argument b)

/-- Agreement with the complex normalization used by the exterior calculation. -/
theorem evaluate_eq {V : Type} [AddCommGroup V] [Module ℂ V]
    (n : ℕ) (s : ℂ → V) :
    i.evaluate n s = endpointSymbol s i.p n i.h i.χ := by
  rw [evaluate, Fintype.sum_prod_type, endpointSymbol, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_smul]
  rfl

/-- Evaluation on the actual polylogarithm recovers the indexed entry at this order. -/
theorem evaluate_li {n : ℕ} (hi : i.Low n) :
    i.evaluate n (fun x => li x n) = i.value := by
  rw [i.evaluate_eq, i.endpoint_eq hi.1, hi.2]

end Index

section General

variable {V W : Type} [AddCommGroup V] [Module AlgNumbers V]
  [AddCommGroup W] [Module AlgNumbers W] {J : Finset Index}

/-- The actual endpoint column obtained by applying a single-argument symbol. -/
def symbolColumn (J : Finset Index) (n : ℕ) (s : ℂ → V) (i : lowPart J n) : V :=
  i.val.evaluate n s

/-- Flattening the phases of all entries simultaneously, including different conductors. -/
theorem sum_evaluate {n : ℕ} (a : lowPart J n → AlgNumbers) (s : ℂ → V) :
    (∑ t : Σ i : lowPart J n, i.val.Signs,
      (a t.1 * t.1.val.weight n t.2) • s (t.1.val.argument t.2)) =
    Fintype.linearCombination AlgNumbers (symbolColumn J n s) a := by
  simp only [Fintype.sum_sigma, mul_smul, Fintype.linearCombination_apply, symbolColumn,
    Index.evaluate, Finset.smul_sum]

/-- A comparison on single-argument symbols implies the kernel input to formula (3).
It is applied across the whole set at once, without separating the primes. -/
theorem kernel_of_comparison {n : ℕ} {s : ℂ → V} (hs : SymbolComparison n s)
    (J : Finset Index) : KernelLands (symbolColumn J n s) (entries (lowPart J n)) := by
  intro a ha
  have ht : symbolColumn J n (fun x => li x n) = entries (lowPart J n) := by
    funext i
    exact i.val.evaluate_li (Finset.mem_filter.mp i.property).2
  rw [← ht, ← sum_evaluate a]
  refine hs (I := Σ i : lowPart J n, i.val.Signs) (fun t => t.1.val.argument t.2) (fun t => t.1.val.argument_mem t.2)
    (fun t => a t.1 * t.1.val.weight n t.2) ?_
  rw [sum_evaluate a, ha]

end General

section Normalization

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]

/-- Normalized logarithmic column. In applications each component of v is a
difference of two valuations above the same rational prime. -/
def matrixOne (J : Finset Index) (v : ℂ → V) (i : lowPart J 1) : V :=
  -((Real.sqrt i.val.p : ℂ) ^ i.val.h •
    endpointClass v i.val.p i.val.h i.val.χ)

/-- Normalized exterior column, for any alternating test on the bracket space. -/
def matrixTwo (J : Finset Index) (v : ℂ → V) (B : V →ₗ[ℂ] V →ₗ[ℂ] W)
    (i : lowPart J 2) : W :=
  -((Real.sqrt i.val.p : ℂ) ^ i.val.h •
    B (v (i.val.p : ℂ)) (endpointClass v i.val.p i.val.h i.val.χ))

/-- The first kernel comparison for the actual normalized matrix. -/
theorem kernel_matrixOne {v : ℂ → V} (hv : IsBracket v)
    (hp : ∀ p : ℕ, p.Prime → v (p : ℂ) = 0)
    (hs : SymbolComparison 1 (fun x => -v (1 - x))) (J : Finset Index) :
    KernelLands (matrixOne J v) (entries (lowPart J 1)) := by
  have he : symbolColumn J 1 (fun x => -v (1 - x)) = matrixOne J v := by
    funext i
    rw [symbolColumn, i.val.evaluate_eq]
    exact endpointSymbol_one hv i.val.hp.one_lt (hp _ i.val.hp) i.val.h i.val.χ
  rw [← he]
  exact kernel_of_comparison hs J

/-- The second kernel comparison for the actual normalized matrix. -/
theorem kernel_matrixTwo {v : ℂ → V} (hv : IsBracket v)
    (B : V →ₗ[ℂ] V →ₗ[ℂ] W) (hB : ∀ x, B x x = 0)
    (hs : SymbolComparison 2 (fun x => -B (v (1 - x)) (v x))) (J : Finset Index) :
    KernelLands (matrixTwo J v B) (entries (lowPart J 2)) := by
  have he : symbolColumn J 2 (fun x => -B (v (1 - x)) (v x)) = matrixTwo J v B := by
    funext i
    rw [symbolColumn, i.val.evaluate_eq]
    exact endpointSymbol_two hv B hB i.val.hp.one_lt i.val.h i.val.χ
  rw [← he]
  exact kernel_of_comparison hs J

end Normalization

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
