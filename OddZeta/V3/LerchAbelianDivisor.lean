module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianIntegrality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full normalized divisor on the universal bracket space · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


variable {V : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}

/-- The additive rational order extends to the complex bracket space. -/
theorem valuation_exists (U : Universal v) (r : Place) :
    ∃ L : V →ₗ[ℂ] ℂ, ∀ x : AlgNumbers, x ≠ 0 → L (v x) = (r.ord x : ℂ) :=
  U (fun x ↦ (r.ord x : ℂ)) (fun _ _ hx hy ↦ by rw [r.ord_mul hx hy,Rat.cast_add])

/-- The complex-linear divisor coordinate at a finite place. -/
def valuation (U : Universal v) (r : Place) : V →ₗ[ℂ] ℂ :=
  (valuation_exists U r).choose

/-- Its value on an algebraic argument is the rational normalized order. -/
theorem valuation_apply (U : Universal v) (r : Place) {x : AlgNumbers} (hx : x ≠ 0) :
    valuation U r (v x) = (r.ord x : ℂ) :=
  (valuation_exists U r).choose_spec x hx

/-- The residue characteristic contributes one at all prolongations. -/
theorem normalized (U : Universal v) (r : Place) (q : Nat.Primes) :
    valuation U r (v (q.val : ℂ)) = if r.p = q then 1 else 0 := by
  have ht : ((q.val : AlgNumbers) : ℂ) = (q.val : ℂ) := by simp
  rw [← ht,valuation_apply U r (Nat.cast_ne_zero.mpr q.property.ne_zero),r.normalized]
  split <;> simp

/-- The algebraic bracket span is sufficient for finite supports and rational
descent, without choosing an abelian subextension. -/
def supported (v : ℂ → V) : Submodule AlgNumbers V :=
  Submodule.span AlgNumbers {y | ∃ x : AlgNumbers, x ≠ 0 ∧ v x = y}

/-- The normalized valuation is algebraic on this span. -/
theorem valuation_algebraic (U : Universal v) {y : V} (hy : y ∈ supported v) (r : Place) :
    valuation U r y ∈ AlgNumbers := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    rw [valuation_apply U r ha]
    simp
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    change valuation U r ((c : ℂ) • x) ∈ AlgNumbers
    rw [map_smul,smul_eq_mul]
    exact mul_mem c.property hx

/-- Finite support in rational primes, uniformly over all the places in
each fiber. -/
theorem valuation_finite (U : Universal v) {y : V} (hy : y ∈ supported v) :
    ∃ s : Finset Nat.Primes, ∀ r : Place, r.p ∉ s → valuation U r y = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨s,hs⟩ := finite_support ha
    exact ⟨s,fun r hr ↦ by rw [valuation_apply U r ha,hs r hr,Rat.cast_zero]⟩
  | zero => exact ⟨∅,fun _ _ ↦ map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t,fun r hr ↦ ?_⟩
    rw [map_add,hs r (fun h ↦ hr (mem_union_left _ h)),
      ht r (fun h ↦ hr (mem_union_right _ h)),add_zero]
  | smul c x _ hx =>
    obtain ⟨s,hs⟩ := hx
    refine ⟨s,fun r hr ↦ ?_⟩
    change valuation U r ((c : ℂ) • x) = 0
    rw [map_smul,hs r hr,smul_zero]

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
