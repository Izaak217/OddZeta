module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchExteriorCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational descent of the alternating relation · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Alternating

open Finset
open scoped Classical

open Primitive Symbols
open scoped TensorProduct


variable {I V P : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] {D : Places V P}

/-- A rational linear relation with algebraic coefficients holds coefficient by
coefficient in every rational dual coordinate of the algebraic numbers. -/
theorem extract {c : I → AlgNumbers} {r : I → ℚ}
    (h : (∑ i, c i • (r i : ℂ)) = 0) (f : AlgNumbers →ₗ[ℚ] ℚ) :
    (∑ i, f (c i) * r i) = 0 := by
  have he : (∑ i, r i • c i) = 0 := by
    apply (algebraMap AlgNumbers ℂ).injective
    rw [map_sum,map_zero,← h]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Rat.smul_def,map_mul,map_ratCast,Algebra.smul_def,mul_comm]
  have ht := congrArg f he
  rw [map_sum,map_zero] at ht
  simpa only [_root_.map_smul,smul_eq_mul,mul_comm] using ht

/-- Recover a linear combination over algebraic scalars from its rational
components, in any algebraic-linear target subspace. -/
theorem reassemble {c : I → AlgNumbers} {y : I → ℂ} {S : Submodule AlgNumbers ℂ}
    (h : ∀ f : AlgNumbers →ₗ[ℚ] ℚ, (∑ i, f (c i) • y i) ∈ S) :
    (∑ i, c i • y i) ∈ S := by
  let b := Module.Free.chooseBasis ℚ AlgNumbers
  let s := univ.biUnion fun i ↦ (b.repr (c i)).support
  have he (i : I) : (∑ j ∈ s, b.coord j (c i) • b j) = c i := by
    have hs : (b.repr (c i)).support ⊆ s :=
      subset_biUnion_of_mem (fun k ↦ (b.repr (c k)).support) (mem_univ i)
    have hu := b.linearCombination_repr (c i)
    rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ hs _ (by simp)] at hu
    exact hu
  have ht : (∑ i, c i • y i) = ∑ j ∈ s, b j • ∑ i, b.coord j (c i) • y i := by
    simp only [Finset.smul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ ↦ ?_)
    conv_lhs => rw [← he i, sum_smul]
    exact sum_congr rfl fun j _ ↦ (smul_assoc _ _ _).trans (smul_comm _ _ _)
  rw [ht]
  exact S.sum_mem fun j _ ↦ S.smul_mem _ (h (b.coord j))

/-- The alternating tensor on the original rational Kummer space. -/
def wedge (x y : V) : V ⊗[ℚ] V := x ⊗ₜ[ℚ] y - y ⊗ₜ[ℚ] x

/-- Vanishing of an algebraic alternating relation implies a rational
tensor identity for every rational component of its coefficients. -/
theorem descend (U : Universal D.v) (x : I → ℂ) (hx : ∀ i, EndpointArgument (x i))
    (c : I → AlgNumbers) (hs : SymmetricSum c (D.left ∘ x) (D.v ∘ x))
    (f : AlgNumbers →ₗ[ℚ] ℚ) :
    (∑ i, f (c i) • wedge (D.left (x i)) (D.v (x i))) = 0 := by
  let b := Module.Free.chooseBasis ℚ V
  let B := b.baseChange ℂ
  apply (b.tensorProduct b).repr.injective
  ext ⟨j,k⟩
  rw [map_sum,map_zero,Finsupp.finsetSum_apply,Finsupp.zero_apply]
  simp only [_root_.map_smul,Finsupp.smul_apply,wedge,map_sub,Finsupp.sub_apply,
    Module.Basis.tensorProduct_repr_tmul_apply,smul_eq_mul]
  apply extract (c := c) _ f
  let L := ((B.coord j).comp (lift U)).restrictScalars AlgNumbers
  let R := ((B.coord k).comp (lift U)).restrictScalars AlgNumbers
  rw [← hs L R]
  refine sum_congr rfl (fun i _ ↦ ?_)
  simp only [L,R,B,LinearMap.restrictScalars_apply,LinearMap.comp_apply,
    Function.comp_apply,Module.Basis.coord_apply,(on_endpoint U (hx i)).1,
    (on_endpoint U (hx i)).2,Module.Basis.baseChange_repr_tmul,Rat.smul_def,
    mul_one,Rat.cast_sub,Rat.cast_mul]
  ring_nf

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
