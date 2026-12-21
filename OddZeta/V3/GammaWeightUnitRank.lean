module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitSpace
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational rank at arbitrary exact denominator · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


/-- A rational matrix has the same rank after extension of scalars to ℂ. -/
theorem rational_rank {ι D : Type} [Fintype ι] [Fintype D] (w : ι → D → ℚ) :
    Module.finrank ℂ (span ℂ (Set.range (fun i ↦ algebraMap ℚ ℂ ∘ w i))) =
      Module.finrank ℚ (span ℚ (Set.range w)) := by
  let T : (D → ℚ) →ₗ[ℚ] (D → ℂ) :=
    LinearMap.pi (fun u ↦ (Algebra.linearMap ℚ ℂ).comp (LinearMap.proj u))
  apply le_antisymm
  · have hc : T '' Set.range w = Set.range (fun i ↦ algebraMap ℚ ℂ ∘ w i) := by
      rw [← Set.range_comp]
      rfl
    refine (Submodule.finrank_span_le_finrank_span (R := ℚ)
      (Set.finite_range (fun i ↦ algebraMap ℚ ℂ ∘ w i))).trans ?_
    rw [← hc,← Submodule.map_span]
    exact Submodule.finrank_map_le _ _
  · obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range w)
    have hi' := (linearIndependent_algebraMap_comp_iff (S := ℂ)).mpr hi
    have hs : span ℂ (Set.range (fun i ↦ algebraMap ℚ ℂ ∘ f i)) ≤
        span ℂ (Set.range (fun i ↦ algebraMap ℚ ℂ ∘ w i)) := by
      apply span_mono
      rintro _ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hf i
      exact ⟨j,congrArg (fun y ↦ algebraMap ℚ ℂ ∘ y) hj⟩
    have hr := Submodule.finrank_mono hs
    rwa [finrank_span_eq_card hi',Fintype.card_fin] at hr

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Rescaling a rational weight gives the kernel used in the Fourier calculation. -/
theorem wave_eq [Nontrivial (ZMod N)] (u : (ZMod N)ˣ) :
    wave u = (tau / (2 * (N : ℂ))) • (algebraMap ℚ ℂ ∘ unitWeight u) := by
  funext v
  rw [wave,kernel,Dist.saw,ite_eq_right (v.isUnit.mul u.isUnit).ne_zero,
    Pi.smul_apply,smul_eq_mul,Function.comp_apply,unitWeight,Units.val_mul]
  rw [map_intCast,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_natCast]
  ring

/-- After scalar extension the complex weights and the kernel have the same span. -/
theorem wave_span [Nontrivial (ZMod N)] :
    span ℂ (Set.range (wave (N := N))) =
      span ℂ (Set.range (fun i : (ZMod N)ˣ ↦ algebraMap ℚ ℂ ∘ unitWeight i)) := by
  have hs : tau / (2 * (N : ℂ)) ≠ 0 :=
    div_ne_zero tau_ne (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨v,rfl⟩
    rw [wave_eq]
    exact Submodule.smul_mem _ _ (subset_span ⟨v,rfl⟩)
  · rintro _ ⟨v,rfl⟩
    apply (Submodule.smul_mem_iff _ hs).mp
    rw [← wave_eq]
    exact subset_span ⟨v,rfl⟩

/-- The exact rank counts odd characters with no missing Euler line,
including at non-prime-power levels. -/
theorem exact_rank (hn : 3 ≤ N) :
    Module.finrank ℚ (span ℚ (Set.range (unitWeight (N := N)))) = Fintype.card (Alive N) := by
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  rw [← rational_rank,← wave_span,wave_rank]
end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
