module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchExteriorMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact rational dilogarithm relation with its separate Tate square · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Alternating

open Finset
open scoped Classical

open Primitive Symbols
open scoped TensorProduct

variable {V P I : Type} [AddCommGroup V] [Module ℂ V]
    {D : Places V P} {x : I → ℂ}

/-- Finite algebraic rows on just the primitive weight-two values. -/
abbrev OldRow := {i : Character.Index // i.j = 2} →₀ AlgNumbers

/-- The actual value of such a row. -/
def oldValue : OldRow →ₗ[AlgNumbers] ℂ :=
  Finsupp.linearCombination AlgNumbers (fun i : {j : Character.Index // j.j = 2} ↦ i.val.value)

/-- The rational action agrees with the action of its image in the algebraic numbers. -/
theorem rational_action (q : ℚ) (z : ℂ) : (q : AlgNumbers) • z = q • z := by
  change algebraMap AlgNumbers ℂ (q : AlgNumbers) * z = q • z
  rw [map_ratCast,Rat.smul_def]

/-- The pure marked kernel gives an exact rational shift times the Tate
square, in addition to the algebraic primitive character row. -/
theorem Marking.expansion (M : Marking D x) (e : M.E) (he : M.image e = 0) :
    ∃ (q : ℚ) (c : OldRow), M.period e = q • tau ^ 2 + oldValue c := by
  have hs := M.cover (LinearMap.mem_ker.mpr he)
  clear he
  induction hs using Submodule.span_induction with
  | mem e he =>
    rcases he with h|⟨h,rfl⟩
    · exact ⟨1,0,by rw [Set.mem_singleton_iff.mp h,M.shear_period,one_smul,map_zero,add_zero]⟩
    · exact ⟨M.offset h,M.coeff h,M.old_period h⟩
  | zero => exact ⟨0,0,by rw [map_zero,zero_smul,map_zero,add_zero]⟩
  | add e f _ _ he hf =>
    obtain ⟨a,c,he⟩ := he
    obtain ⟨b,d,hf⟩ := hf
    refine ⟨a+b,c+d,?_⟩
    rw [map_add,map_add,he,hf,add_smul]
    abel
  | smul a e _ he =>
    obtain ⟨b,c,he⟩ := he
    refine ⟨a*b,(a : AlgNumbers) • c,?_⟩
    rw [_root_.map_smul,_root_.map_smul,he,smul_add,mul_smul]
    rw [rational_action]

variable [Fintype I]

/-- All algebraic-linear alternating tests vanish on a rational wedge relation. -/
theorem symmetric_of_wedge (A B : I → V) (r : I → ℚ)
    (hr : (∑ i, r i • wedge (A i) (B i)) = 0) :
    SymmetricSum (fun i ↦ (r i : AlgNumbers)) A B := by
  intro L R
  let T := (LinearMap.mul' ℚ ℂ).comp
    (TensorProduct.map (L.restrictScalars ℚ) (R.restrictScalars ℚ))
  have ht := congrArg T hr
  rw [map_zero,map_sum] at ht
  simp only [_root_.map_smul,T,LinearMap.comp_apply,wedge,map_sub,
    TensorProduct.map_tmul,LinearMap.mul'_apply,LinearMap.restrictScalars_apply,
    Rat.smul_def] at ht
  simpa only [rational_action,Rat.smul_def] using ht

/-- The rational Baer relation gives simultaneously the full numerical
formula and membership of its total logarithmic correction in the old
field. No assertion that each individual log product is old is needed. -/
theorem rational_formula (M : Marking D x) (hx : ∀ i, EndpointArgument (x i)) (r : I → ℚ)
    (hr : (∑ i, r i • wedge (D.left (x i)) (D.v (x i))) = 0) :
    (∑ i, r i • D.correction (x i)) ∈ comparisonField ∧
    ∃ (q : ℚ) (c : OldRow), (∑ i, r i • li (x i) 2) =
      q • tau ^ 2 + oldValue c + ∑ i, r i • D.correction (x i) := by
  constructor
  · have hh := D.correction_mem hx
      (symmetric_of_wedge (D.left ∘ x) (D.v ∘ x) r hr)
    simpa only [rational_action] using hh
  have he : M.image (∑ i, r i • M.difference i) = 0 := by
    rw [map_sum]
    simp only [_root_.map_smul,M.image_difference]
    simp_rw [smul_comm _ ((2 : ℚ)⁻¹)]
    rw [← Finset.smul_sum,hr,smul_zero]
  obtain ⟨q,c,hc⟩ := M.expansion _ he
  rw [map_sum] at hc
  simp only [_root_.map_smul,M.period_difference,smul_sub,sum_sub_distrib] at hc
  exact ⟨q,c,sub_eq_iff_eq_add.mp hc⟩

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
