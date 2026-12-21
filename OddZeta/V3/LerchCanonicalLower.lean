module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchCanonicalRanks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two lower ranks without any upper period comparison · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Canonical

open Finset
open scoped Classical

open Primitive Abelian Alternating


open Symbols

namespace Lower

variable {I V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P} {J : Finset Index}

/-- Nonendpoint positions always occur in the regular list, even at low weights. -/
def interior (x : I → Index) (hJ : ∀ i, x i ∈ J) {k : ℕ} (hk : ∀ i, (x i).k = k) :
    {i // ¬(x i).Endpoint} → {j : regularPart J // j.val.k = k} :=
  fun i ↦ ⟨⟨x i.val,mem_filter.mpr ⟨hJ i.val,(x i.val).regular_iff.mpr (.inl i.property)⟩⟩,
    hk i.val⟩

/-- Endpoint positions at either low weight occur in the corresponding matrix. -/
def edge (x : I → Index) (hJ : ∀ i, x i ∈ J) {k : ℕ} (hk : ∀ i, (x i).k = k) :
    {i // (x i).Endpoint} → lowPart J k :=
  fun i ↦ ⟨x i.val,mem_filter.mpr ⟨hJ i.val,i.property,hk i.val⟩⟩

/-- Full Kummer detection at the first weight for an arbitrary injective sublist. -/
theorem first_rank [Fintype I] (R : ArithmeticRanks J D)
    (rank : LinearIndependent AlgNumbers (matrixOne J (D.diff ∘ D.v)))
    (x : I → Index) (hx : Function.Injective x) (hJ : ∀ i, x i ∈ J)
    (hk : ∀ i, (x i).k = 1) :
    LinearIndependent ℂ (fun i ↦ firstDirections D (R.project ∘ D.v) (x i)) := by
  apply ArithmeticRanks.independent_projected (LinearMap.fst ..) _ (fun i ↦ (x i).Endpoint)
  · exact R.first.comp (interior x hJ hk) (fun _ _ h ↦
      Subtype.ext (hx (congrArg (fun i : RegularFirst J ↦ i.val.val) h)))
  · apply LinearIndependent.of_comp (LinearMap.snd ..)
    have h := extend_column_rank (matrixOne_algebraic D) rank
    have he : matrixOne J (D.diff ∘ D.v) = fun i : lowPart J 1 ↦
        i.val.firstClass (D.diff ∘ D.v) := (funext (firstClass_matrixOne D)).symm
    rw [he] at h
    exact h.comp (edge x hJ hk) (fun _ _ ht ↦
      Subtype.ext (hx (congrArg (fun i : lowPart J 1 ↦ i.val) ht)))
  · intro i hi
    exact firstClass_abelian_zero (u := R.project ∘ D.v)
      (fun _ h ↦ R.abelian _ (D.arguments h))
      (edge x hJ hk ⟨i,hi⟩)

/-- Every second-order endpoint symbol is detected on the tensor square.
This uses algebraicity of its coordinates and the actual alternating tests. -/
theorem endpoint_rank (U : Universal D.v)
    (rank : LinearIndependent AlgNumbers (matrixTwo J D.v (pair U))) :
    LinearIndependent ℂ (fun i : lowPart J 2 ↦ fun t : Test V ℂ 0 ↦
      regularSymbol D.v i.val t) := by
  let b := Module.Free.chooseBasis ℚ V
  have h := rank.map' ((coordinates b).restrictScalars AlgNumbers)
    (LinearMap.ker_eq_bot.mpr (coordinates_injective b))
  have he := extend_column_rank (wedges U b J).algebraic h
  apply LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ (basic U b))
  convert he using 1
  symm
  funext i t
  have hi : i.val.Low 2 := (mem_filter.mp i.property).2
  change ((coordinates b).restrictScalars AlgNumbers) (matrixTwo J D.v (pair U) i) t = regularSymbol D.v i.val (basic U b t)
  rw [Ordinary.matrix_evaluate D _ (fun x ↦ by rw [pair_apply,sub_self]),regularSymbol,
    Index.sample_low _ hi le_rfl,← Index.evaluate_eq,Index.evaluate,Index.evaluate,
    map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, Pi.smul_apply, LinearMap.restrictScalars_apply, paired]
  rfl

/-- All length-two tests suffice for every injective list of second-order labels. -/
theorem second_rank [Fintype I] (R : ArithmeticRanks J D) (U : Universal D.v)
    (rank : LinearIndependent AlgNumbers (matrixTwo J D.v (pair U)))
    (x : I → Index) (hx : Function.Injective x) (hJ : ∀ i, x i ∈ J)
    (hk : ∀ i, (x i).k = 2) :
    LinearIndependent ℂ (fun i ↦ fun t : Test V ℂ 0 ↦ regularSymbol D.v (x i) t) := by
  apply ArithmeticRanks.independent_projected (LinearMap.funLeft ℂ ℂ R.rotationTest)
    _ (fun i ↦ (x i).Endpoint)
  · exact R.second.comp (interior x hJ hk) (fun _ _ h ↦
      Subtype.ext (hx (congrArg (fun i : RegularSecond J ↦ i.val.val) h)))
  · exact (endpoint_rank U rank).comp (edge x hJ hk) (fun _ _ h ↦
      Subtype.ext (hx (congrArg (fun i : lowPart J 2 ↦ i.val) h)))
  · intro i hi
    funext t
    exact regularSymbol_zero_of_abelian (R.rotationTest_zero t) (edge x hJ hk ⟨i,hi⟩)

end Lower


end OddZeta.V3.Lerch.Canonical
end

#lint+ docBlameThm
