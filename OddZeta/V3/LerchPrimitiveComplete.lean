module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveEvenEstimate
public import OddZeta.V3.LerchPrimitiveMain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vanishing of every residual kernel and the full interior rank · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {M e Q : ℕ} [NeZero (2 * M)] [NeZero e] [NeZero Q] {q : Nat.Primes}
    {z : ℂ} {V P Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    {D : Places V P} {J : Finset Index}

namespace Chart.Solution

variable {C : Chart e (2 * M) Q} (S : C.Solution q)

/-- The residual even vector cannot be nonzero. The antipodal identity
allows the maximum of the centered part to be taken away from zero. -/
theorem reduced_zero (hs : EvenData M e) (R : Reduced M S.V z) : S.w = 0 := by
  let A := (univ : Finset (ZMod (2 * M))).filter fun v => 2 ∣ v.val
  have hA : A.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ _, by rw [val_zero]; exact dvd_zero _⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image A (fun v => ‖S.V v - z‖) hA
  have hv₂ := (mem_filter.mp hv).2
  let Y := ‖S.V v - z‖
  have hY : 0 ≤ Y := norm_nonneg _
  have hm (w : ZMod (2 * M)) (hw : 2 ∣ w.val) : ‖S.V w - z‖ ≤ Y :=
    hmax w (mem_filter.mpr ⟨mem_univ _,hw⟩)
  have hz := S.bound_constant hs R hY hm
  have hzero : Y = 0 := by
    by_cases h4 : 4 ∣ v.val
    · obtain ⟨w, hw, hw₄, he⟩ : ∃ w : ZMod (2 * M),
          w ≠ 0 ∧ 4 ∣ w.val ∧ ‖S.V w - z‖ = Y := by
        by_cases h : v = 0
        · obtain ⟨_,h₁,h₂⟩ := hs.2.2.2.2.2.2 v
          refine ⟨v + (M : ZMod (2*M)), h₂ h, by omega, ?_⟩
          have hp := R.pair v (by omega)
          have ht : S.V (v + (M : ZMod (2*M))) - z = -(S.V v - z) := by
            linear_combination hp
          rw [ht,norm_neg]
        · exact ⟨v,h,h4,rfl⟩
      have hl := S.bound_high hs R hY hm hz w hw hw₄
      linarith [norm_sub_le (S.V w) z]
    · unfold Y
      rw [R.low v (by omega),sub_self,norm_zero]
  have hz₀ : z = 0 := norm_le_zero_iff.mp (by rw [hzero,zero_mul] at hz; exact hz)
  apply S.zero
  intro w
  by_cases hw : 2 ∣ w.val
  · have ht := hm w hw
    rw [hzero, hz₀, sub_zero] at ht
    exact norm_le_zero_iff.mp ht
  · exact R.odd w (by omega)

end Chart.Solution

/-- Every putative interior failure is impossible from rotation, all
archimedean embeddings and the primitive places with their norm bounds.
The final eleven rows are handled by the even-profile contraction. -/
theorem Failure.impossible (R : Failure J D.v) (H : Ordinary.Archimedean D)
    (F : Supply J D.v) : False := by
  have hr := R.even_rows H F
  have hs := hr.data.1
  have : NeZero (2 * R.M) := R.residue_pos
  obtain ⟨C,S,hw⟩ := R.solution H hs.2.1
  obtain ⟨z,hz⟩ := R.B.reduced C S hw hr (R.even_support F hr)
  exact R.B.nonzero (hw.symm.trans (S.reduced_zero hs hz))

/-- Full primitive interior rank for arbitrary finite sets of twists.
All short arithmetic cases are proved internally. -/
theorem local_all (H : Ordinary.Archimedean D) (T : Rotation.Action J D)
    (F : Supply J D.v) : Rotation.Local J D := by
  apply local_of_no_failure H T
  constructor
  exact fun R => R.impossible H F

variable {E : D.Exterior Y} {A : Selection (matrixOne J (D.diff ∘ D.v))}
    {B : Selection (matrixTwo J D.v E.pair)}

/-- The numerical criterion after the proof of all interior rank
cases. Only the rotation, places, endpoint and comparison inputs remain. -/
theorem complete_criterion (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (Z : ExteriorCoordinates E) (T : Rotation.Action J D) (H : Ordinary.Archimedean D)
    (F : Supply J D.v) (G : Boundary.Inputs J D)
    (rows : Products.Stages ((T.arithmetic (local_all H T F) G).toClassRanks Z A B)) :
    AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧
      LinearIndependent AlgNumbers (matrixOne J (D.diff ∘ D.v)) ∧
      LinearIndependent AlgNumbers (matrixTwo J D.v E.pair) :=
  joint_criterion C tc Z T (local_all H T F) G rows


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
