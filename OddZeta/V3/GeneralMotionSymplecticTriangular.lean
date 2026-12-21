module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticProfile
public import OddZeta.V3.CMFlag
import Mathlib.Tactic.Ring

/-! # Original triangular actions from the CM coefficient row · v3.0.0

The translate formula and cyclicity force the actual matrix
multiplication law. No representation law is added as a new
hypothesis on the CM translation coefficients.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Perfect)
open GeneralMotion (Regular PolynomialMap)
open scoped Classical

variable {Γ K B : Type} [Group Γ] [Field K] {H : Subgroup Γ}
    {r : Γ → B → K} {h g : ℕ}

open Period (Cyclic)

namespace Triangular

variable [Fintype B] [LinearOrder B] {d : B → Γ → K} (T : CM.Flag r d)

/-- Matrix action on coefficient columns in the old weight flag. -/
def act (s : Γ) : End K (B → K) where
  toFun x i := ∑ j, T.a s i j * x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

/-- Evaluation of a transformed coefficient column is the right
translate of the original function. -/
theorem translate (s t : Γ) (x : B → K) :
    (∑ i, act T t x i * r s i) = ∑ j, x j * r (s*t) j := by
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,T.translate,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [LinearOrder B] in
/-- The old cyclic row detects every coefficient difference. -/
theorem detect (cy : Cyclic H r) {x y : B → K}
    (h : ∀ s : H, (∑ i, x i * r s.val i) = ∑ i, y i * r s.val i) : x = y := by
  apply sub_eq_zero.mp
  funext i
  apply (Period.total_iff _).mp cy (x-y) _ i
  intro s
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,h,sub_self]

/-- The translate matrices form an actual representation. -/
def action (cy : Cyclic H r) : H →* End K (B → K) where
  toFun s := act T s.val
  map_one' := by
    apply LinearMap.ext
    intro x
    apply detect cy
    intro s
    change (∑ i, act T 1 x i * r s.val i) = ∑ j, x j * r s.val j
    rw [translate,mul_one]
  map_mul' s t := by
    apply LinearMap.ext
    intro x
    apply detect cy
    intro g
    change (∑ i, act T (s.val*t.val) x i * r g.val i) =
      ∑ i, act T s.val (act T t.val x) i * r g.val i
    rw [translate,translate,translate,mul_assoc]

/-- Read the original row from the resulting arithmetic matrices. -/
theorem read (cy : Cyclic H r) : Read H (action T cy) r := by
  intro b
  let L := (LinearMap.id (R := K) (M := End K (B → K))).flip (Pi.single b 1)
  refine ⟨fun M => ∑ i, L M i * r 1 i,?_,?_⟩
  · apply Regular.sum Finset.univ (fun i M => L M i * r 1 i)
    intro i _
    exact (Regular.linear ((LinearMap.proj i).comp L)).mul (.const _)
  · intro s
    have ht := translate T 1 s.val (Pi.single b 1)
    change r s.val b = ∑ i, act T s.val (Pi.single b 1) i * r 1 i
    simpa [Pi.single_apply] using ht.symm

end Triangular
end OddZeta.V3.Symplectic

#lint+ docBlameThm
