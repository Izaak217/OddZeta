module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFlag

/-! # Faithful products of the old matrix systems · v3.0.0

Concatenation of filtered systems uses the actual joint arithmetic
representation. The full product algebra serves as an ambient algebra
without a surjectivity assumption on the group image.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]
    {σ : G →* A}

variable {B W Y : Type} [Ring B] [Algebra K B]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    {Q : A →ₐ[K] End K W} {T : B →ₐ[K] End K Y} {τ : G →* B}

/-- Two coefficient algebras acting on the direct sum of their spaces. -/
def productAction (Q : A →ₐ[K] End K W) (T : B →ₐ[K] End K Y) :
    A × B →ₐ[K] End K (W × Y) where
  toFun a := (Q a.1).prodMap (T a.2)
  map_one' := by
    apply LinearMap.ext
    intro x
    change (Q 1 x.1,T 1 x.2) = x
    rw [map_one Q,map_one T,one_apply_eq_self,one_apply_eq_self]
  map_zero' := by
    apply LinearMap.ext
    intro x
    change (Q 0 x.1,T 0 x.2) = 0
    rw [map_zero,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    change (Q (a.1*b.1) x.1,T (a.2*b.2) x.2) =
      (Q a.1 (Q b.1 x.1),T a.2 (T b.2 x.2))
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
  map_add' a b := by
    apply LinearMap.ext
    intro x
    change (Q (a.1+b.1) x.1,T (a.2+b.2) x.2) =
      (Q a.1 x.1+Q b.1 x.1,T a.2 x.2+T b.2 x.2)
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply]
  commutes' c := by
    apply LinearMap.ext
    intro x
    change (Q (algebraMap K A c) x.1,T (algebraMap K B c) x.2) = _
    rw [Q.commutes,T.commutes,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    rfl

/-- The direct sum is faithful on the ambient product algebra. -/
theorem productAction_injective (hQ : Function.Injective Q) (hT : Function.Injective T) :
    Function.Injective (productAction Q T) := by
  intro a b h
  exact Prod.ext (hQ (LinearMap.ext fun x =>
    congrArg Prod.fst (DFunLike.congr_fun h (x,0)))) (hT (LinearMap.ext fun y =>
      congrArg Prod.snd (DFunLike.congr_fun h (0,y))))

variable {g g' : ℕ}

/-- Transport a compact projection by linear readout, allowing the
strict genus bound to increase at the next stage of the induction. -/
def Smaller.pull (D : Smaller K σ g) (le : g ≤ g') (L : B →ₗ[K] A)
    (h : ∀ s, L (τ s) = σ s) : Smaller K τ g' where
  h := D.h
  lt := lt_of_lt_of_le D.lt le
  W := D.W
  basis := D.basis
  form := D.form
  nd := D.nd
  action := D.action
  sim := D.sim
  pr := D.pr.comp L
  read := fun s => by rw [LinearMap.comp_apply,h,D.read]

variable {ι κ : Type}

/-- All compact factors of both old systems are retained in the
product. No condition across the two lists is required. -/
def productBlocks (R : ι → Smaller K σ g) (S : κ → Smaller K τ g') (le : g ≤ g') :
    ι ⊕ κ → Smaller K (σ.prod τ) g'
  | .inl i => (R i).pull le (LinearMap.fst K A B) (fun _ => rfl)
  | .inr k => (S k).pull le_rfl (LinearMap.snd K A B) (fun _ => rfl)
end OddZeta.V3.Symplectic

#lint+ docBlameThm
