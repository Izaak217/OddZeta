module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusParity
import Mathlib.Tactic.Abel

/-! # Joint marked motions as affine substitutions · v3.0.0

Keep the old action, first displacement and central entries on
their original simultaneous orbit. The substitutions preserving
polynomial identities are closed under composition, even when the
substitutions themselves are only algebraic limit points.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module

/-- The three sets of coordinates of a joint orbit point. -/
abbrev Point (A X Z : Type) := A × X × Z

/-- The data of a left substitution on the joint orbit. -/
structure Step (K A X Z : Type) [Field K] [AddCommGroup X] [Module K X] where
  /-- The action on the original old systems. -/
  a : A
  /-- The linear action on compact homology. -/
  r : End K X
  /-- The scalar action on the central Tate directions. -/
  t : K
  /-- The centered first displacement. -/
  x : X
  /-- The normalized central reading. -/
  z : Z

variable {Γ K A X Z : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]

/-- An allowed left substitution preserves all simultaneous polynomial
identities of the original orbit at every right translate. -/
def Allowed (K : Type) [Field K] {Y : Type} [AddCommGroup Y] [Module K Y]
    (u : Γ → Y) (F : Y → Y) : Prop :=
  ∀ f : Y → K, Regular f → (∀ g, f (u g) = 0) → ∀ g, f (F (u g)) = 0

namespace Step

variable (B : X →ₗ[K] X →ₗ[K] Z) (S T : Step K A X Z)

/-- Similitude identity for the central pairing. -/
def Sim : Prop := ∀ x y, B (S.r x) (S.r y) = S.t • B x y

/-- Action of one marked element by left multiplication. -/
def act (y : Point A X Z) : Point A X Z :=
  (S.a*y.1,S.x + S.r y.2.1,S.z + S.t • y.2.2 + B S.x (S.r y.2.1))

/-- Linear part of the substitution on a variable right factor. -/
def linear : Module.End K (Point A X Z) where
  toFun y := (S.a*y.1,S.r y.2.1,S.t • y.2.2 + B S.x (S.r y.2.1))
  map_add' := by
    intro y w
    refine Prod.ext (mul_add _ _ _) (Prod.ext (map_add _ _ _) ?_)
    change S.t • (y.2.2 + w.2.2) + B S.x (S.r (y.2.1 + w.2.1)) =
      (S.t • y.2.2 + B S.x (S.r y.2.1)) + (S.t • w.2.2 + B S.x (S.r w.2.1))
    rw [smul_add,map_add,map_add]
    abel
  map_smul' := by
    intro c y
    refine Prod.ext (mul_smul_comm _ _ _) (Prod.ext (map_smul _ _ _) ?_)
    change S.t • c • y.2.2 + B S.x (S.r (c • y.2.1)) =
      c • (S.t • y.2.2 + B S.x (S.r y.2.1))
    rw [smul_comm S.t c,map_smul,map_smul,smul_add]

/-- Left multiplication is affine in the right factor. -/
theorem affine (y : Point A X Z) :
    S.act B y = (0,S.x,S.z) + S.linear B y := by
  change (_,_,S.z + S.t • y.2.2 + B S.x (S.r y.2.1)) =
    (0+S.a*y.1,S.x + S.r y.2.1,S.z + (S.t • y.2.2 + B S.x (S.r y.2.1)))
  rw [zero_add,add_assoc]

/-- The product data of two left substitutions. -/
def after : Step K A X Z :=
  ⟨S.a*T.a,S.r*T.r,S.t*T.t,S.x + S.r T.x,S.z + S.t • T.z + B S.x (S.r T.x)⟩

omit [Algebra K A] in
/-- Composition of substitutions uses the actual bilinear product law. -/
theorem after_act (h : S.Sim B) (y : Point A X Z) :
    (S.after B T).act B y = S.act B (T.act B y) := by
  unfold Sim at h
  simp only [after,act,mul_assoc,mul_apply_eq_comp,map_add,LinearMap.add_apply,
    smul_add,mul_smul,h,Prod.mk.injEq]
  exact ⟨True.intro,by abel,by abel⟩

/-- Composition of two allowed substitutions. -/
theorem after_allowed {u : Γ → Point A X Z} (h : S.Sim B)
    (hS : Allowed K u (S.act B)) (hT : Allowed K u (T.act B)) :
    Allowed K u ((S.after B T).act B) := by
  intro f hf h0 g
  rw [S.after_act B T h]
  have he : Regular (fun y => f (S.act B y)) := by
    simp only [S.affine]
    exact hf.affine _ _
  exact hT _ he (hS _ hf h0) g

omit [Algebra K A] in
/-- The similitude law is preserved under products. -/
theorem after_sim (h : S.Sim B) (k : T.Sim B) : (S.after B T).Sim B := by
  intro x y
  unfold Sim at h k
  simp only [after,mul_apply_eq_comp,h,k,mul_smul]

/-- Pure translation, fixing every original coefficient system. -/
def translation (x : X) (z : Z) : Step K A X Z := ⟨1,1,1,x,z⟩

omit [Algebra K A] in
/-- Translations preserve the bilinear pairing on the graded pieces. -/
theorem translation_sim (x : X) (z : Z) :
    (translation (A := A) (K := K) x z).Sim B := fun _ _ => (one_smul K _).symm

end Step
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
