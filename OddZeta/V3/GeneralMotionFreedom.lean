module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionTranslation
import Mathlib.Tactic.Abel

/-! # Independent interpolation in both relative layers · v3.0.0

Liftable first coordinates and pure central translations form
submodules over the coefficient field. The alternating bracket
fills the second module once the first module is known.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion


variable {Γ K A X Z : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]

/-- Alternating brackets span the entire space of central readings. -/
def FullBracket (B : X →ₗ[K] X →ₗ[K] Z) : Prop :=
  ∀ V : Submodule K Z, (∀ x y, B x y - B y x ∈ V) → V = ⊤

namespace Translation

variable [CharZero K] (B : X →ₗ[K] X →ₗ[K] Z) (u : Γ → Point A X Z)

/-- First displacements admitting a lift to the actual simultaneous orbit. -/
def first : Submodule K X where
  carrier := {v | ∃ w, Translation B u v w}
  zero_mem' := ⟨0,zero⟩
  add_mem' := by
    rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.mul k⟩
  smul_mem' := by
    rintro a _ ⟨_,h⟩
    exact ⟨_,h.scale a⟩

/-- Central translations with zero compact displacement. -/
def center : Submodule K Z where
  carrier := {w | Translation B u 0 w}
  zero_mem' := zero
  add_mem' := by
    intro w z h k
    change Translation B u 0 (w+z)
    simpa only [zero_add,map_zero,LinearMap.zero_apply,add_zero] using
      (mul (B := B) (u := u) (v := 0) (y := 0) (w := w) (z := z) h k)
  smul_mem' := by
    intro a z h
    change Translation B u 0 (a • z)
    simpa only [smul_zero,map_zero,LinearMap.zero_apply,add_zero] using
      (scale (B := B) (u := u) (v := 0) (w := z) h a)

variable {B u}

/-- Once every compact displacement lifts, alternating brackets give
the whole center and can be used to correct each chosen lift. -/
theorem full (hx : first B u = ⊤) (hb : FullBracket B) (v : X) (w : Z) :
    Translation B u v w := by
  have lift (x : X) : ∃ z, Translation B u x z := by
    change x ∈ first B u
    rw [hx]
    exact Submodule.mem_top
  have hc : center B u = ⊤ := by
    apply hb
    intro x y
    obtain ⟨_,h⟩ := lift x
    obtain ⟨_,k⟩ := lift y
    exact h.bracket k
  obtain ⟨z,hz⟩ := lift v
  have hw : Translation B u 0 (w-z) := by
    change w-z ∈ center B u
    rw [hc]
    exact Submodule.mem_top
  simpa only [zero_add,map_zero,LinearMap.zero_apply,add_zero,sub_add_cancel]
    using hw.mul hz

/-- Interpolation at arbitrary relative coordinates above each old orbit point. -/
theorem density (hx : first B u = ⊤) (hb : FullBracket B)
    {f : Point A X Z → K} (hf : Regular f) (h : ∀ g, f (u g) = 0)
    (g : Γ) (v : X) (w : Z) : f ((u g).1,v,w) = 0 := by
  let a := v - (u g).2.1
  let b := w - B a (u g).2.1 - (u g).2.2
  have he := full hx hb a b f hf h g
  simpa only [Step.act,Step.translation,one_mul,one_smul,one_apply_eq_self,b,a,sub_add_cancel]
    using he

end Translation
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
