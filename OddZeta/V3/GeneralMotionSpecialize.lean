module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionEntries

/-! # Specializing the compact sign in both commutator words · v3.0.0

First specialize the nested commutator, whose central reading
uses no central lift at all. Specialization of the single commutator
then controls the first displacement.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module

variable {Γ K A V X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z]

namespace SignOver

open Entry

variable {σ : Γ →* A} {ρ : Γ →* End K V} {R : Γ →* End K X}
    [FiniteDimensional K A] (S : SignOver σ ρ) (C : Copies ρ R)

include S C

/-- Sign specialization of a word with only its first displacement. -/
theorem first (g : Γ) (x : X) {f : A × X → K} (hf : Regular f)
    (h : ∀ a, f (σ (word a g),R a x - x) = 0) :
    f (1,(-2 : K) • x) = 0 := by
  have hp := (forward_poly (K := K) (V := V) σ g).prod (move_poly C x)
  have hz (a : Γ) : f (forward σ g (σ a,σ a⁻¹,ρ a),move C x (σ a,σ a⁻¹,ρ a)) = 0 := by
    rw [forward_apply,move,C.action]
    exact h a
  have he := S _ (hp.pull hf) hz
  rwa [forward_sign,move_sign] at he

/-- Sign specialization of a nested commutator. Both inner words use
the same variable arithmetic element, keeping the test in a single orbit. -/
theorem second [FiniteDimensional K X] (B : X →ₗ[K] X →ₗ[K] Z) (g k : Γ) (x y : X)
    {f : A × Z → K} (hf : Regular f)
    (h : ∀ a, f (σ (word (word a g) (word a k)),
      B (R a x - x) (R a y - y) - B (R a y - y) (R a x - x)) = 0) :
    f (1,B ((-2 : K) • x) ((-2 : K) • y) - B ((-2 : K) • y) ((-2 : K) • x)) = 0 := by
  have hp := (((forward_poly (K := K) (V := V) σ g).mul (forward_poly σ k)).mul
    (backward_poly σ g)).mul (backward_poly σ k)
  have hx := move_poly (A := A) C x
  have hy := move_poly (A := A) C y
  have hq := (hx.pair hy B).sub (hy.pair hx B)
  have he := S _ ((hp.prod hq).pull hf) (by
    intro a
    simp only [forward_apply,backward_apply,move,C.action]
    simpa only [word,map_mul] using h a)
  simpa only [forward_sign,backward_sign,mul_one,move_sign] using he

end SignOver
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
