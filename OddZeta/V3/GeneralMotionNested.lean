module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSpecialize
public import OddZeta.V3.GeneralMotionShifted
public import OddZeta.V3.GeneralMotionBracket

/-! # Pure central translations over a nonsolvable old system · v3.0.0

The nested commutator has zero first displacement, and its central
coordinate contains no unknown lifts. Specialization depends only on
the old and pure matrices. All the old actions cancel at the sign.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module

variable {Γ K A V X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z]

variable {σ : Γ →* A} {ρ : Γ →* End K V} {R : Γ →* End K X}
    {τ : Γ →* Kˣ} {x : Γ → X} {z : Γ → Z} {B : X →ₗ[K] X →ₗ[K] Z}

namespace Dynamics

variable [FiniteDimensional K A] [FiniteDimensional K X] [CharZero K]
    (D : Dynamics R τ x z B) (C : Copies ρ R) (S : SignOver σ ρ)

include D C S

omit [CharZero K] in
/-- Every bracket of two sign-scaled arithmetic displacements occurs
as a pure central translation over the joint old and compact orbit. -/
theorem nested (g k : pureKernel ρ τ) :
    Translation B (orbit (σ.prod ρ) x z) 0
      (B ((-2 : K) • x g) ((-2 : K) • x k) - B ((-2 : K) • x k) ((-2 : K) • x g)) := by
  intro f hf hz b
  have hg : ρ g = 1 := g.property.1
  have hk : ρ k = 1 := k.property.1
  have ht := hf.central_test (σ b) (ρ b) (x b) (z b)
  have he := S.second C B g k (x g) (x k) ht (by
    intro a
    have ha := word_kernel τ a g hg
    have hb := word_kernel τ a k hk
    have hj := word_kernel τ (word a g) (word a k) (show ρ (word a k) = 1 from hb.1)
    have hw := hz (word (word a g) (word a k) * b)
    have hu : R (word a g) = 1 := C.fixed ha.1
    have hv : R (word a k) = 1 := C.fixed hb.1
    rw [D.shifted C σ _ hj b,D.fixed_word _ _ hu hv,D.second_word _ _ hu hv ha.2 hb.2,
      D.moved a g (C.fixed hg),D.moved a k (C.fixed hk),zero_add,map_zero,
      LinearMap.zero_apply,add_zero] at hw
    exact hw)
  simpa only [Step.act,Step.translation,orbit,MonoidHom.prod_apply,one_mul,one_smul,
    one_apply_eq_self,zero_add,map_zero,LinearMap.zero_apply,add_zero] using he

/-- All central coordinates can be chosen at the old and compact identity. -/
theorem central (hs : KernelSpan ρ τ x) (hb : FullBracket B) :
    Translation.center B (orbit (σ.prod ρ) x z) = ⊤ := by
  exact hb.on_span (scaled_span hs) _ (fun g k => D.nested C S g k)

end Dynamics
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
