module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionNested
import Mathlib.Tactic.Abel

/-! # All relative coordinates over an arbitrary old action · v3.0.0

Subtract the central entry of each actual commutator by an available
pure central translation. The remaining test is polynomial in the old
and compact entries. Specializing to the sign recovers a spanning set
of pure first translations.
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

/-- Remove an unknown second coordinate before specializing the compact sign. -/
theorem first_shift (hs : KernelSpan ρ τ x) (hb : FullBracket B)
    (g : pureKernel ρ τ) :
    Translation B (orbit (σ.prod ρ) x z) ((-2 : K) • x g) 0 := by
  intro f hf hz b
  have hg : ρ g = 1 := g.property.1
  have ht := hf.first_test (σ b) (ρ b) (x b) (z b) B
  have he := S.first C g (x g) ht (by
    intro a
    have ha := word_kernel τ a g hg
    have hw : Translation B (orbit (σ.prod ρ) x z) 0 (-z (word a g)) := by
      change -z (word a g) ∈ Translation.center B (orbit (σ.prod ρ) x z)
      rw [D.central C S hs hb]
      exact Submodule.mem_top
    have hj := hw f hf hz (word a g * b)
    rw [D.shifted C σ _ ha b,D.moved a g (C.fixed hg)] at hj
    simp only [Step.act,Step.translation,one_mul,one_apply_eq_self,zero_add,one_smul,
      map_zero,LinearMap.zero_apply,add_zero,← add_assoc,neg_add_cancel] at hj
    exact hj)
  simpa only [Step.act,Step.translation,orbit,MonoidHom.prod_apply,one_mul,one_smul,
    one_apply_eq_self,zero_add] using he

/-- The entire first layer is available at the identity of both original systems. -/
theorem first_over (hs : KernelSpan ρ τ x) (hb : FullBracket B) :
    Translation.first B (orbit (σ.prod ρ) x z) = ⊤ := by
  apply top_unique
  rw [← scaled_span hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact ⟨0,D.first_shift C S hs hb g⟩

/-- Joint density over every old and compact translate, with no solvability condition. -/
theorem arbitrary_old (hs : KernelSpan ρ τ x) (hb : FullBracket B)
    {f : Point (A × End K V) X Z → K} (hf : Regular f)
    (hz : ∀ g, f ((σ g,ρ g),x g,z g) = 0) (g : Γ) (v : X) (w : Z) :
    f ((σ g,ρ g),v,w) = 0 :=
  Translation.density (D.first_over C S hs hb) hb hf hz g v w

end Dynamics
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
