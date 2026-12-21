module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionInverse

/-! # Translation of compact tests above old points · v3.0.0

The old representation may contain further nonsolvable factors.
The only independence required of the pure actions is a test on
the fibre above the old identity.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open GeneralMotion (Regular PolynomialMap OverAt SignOver)

variable {Γ K A V : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V]

/-- Compact points visible in the pure fibre and stable under the
normalized shifts coming from the full representation. -/
structure Separation (σ : Γ →* A) (ρ : Γ →* End K V)
    (S : Set (End K V)) : Prop where
  /-- Group identity. -/
  identity : 1 ∈ S
  /-- Both parities can be tested. -/
  negative : ∀ m ∈ S, -m ∈ S
  /-- Right translation by an arithmetic element covers a common scalar
  multiple of all compact points. -/
  shift : ∀ g, ∃ a : K, a ≠ 0 ∧ ∀ s ∈ S, ∃ t ∈ S, t * ρ g = a • s
  /-- The compact points lie in the polynomial closure above the old identity. -/
  over : ∀ s ∈ S, OverAt σ ρ s

namespace Separation

variable {σ : Γ →* A} {ρ : Γ →* End K V} {S : Set (End K V)}
    (H : Separation σ ρ S)

/-- One common nonzero normalization of the inverse arithmetic action
gives the shift property by multiplication in the compact group. -/
theorem of_mul (one : 1 ∈ S) (neg : ∀ m ∈ S, -m ∈ S)
    (mul : ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S)
    (norm : ∀ g, ∃ a : K, a ≠ 0 ∧ a • ρ g ∈ S)
    (over : ∀ s ∈ S, OverAt σ ρ s) : Separation σ ρ S := by
  refine ⟨one,neg,?_,over⟩
  intro g
  obtain ⟨a,ha,he⟩ := norm g⁻¹
  refine ⟨a,ha,fun s hs => ⟨_,mul _ hs _ he,?_⟩⟩
  rw [mul_assoc,smul_mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_smul_comm,mul_one]

include H in
/-- Simultaneously test old forward and inverse entries at the central sign. -/
theorem sign [FiniteDimensional K A] : SignOver σ ρ :=
  (H.over _ (H.negative _ H.identity)).sign

include H in
/-- Translate a polynomial identity at any arithmetic element to
the entire scaled compact group over the same old matrix. -/
theorem translate {f : A × End K V → K} (hf : Regular f)
    (hz : ∀ g, f (σ g,ρ g) = 0) (g : Γ) :
    ∃ a : K, a ≠ 0 ∧ ∀ s ∈ S, f (σ g,a • s) = 0 := by
  obtain ⟨a,ha,h⟩ := H.shift g
  refine ⟨a,ha,fun s hs => ?_⟩
  obtain ⟨t,ht,he⟩ := h s hs
  let L := (LinearMap.mul K (A × End K V)).flip (σ g,ρ g)
  have hr := (PolynomialMap.linear L).pull hf
  have hv := H.over t ht _ hr (by
    intro k
    change f (σ k * σ g,ρ k * ρ g) = 0
    rw [← map_mul,← map_mul,hz])
  change f (1 * σ g,t * ρ g) = 0 at hv
  rwa [one_mul,he] at hv

end Separation
end OddZeta.V3.Symplectic

#lint+ docBlameThm
