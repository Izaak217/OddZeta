module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticActual
public import OddZeta.V3.GeneralMotionSymplecticScalar

/-! # Marked compact action on the integral lattice · v3.0.0

The comparison extends operators and pairings to the coefficient
field. A common nonzero Tate scale allows an arbitrary basis of the
multiplier line.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp T slide slide_apply slide_mem)

variable {W : Type} [AddCommGroup W] [Module ℚ_[2] W]
    {B₀ : Form ℚ_[2] W} {Λ : Set W}

variable {K V : Type} [Field K] [Algebra ℚ_[2] K] [AddCommGroup V] [Module K V]
    {P : Form K V}

variable {Γ : Type} [Group Γ] {Φ : Γ →* (W ≃ₗ[ℚ_[2]] W)} {H : Subgroup Γ}
    {ρ : H →* End K V}

/-- Scalar extension of the dyadic compact action and polarization. -/
structure DyadicMark (B₀ : Form ℚ_[2] W) (Λ : Set W) (Φ : Γ →* (W ≃ₗ[ℚ_[2]] W))
    (P : Form K V) (ρ : H →* End K V) where
  /-- The vector comparison. -/
  vec : W →+ V
  /-- Comparison respects the local coefficient field. -/
  scale : ∀ (a : ℚ_[2]) x, vec (a • x) = algebraMap ℚ_[2] K a • vec x
  /-- The integral lattice spans after scalar extension. -/
  spans : Submodule.span K (vec '' Λ) = ⊤
  /-- A common change of basis on the multiplier line. -/
  factor : K
  /-- The change is invertible. -/
  nonzero : factor ≠ 0
  /-- Comparison of pairings. -/
  pairing : ∀ x y, P.ψ (vec x) (vec y) = factor * algebraMap ℚ_[2] K (B₀.ψ x y)
  /-- The compact action is the restricted arithmetic action. -/
  action : ∀ g : H, ∀ x, ρ g (vec x) = vec (Φ g.val x)

namespace DyadicMark

variable (M : DyadicMark B₀ Λ Φ P ρ)

/-- The rational local space also spans after extension. -/
theorem spans_range : Submodule.span K (Set.range M.vec) = ⊤ := by
  apply top_unique
  rw [← M.spans]
  exact Submodule.span_mono (Set.image_subset_range _ _)

include M in
/-- The finite restriction contains an actual nontrivial homothety
on the marked projection. -/
theorem scalar (B : Polarized B₀ Λ)
    (index : Φ.range.relIndex (integralGroup B₀ Λ) ≠ 0) (hH : H.index ≠ 0) :
    ∃ s : H, ∃ d : K, d ≠ 1 ∧ ρ s = d • (1 : End K V) :=
  marked_scalar B.stable index hH _ M.spans_range M.scale M.action

/-- Every lattice vector gives an actual transvection with some
nonzero parameter, including after scalar extension. -/
theorem slides (B : Polarized B₀ Λ)
    (index : Φ.range.relIndex (integralGroup B₀ Λ) ≠ 0) (hH : H.index ≠ 0)
    {x : W} (hx : x ∈ Λ) :
    ∃ s : H, ∃ a : K, a ≠ 0 ∧ ρ s = slide P (M.vec x) a := by
  obtain ⟨s,n,hn,he⟩ := actual_slide B index hH hx
  have hn' : algebraMap ℚ_[2] K (n:ℚ_[2]) ≠ 0 := by
    rw [← map_zero (algebraMap ℚ_[2] K)]
    exact (algebraMap ℚ_[2] K).injective.ne (by exact_mod_cast hn.ne')
  refine ⟨s,algebraMap ℚ_[2] K (n:ℚ_[2]) * M.factor⁻¹,
    mul_ne_zero hn' (inv_ne_zero M.nonzero),LinearMap.ext_on_range M.spans_range ?_⟩
  intro y
  rw [M.action,he,slide_apply,slide_apply,map_add,M.scale,M.pairing,
    map_mul,mul_assoc,inv_mul_cancel_left₀ M.nonzero]

end DyadicMark
end OddZeta.V3.Symplectic

#lint+ docBlameThm
