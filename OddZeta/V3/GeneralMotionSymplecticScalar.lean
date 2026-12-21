module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticIntegral

/-! # A nontrivial scalar on every finite restriction · v3.0.0

Take a positive power of the integral scalar three in the original
image, then a second positive power in the chosen subgroup. Extend
the resulting operator to the comparison field by a spanning marking.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module

variable {W : Type} [AddCommGroup W] [Module ℚ_[2] W]
    {P : Form ℚ_[2] W} {Λ : Set W}

variable {Γ : Type} [Group Γ] {ρ : Γ →* (W ≃ₗ[ℚ_[2]] W)}

/-- A finite-index compact projection contains a genuine nontrivial scalar
even after any finite restriction of the arithmetic group. -/
theorem integral_scalar (stable : ∀ (c : ℤ_[2]) x, x ∈ Λ → (c : ℚ_[2]) • x ∈ Λ)
    (index : ρ.range.relIndex (integralGroup P Λ) ≠ 0)
    {H : Subgroup Γ} (hH : H.index ≠ 0) :
    ∃ s : H, ∃ d : ℚ_[2], d ≠ 1 ∧ ∀ x, ρ s.val x = d • x := by
  have h3 : IsUnit (3 : ℤ_[2]) := by
    simpa only [Nat.cast_ofNat] using (PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 2 3)))
  obtain ⟨a,ha⟩ := h3
  have hc : ((a : ℤ_[2]) : ℚ_[2]) = 3 := by
    rw [ha]
    simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := 2) 3
  obtain ⟨n,hn,_,hg⟩ := ρ.range.exists_pow_mem_of_relIndex_ne_zero index (unit_mem stable a)
  obtain ⟨g,he⟩ := hg.1
  obtain ⟨m,hm,_,hs⟩ := H.exists_pow_mem_of_index_ne_zero hH g
  refine ⟨⟨g^m,hs⟩,3^(n*m),Elliptic.triple_infinite (Nat.mul_pos hn hm),fun x => ?_⟩
  change ρ (g^m) x = _
  rw [map_pow,he,← pow_mul,unit_pow,hc]

variable {K V : Type} [Field K] [Algebra ℚ_[2] K] [AddCommGroup V] [Module K V]

/-- Transfer of the actual scalar to the chosen local marking. The old
and compact group closures are not used in this step. -/
theorem marked_scalar (stable : ∀ (c : ℤ_[2]) x, x ∈ Λ → (c : ℚ_[2]) • x ∈ Λ)
    (index : ρ.range.relIndex (integralGroup P Λ) ≠ 0)
    {H : Subgroup Γ} (hH : H.index ≠ 0) {R : H →* End K V}
    (e : W → V) (spans : Submodule.span K (Set.range e) = ⊤)
    (scale : ∀ (a : ℚ_[2]) x, e (a • x) = algebraMap ℚ_[2] K a • e x)
    (action : ∀ g : H, ∀ x, R g (e x) = e (ρ g.val x)) :
    ∃ s : H, ∃ d : K, d ≠ 1 ∧ R s = d • (1 : End K V) := by
  obtain ⟨s,d,hd,he⟩ := integral_scalar stable index hH
  have hn : algebraMap ℚ_[2] K d ≠ 1 := by
    rw [← map_one (algebraMap ℚ_[2] K)]
    exact (algebraMap ℚ_[2] K).injective.ne hd
  refine ⟨s,_,hn,LinearMap.ext_on_range spans ?_⟩
  intro x
  rw [action,he,scale,LinearMap.smul_apply,one_apply_eq_self]
end OddZeta.V3.Symplectic

#lint+ docBlameThm
