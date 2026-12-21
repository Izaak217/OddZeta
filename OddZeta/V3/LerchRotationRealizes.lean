module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRotationLevels
public import OddZeta.V3.LerchPrimitiveTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The induced maps on logarithmic brackets · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Rotation

open Finset
open scoped Classical

open ZMod Ordinary


open Primitive

variable {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}
    {g : Gamma} {L : V →ₗ[ℂ] V} {N : ℕ} [NeZero N]

/-- A linear action on logarithmic classes comes from the specified algebraic embedding. -/
def Realizes (D : Places V P) (g : Gamma) (L : V →ₗ[ℂ] V) : Prop :=
  ∀ x : AlgNumbers, x ≠ 0 → L (D.v (x : ℂ)) = D.v (g x : ℂ)

/-- Such a map exists on the scalar-extended bracket space. -/
theorem realizes (U : Universal D.v) (g : Gamma) : ∃ L, Realizes D g L := by
  apply U (fun x ↦ D.v (g x : ℂ))
  intro x y hx hy
  rw [map_mul]
  exact D.bracket (g x).property (g y).property
    (fun h ↦ (map_ne_zero g).mpr hx (Subtype.ext h))
    (fun h ↦ (map_ne_zero g).mpr hy (Subtype.ext h))

/-- Every conjugate of the reciprocal square root has one of the two signs. -/
theorem radical_sign (g : Gamma) (x : AlgNumbers) (p : ℕ) (h : x ^ 2 = (p : AlgNumbers)⁻¹) :
    g x = x ∨ g x = -x :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,h,map_inv₀,map_natCast])

/-- The square root is in the abelian part, including for the dyadic prime. -/
theorem abelian_radical (p : ℕ) : Abelian (rad p 2) := by
  intro σ τ
  let x := (τ * σ)⁻¹ (rad p 2)
  have h : x ^ 2 = (p : AlgNumbers)⁻¹ := by
    unfold x
    rw [← map_pow,show rad p 2 ^ 2 = (p : AlgNumbers)⁻¹ from Subtype.ext (radial_pow _ _),
      map_inv₀,map_natCast]
  have ht : (σ * τ) x = (τ * σ) x := by
    rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply]
    rcases radical_sign σ x p h with h₁ | h₁ <;>
      rcases radical_sign τ x p h with h₂ | h₂ <;> simp only [h₁,h₂,map_neg]
  rw [AlgEquiv.mul_apply]
  change (σ * τ) x = _
  rw [ht]
  exact (τ * σ).apply_symm_apply _

/-- Every endpoint argument is fixed before taking logarithmic classes. -/
theorem fixed_endpoint (hg : FixAbelian g) {x : ℂ} (hx : EndpointArgument x) :
    ∃ y : AlgNumbers, y ≠ 0 ∧ (y : ℂ) = 1 - x ∧ g y = y := by
  have h₀ : 1 - x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx.norm_lt.ne (by rw [← h,norm_one]))
  obtain ⟨p,_,η,⟨n,hn,he⟩,rfl⟩ := hx
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨j,rfl,-⟩ := phase_unique he
  refine ⟨1 - rad p 2 * ph j, fun h ↦ h₀ (congrArg Subtype.val h),rfl,?_⟩
  rw [map_sub,map_one,map_mul,hg _ (abelian_radical _),hg _ (abelian_root (ph_pow _))]

/-- A linear realization of this action fixes each endpoint class. -/
theorem Realizes.endpoint (h : Realizes D g L) (hg : FixAbelian g)
    {x : ℂ} (hx : EndpointArgument x) : L (D.v (1 - x)) = D.v (1 - x) := by
  obtain ⟨y,hy,he,hg'⟩ := fixed_endpoint hg hx
  rw [← he,h _ hy,hg']

/-- It also fixes the rational prime directions. -/
theorem Realizes.prime (h : Realizes D g L) (q : Nat.Primes) :
    L (D.v (q.val : ℂ)) = D.v (q.val : ℂ) := by
  have he := h (q.val : AlgNumbers) (Nat.cast_ne_zero.mpr q.property.ne_zero)
  rw [map_natCast] at he
  exact he

end OddZeta.V3.Lerch.Rotation
end

#lint+ docBlameThm
