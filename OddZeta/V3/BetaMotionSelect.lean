module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionField
public import OddZeta.V3.BetaMotionFree
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Isolation of a primitive Kummer component · v3.0.0

Interpolate the idempotent of one embedding as an explicit finite
linear combination of rotations. Applying this combination to all
the geometric division lifts turns a coboundary on the chosen line
into a coboundary in the entire Tate module. The resulting point
relation has already been ruled out integrally.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Finset
open TateModule (embed)
open Elliptic (rationalPoints)

variable {Γ E U J K : Type} [Field K] {n : ℕ}

/-- Interpolation in the rotation basis, giving exactly one eigenline. -/
theorem select {η : Fin n → K} (hη : Function.Injective η) (i : Fin n) :
    ∃ c : Fin n → K, ∀ r : Fin n, ∑ k, c k * η r ^ k.val = if r = i then 1 else 0 := by
  let F : Module.End K (Fin n → K) :=
    { toFun := fun c r => ∑ k, c k * η r ^ k.val
      map_add' := by intro v w; funext r; simp [add_mul,sum_add_distrib]
      map_smul' := by intro a v; funext r; simp [mul_assoc,mul_sum] }
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    exact Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hη
      (fun r => congrFun (LinearMap.mem_ker.mp hv) r)
  obtain ⟨c,hc⟩ := LinearMap.injective_iff_surjective.mp hi
    (fun r => if r = i then 1 else 0)
  exact ⟨c,fun r => congrFun hc r⟩

variable [Group Γ] [Algebra ℚ_[2] K] {T : TateModule Γ (Fin n)}

/-- The rotation eigenbasis of a primitive factor over the splitting field. -/
structure Eigenbasis (D : Rotation T) (η : Fin n → K) where
  /-- The change of basis from integral Tate coordinates. -/
  e : (Fin n → K) ≃ₗ[K] (Fin n → K)
  /-- Rotation on marked lattice vectors. -/
  rotate : ∀ v i, e (embed K (D.lattice v)) i = η i * e (embed K v) i
  /-- Galois characters on the eigenlines. -/
  χ : Fin n → Γ →* Kˣ
  /-- The action in this same basis. -/
  action : ∀ g v i, e (T.act K g v) i = χ i g * e v i

namespace Eigenbasis

variable {D : Rotation T} {η : Fin n → K} (B : Eigenbasis D η)

/-- The rotated division readings carry the expected scalar powers. -/
theorem iterate (k : ℕ) (v : Fin n → ℤ_[2]) (i : Fin n) :
    B.e (embed K ((D.lattice^[k]) v)) i = η i ^ k * B.e (embed K v) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', B.rotate, ih, ← mul_assoc, pow_succ']

/-- One coordinate of a weighted sum of all the rotated lifts. -/
theorem read [Fintype J] (z : Γ → J → Fin n → ℤ_[2])
    (g : Γ) (b : J → K) (c : Fin n → K) (r : Fin n) :
    B.e (∑ v : J × Fin n, (b v.1 * c v.2) • embed K (D.translations n z g v)) r =
      (∑ k, c k * η r ^ k.val) * ∑ j, b j * B.e (embed K (z g j)) r := by
  let L := (LinearMap.proj r : (Fin n → K) →ₗ[K] K).comp B.e.toLinearMap
  change L _ = _
  simp only [map_sum, map_smul]
  simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.proj_apply, smul_eq_mul, Fintype.sum_prod_type, Rotation.translations, B.iterate]
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  ac_rfl

/-- Pull a coboundary on one eigenline back to the full rotation family. -/
theorem projected [Fintype J] (hη : Function.Injective η)
    {p : J → rationalPoints T.τ} {z : Γ → J → Fin n → ℤ_[2]}
    (hz : T.Lifts p z) (hp : LinearIndependent ℤ (D.points n p))
    (i : Fin n) (b : J → K) (u : K)
    (h : ∀ g, ∑ j, b j * B.e (embed K (z g j)) i = ((B.χ i g : K)-1)*u) : b = 0 := by
  obtain ⟨c,hc⟩ := select hη i
  have hn : c ≠ 0 := by
    intro he
    simpa [he] using hc i
  let v : Fin n → K := fun r => if r = i then u else 0
  have he : (fun w : J × Fin n => b w.1 * c w.2) = 0 := by
    apply T.independent_over (D.orbit_lifts hz n) hp _ (B.e.symm v)
    intro g
    apply B.e.injective
    funext r
    rw [B.read, hc, map_sub, Pi.sub_apply, B.action, B.e.apply_symm_apply]
    by_cases hr : r = i
    · subst r
      simp [h,v,sub_mul]
    · simp [v,hr]
  funext j
  change b j = 0
  by_contra hj
  apply hn
  funext k
  exact (mul_eq_zero.mp (show b j * c k = 0 from congrFun he (j,k))).resolve_left hj

end Eigenbasis
end OddZeta.V3.Beta

#lint+ docBlameThm
