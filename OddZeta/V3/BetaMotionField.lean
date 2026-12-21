module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionTate
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Kummer independence after splitting the compact action · v3.0.0

A single rational functional on the field of coefficients detects
any putative nonzero coefficient. It commutes with the original
matrix entries and therefore descends the entire coboundary.
The coefficient field need not be finite over the dyadic field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Finset

namespace TateModule

variable {Γ R J : Type} [Group Γ] [Fintype R] (T : TateModule Γ R)
    (K : Type) [Field K] [Algebra ℚ_[2] K]

/-- The integral displacement in the extended coordinate space. -/
def embed (v : R → ℤ_[2]) : R → K :=
  fun i => algebraMap ℚ_[2] K (v i : ℚ_[2])

/-- The original rational action on the extended vector space. -/
def act (g : Γ) (v : R → K) (i : R) : K :=
  ∑ k, algebraMap ℚ_[2] K (T.mat g i k) * v k

variable {K} {p : J → Elliptic.rationalPoints T.τ} {z : Γ → J → R → ℤ_[2]}

/-- The arithmetic independence of marked points gives simultaneous
Kummer independence over every splitting field, modulo coboundaries. -/
theorem independent_over [Fintype J] (hz : T.Lifts p z) (hp : LinearIndependent ℤ p)
    (b : J → K) (v : R → K)
    (hv : ∀ g, ∑ j, b j • embed K (z g j) = T.act K g v - v) : b = 0 := by
  funext j
  change b j = 0
  by_contra hj
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_ne_zero ℚ_[2] hj
  have he : (fun j => ℓ (b j)) = 0 := by
    apply T.independent hz hp _ (fun i => ℓ (v i))
    intro g i
    have hl (r : ℚ_[2]) (a : K) : ℓ (algebraMap ℚ_[2] K r * a) = r * ℓ a := by
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    have hr (a : K) (r : ℚ_[2]) : ℓ (a * algebraMap ℚ_[2] K r) = ℓ a * r := by
      rw [mul_comm, hl, mul_comm]
    have h := congrArg ℓ (congrArg (LinearMap.proj i : (R → K) →ₗ[K] K) (hv g))
    simpa only [map_smul, LinearMap.proj_apply, smul_eq_mul, act, embed,
      map_sum, map_sub, hl, hr] using h
  exact hℓ (congrFun he j)

end TateModule
end OddZeta.V3.Beta

#lint+ docBlameThm
