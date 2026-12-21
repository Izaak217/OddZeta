module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticImageSpan
import Mathlib.Tactic.Ring

/-! # Linearization of old symplectic similitudes · v3.0.0

Eliminate the multiplier by cross multiplication on actual elements.
One linear coordinate then controls the entire infinitesimal multiplier,
even if no independent multiplier coordinate was stored.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]
    {σ : G →* A}

open Polynomial

variable {W : Type} [AddCommGroup W] [Module K W]

namespace Sim

/-- First variation of a pairing on two fixed vectors. -/
def variation (B : Form K W) (x y : W) : End K W →ₗ[K] K where
  toFun Z := B.ψ (Z x) y + B.ψ x (Z y)
  map_add' R S := by
    simp only [LinearMap.add_apply,map_add]
    ring
  map_smul' c R := by
    simp only [LinearMap.smul_apply,map_smul,RingHom.id_apply,smul_add]

/-- Polynomial restriction of the transformed pairing to a line. -/
def curve (B : Form K W) (x y : W) (Z : End K W) : K[X] :=
  C (B.ψ x y) + X*C (variation B x y Z) + X^2*C (B.ψ (Z x) (Z y))

/-- The restriction evaluates to the pairing on the transformed vectors. -/
theorem curve_eval (B : Form K W) (x y : W) (Z : End K W) (t : K) :
    (curve B x y Z).eval t = B.ψ ((1 + t • Z : End K W) x) ((1 + t • Z : End K W) y) := by
  simp only [curve,variation,LinearMap.coe_mk,AddHom.coe_mk,eval_add,eval_C,eval_mul,
    eval_X,eval_pow,LinearMap.add_apply,one_apply_eq_self,LinearMap.smul_apply,
    map_add,map_smul,smul_eq_mul]
  ring

/-- The variation is precisely the first coefficient. -/
theorem curve_coeff (B : Form K W) (x y : W) (Z : End K W) :
    (curve B x y Z).coeff 1 = variation B x y Z := by
  simp only [curve,coeff_add,coeff_C_succ,coeff_mul_C,coeff_X_one,coeff_X_pow]
  simp

variable [FiniteDimensional K W]

/-- The pairing of two image vectors is regular in the operator. -/
theorem regular (B : Form K W) (x y : W) :
    Regular (fun M : End K W => B.ψ (M x) (M y)) := by
  let L (z : W) := (LinearMap.id (R := K) (M := End K W)).flip z
  have hp : PolynomialMap K (fun M : End K W => B.ψ (M x) (M y)) :=
    (PolynomialMap.linear (L x)).pair (PolynomialMap.linear (L y)) B.ψ
  exact hp LinearMap.id

/-- If a tangent changes no multiplier at one nonzero pairing,
it is infinitesimally symplectic at all pairs. -/
theorem infinitesimal {B : Form K W} {r : G →* End K W}
    (sim : ∀ g, ∃ c : K, ∀ x y, B.ψ (r g x) (r g y) = c * B.ψ x y)
    {Z : End K W} (h : Tangent K r Z) {u v : W} (hn : B.ψ u v ≠ 0)
    (hz : variation B u v Z = 0) : Compact.Infinitesimal B Z := by
  intro x y
  have hf := ((regular B x y).mul (.const (B.ψ u v))).add
    ((regular B u v).mul (.const (-B.ψ x y)))
  have he := h _ hf (fun g => by
    obtain ⟨c,hc⟩ := sim g
    simp only [hc]
    ring)
    (curve B x y Z * C (B.ψ u v) + curve B u v Z * C (-B.ψ x y))
    (fun t => by simp only [eval_add,eval_mul,eval_C,curve_eval])
  rw [coeff_add,coeff_mul_C,coeff_mul_C,curve_coeff,curve_coeff,hz,zero_mul,add_zero] at he
  have hh : B.ψ (Z x) y + B.ψ x (Z y) = 0 := (mul_eq_zero.mp he).resolve_right hn
  rw [B.skew (Z x) y,neg_add_eq_zero] at hh
  exact hh.symm

end Sim
end OddZeta.V3.Symplectic

#lint+ docBlameThm
