module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionDynamics
public import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Abel

/-! # Power sequences in the two relative layers · v3.0.0

At the fixed point v of the affine Frobenius the first displacement
is v minus its linear image. Subtracting the pairing against v from
the second reading leaves a geometric sum in the Tate multiplier.
This constructs the sign on the punctured rows themselves.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module
open Frobenius (Scale Signed Path Homogeneous band)

variable {Γ K X Z : Type} [Group Γ] [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z] {W : Scale K}

namespace Frobenius

/-- The sum of powers of a positive-sign eigenvalue evaluates to
zero. The unipotent case is included as a generalized eigenvector. -/
theorem Signed.partial {t : K} (ht : t ∈ band W 1) :
    Signed W (fun n => ∑ i ∈ Finset.range n, t^i) 0 := by
  by_cases h : t = 1
  · subst t
    have hw : (fun n : ℕ => (n : K)) ∈ waves (1 : K) := by
      apply of_delta
      have he : delta 1 (fun n => (n : K)) = (fun _ => (1 : K)) := by
        funext n
        change ((n+1 : ℕ) : K) - 1*n = 1
        simp
      rw [he]
      refine mem_waves.mpr ⟨1,?_⟩
      rw [pow_one]
      funext n
      change (1 : K) - 1*1 = 0
      simp
    simpa using Signed.wave ht hw
  have he : (fun n => ∑ i ∈ Finset.range n, t^i) =
      ((fun n : ℕ => t^n) + (fun _ => (-1 : K))) * (fun _ => (t-1)⁻¹) := by
    funext n
    rw [geom_sum_eq h,div_eq_mul_inv,sub_eq_add_neg]
    rfl
  rw [he]
  simpa only [add_neg_cancel,zero_mul] using
    ((Signed.geometric ht).add (Signed.const (-1 : K))).mul (Signed.const (t-1)⁻¹)

end Frobenius

namespace Dynamics

variable {ρ : Γ →* End K X} {τ : Γ →* Kˣ} {x : Γ → X} {z : Γ → Z}
    {B : X →ₗ[K] X →ₗ[K] Z} (D : Dynamics ρ τ x z B) {γ : Γ} {v : X}

include D

/-- Powers of a centered affine action. -/
theorem first_pow (h : centered ρ x v γ = 0) (n : ℕ) :
    x (γ^n) = v - ((ρ γ)^n) v := by
  have hv : x γ = v-ρ γ v := eq_sub_of_add_eq (sub_eq_zero.mp h)
  induction n with
  | zero => rw [pow_zero,pow_zero,D.first_one,one_apply_eq_self,sub_self]
  | succ n ih =>
    rw [pow_succ,D.first,ih,hv,map_pow,map_sub,pow_succ,mul_apply_eq_comp]
    abel

/-- The central displacement with the linear correction removed. -/
theorem second_pow (h : centered ρ x v γ = 0) (n : ℕ) :
    z (γ^n) - B v (x (γ^n)) =
      (∑ i ∈ Finset.range n, (τ γ : K)^i) • (z γ - B v (x γ)) := by
  induction n with
  | zero => simp [D.first_one,D.second_one]
  | succ n ih =>
    have hc : B (x (γ^n)) (ρ (γ^n) (x γ)) =
        B v (ρ (γ^n) (x γ)) - (τ (γ^n) : K) • B v (x γ) := by
      rw [D.first_pow h,← map_pow,map_sub,LinearMap.sub_apply,D.sim]
    rw [pow_succ,D.second,D.first,hc,map_add,Finset.sum_range_succ,add_smul,← ih,
      smul_sub,map_pow τ,Units.val_pow_eq_pow_val]
    abel

variable [IsAlgClosed K] [FiniteDimensional K X]

/-- First relative trajectory read at the sign point. -/
theorem first_path (h : centered ρ x v γ = 0) (hr : Homogeneous W (ρ γ) (-1)) :
    Path W (fun n => x (γ^n)) (v+v) := by
  simp only [D.first_pow h]
  simpa only [neg_one_smul,sub_neg_eq_add] using
    (Path.const v).sub (Frobenius.trajectory hr v)

/-- Second relative trajectory read at the same sign point. -/
theorem second_path (h : centered ρ x v γ = 0) (hr : Homogeneous W (ρ γ) (-1))
    (ht : (τ γ : K) ∈ band W 1) :
    Path W (fun n => z (γ^n)) (B v (v+v)) := by
  have hp := (Path.term (Signed.partial ht) (z γ - B v (x γ))).add
    ((D.first_path h hr).map (B v))
  have he (n : ℕ) := eq_add_of_sub_eq (D.second_pow h n)
  simp only [zero_smul,zero_add,← he] at hp
  exact hp

end Dynamics
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
