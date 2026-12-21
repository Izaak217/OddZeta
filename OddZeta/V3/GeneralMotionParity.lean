module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionTrajectory

/-! # The sign point on the complete joint orbit · v3.0.0

The Frobenius sign keeps every original coefficient. At each right
translate, the same left action is obtained by specializing the
powers of a single group element. The central component is computed
by the geometric sum, including in the nonsemisimple case.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module
open Frobenius (Scale Signed Path Homogeneous band)

variable {Γ K A X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]
    {ρ : Γ →* End K X} {τ : Γ →* Kˣ} {x : Γ → X} {z : Γ → Z}
    {B : X →ₗ[K] X →ₗ[K] Z} {σ : Γ →* A} {W : Scale K}
    {γ : Γ} {s : A} {v : X}

/-- The parity substitution including the two relative components. -/
def signStep (s : A) (v : X) (B : X →ₗ[K] X →ₗ[K] Z) : Step K A X Z :=
  ⟨s,-1,1,v+v,B v (v+v)⟩

omit [Algebra K A] [Ring A] in
/-- The sign acts as an isometry of the pairing. -/
theorem sign_sim (s : A) (v : X) (B : X →ₗ[K] X →ₗ[K] Z) :
    (signStep s v B).Sim B := by
  intro a b
  simp [signStep]

namespace Dynamics

variable (D : Dynamics ρ τ x z B) [CharZero K] [IsAlgClosed K] [FiniteDimensional K X]

include D

/-- The affine sign point acts on the entire orbit, central lifts included. -/
theorem parity_allowed (h : centered ρ x v γ = 0)
    (hr : Homogeneous W (ρ γ) (-1)) (ht : (τ γ : K) ∈ band W 1)
    (old : Path W (fun n => (σ γ)^n) s) :
    Allowed K (orbit σ x z) ((signStep s v B).act B) := by
  intro f hf hz g
  have ha := old.pair (Path.const (σ g)) (LinearMap.mul K A)
  have hy := Frobenius.trajectory hr (x g)
  have hx := D.first_path h hr
  have hw := Path.term (Signed.geometric ht) (z g)
  have hc := ((D.second_path h hr ht).add hw).add (hx.pair hy B)
  have hp := ha.prod ((hx.add hy).prod hc)
  rw [neg_one_smul,one_smul] at hp
  have he (n : ℕ) := hz (γ^n*g)
  simp only [orbit,map_mul σ,D.first _ g,D.second,map_pow,Units.val_pow_eq_pow_val] at he
  simp only [Step.act,signStep,orbit,one_smul,LinearMap.neg_apply,one_apply_eq_self]
  exact Frobenius.parity hp hf he

end Dynamics
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
