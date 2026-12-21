module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusJetTrajectory

/-! # Initial velocities of finite-dimensional trajectories · v3.0.0

The derivative after removal of geometric factors is a single vector
for all linear coordinates. Product representations preserve velocities.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Frobenius

open Polynomial

variable {K : Type} [Field K]

open Module

variable {U V : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- The first coefficient of every linear coordinate is evaluation
at the same prescribed vector. -/
def Speed (K : Type) [Field K] [Module K U] (x : ℕ → U) (v : U) : Prop :=
  ∀ f : U →ₗ[K] K, ∃ p : K[X], Jet (fun n => f (x n)) p ∧ p.coeff 1 = f v

/-- For finite-dimensional targets, scalar polynomial readings supply
a common initial velocity. -/
theorem of_coords [FiniteDimensional K U] {x : ℕ → U}
    (h : ∀ f : U →ₗ[K] K, ∃ p : K[X], Jet (fun n => f (x n)) p) :
    ∃ v : U, Speed K x v := by
  let b := finBasis K U
  choose p hp using fun i => h (b.coord i)
  refine ⟨∑ i, (p i).coeff 1 • b i,fun f => ?_⟩
  have he : (fun n => f (x n)) =
      ∑ i, (fun n => b.coord i (x n)) * (fun _ => f (b i)) := by
    funext n
    have e : ∑ i, b.coord i (x n) • b i = x n := b.sum_repr (x n)
    have t := congrArg f e
    simp only [map_sum,map_smul,smul_eq_mul] at t
    rw [Finset.sum_apply]
    exact t.symm
  rw [he]
  refine ⟨∑ i, p i * C (f (b i)),Jet.sum _ (fun i _ => (hp i).mul (.const _)),?_⟩
  simp only [finsetSum_coeff,coeff_mul_C,map_sum,map_smul,smul_eq_mul]

/-- Product trajectories admit the pair of initial velocities. -/
theorem Speed.prod {x : ℕ → U} {y : ℕ → V} {v : U} {w : V}
    (hx : Speed K x v) (hy : Speed K y w) :
    Speed K (fun n => (x n,y n)) (v,w) := by
  intro f
  obtain ⟨p,hp,ep⟩ := hx (f.comp (LinearMap.inl K U V))
  obtain ⟨q,hq,eq⟩ := hy (f.comp (LinearMap.inr K U V))
  have he (u : U) (z : V) : f (u,z) = f (u,0) + f (0,z) := by
    rw [← map_add]
    simp
  refine ⟨p+q,?_,?_⟩
  · have h := hp.add hq
    simp only [LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply] at h
    simp only [he (x _) (y _)]
    exact h
  · rw [coeff_add,ep,eq]
    exact (he v w).symm

/-- Affine-linear trajectories have their evident velocity. -/
theorem Speed.line (x v : U) : Speed K (fun n : ℕ => x + (n:K) • v) v := by
  intro f
  let p := C (f x) + X * C (f v)
  refine ⟨p,?_,?_⟩
  · simpa only [p,eval_add,eval_mul,eval_X,eval_C,map_add,map_smul,smul_eq_mul]
      using Jet.eval p
  · simp only [p,coeff_add,coeff_C_succ,coeff_mul_C,coeff_X_one,one_mul,zero_add]

end Frobenius

end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
