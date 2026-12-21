module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusJetSpeed
public import OddZeta.V3.FrobeniusJetUnique
public import OddZeta.V3.CompactIntegrate

/-! # Transporting initial velocities through polynomial identities · v3.0.0

First coefficients agree with the ordinary directional derivative.
This converts powers of actual elements into joint tangent vectors.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Frobenius

open Polynomial

variable {K : Type} [Field K]

open Compact (Tangent first_coeff)

variable {A G : Type} [Ring A] [Algebra K A] [Group G]

/-- A polynomial reading and an affine restriction have the same
constant and first coefficients, for every regular function. -/
theorem Speed.compare {x : ℕ → A} {v : A}
    (hv : Speed K x v) (hx : x 0 = 1) {f : A → K} (hf : Regular f) :
    ∃ p q : K[X], Jet (fun n => f (x n)) p ∧ (∀ t : K, q.eval t = f (1+t • v)) ∧
      p.eval 0 = q.eval 0 ∧ p.coeff 1 = q.coeff 1 := by
  induction hf with
  | const c => exact ⟨C c,C c,.const _,fun _ => eval_C,rfl,rfl⟩
  | linear l =>
    obtain ⟨p,hp,he⟩ := hv l
    refine ⟨p,C (l 1) + X * C (l v),hp,?_,?_,?_⟩
    · intro t
      simp only [eval_add,eval_mul,eval_C,eval_X,map_add,map_smul,smul_eq_mul]
    · rw [hp.at_zero,hx,eval_add,eval_mul,eval_C,eval_X,zero_mul,add_zero]
    · rw [he,coeff_add,coeff_C_succ,coeff_mul_C,coeff_X_one,one_mul,zero_add]
  | add _ _ ih ik =>
    obtain ⟨p,q,hp,hq,he,hc⟩ := ih
    obtain ⟨r,s,hr,hs,hi,hd⟩ := ik
    refine ⟨p+r,q+s,hp.add hr,fun t => ?_,?_,?_⟩
    · rw [eval_add,hq,hs]
    · rw [eval_add,he,hi,eval_add]
    · rw [coeff_add,hc,hd,coeff_add]
  | mul _ _ ih ik =>
    obtain ⟨p,q,hp,hq,he,hc⟩ := ih
    obtain ⟨r,s,hr,hs,hi,hd⟩ := ik
    refine ⟨p*r,q*s,hp.mul hr,fun t => ?_,?_,?_⟩
    · rw [eval_mul,hq,hs]
    · rw [eval_mul,he,hi,eval_mul]
    · simp only [first_coeff] at hc hd
      simp only [first_coeff,derivative_mul,eval_add,eval_mul,he,hi,hc,hd]

/-- Taking the first coefficient after removing geometric factors
gives a tangent to the polynomial closure of the actual group. -/
theorem Speed.tangent [CharZero K] {r : G →* A} {s : G} {v : A}
    (hv : Speed K (fun n : ℕ => r (s^n)) v) : Tangent K r v := by
  intro f hf hz q hq
  obtain ⟨p,u,hp,hu,_,he⟩ := hv.compare (by rw [pow_zero,map_one]) hf
  have hz' := hp.zero (fun n => hz _)
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have : q = u := Polynomial.funext (fun t => (hq t).trans (hu t).symm)
  rw [this,← he,hz',coeff_zero]

/-- Pull a square-zero displacement in one projection back to the
joint tangent. No assertion on the old component is made at this stage. -/
theorem joint_tangent [IsAlgClosed K] [CharZero K] [FiniteDimensional K A]
    {B : Type} [Ring B] [Algebra K B] (σ : G →* A) (ρ : G →* B)
    (s : G) {v : B} (hs : ρ s = 1+v) (nil : v*v = 0) :
    ∃ a : A, Tangent K (σ.prod ρ) (a,v) := by
  obtain ⟨a,ha⟩ := of_coords (powers_jet (K := K) σ s)
  have he : (fun n : ℕ => ρ (s^n)) = (fun n : ℕ => 1+(n:K) • v) := by
    funext n
    induction n with
    | zero => rw [pow_zero,map_one,Nat.cast_zero,zero_smul,add_zero]
    | succ n ih =>
      rw [pow_succ,map_mul,ih,hs,Nat.cast_succ,← Compact.law nil,one_smul]
  have hb : Speed K (fun n : ℕ => ρ (s^n)) v := by
    rw [he]
    exact Speed.line _ _
  exact ⟨a,Speed.tangent (s := s) (ha.prod hb)⟩

end Frobenius

end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
