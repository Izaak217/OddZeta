module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionRotation
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Integral rotation orbits of primitive points · v3.0.0

Take a primitive quotient modulo torsion, with scalar action by E.
If the projected endpoints are independent over E, then the first
n rotations of every endpoint are independent over the integers
whenever n embeddings separate the rotation eigenvalues. This tests
point independence only in the quotient, prior to Kummer theory.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Finset
open Elliptic (rationalPoints)

variable {Γ R J E U K : Type} [Group Γ] [Fintype R] {T : TateModule Γ R}
    [Field E] [AddCommGroup U] [Module E U] [Field K] [CharZero K] {n : ℕ}

namespace Rotation

variable (D : Rotation T) (f : rationalPoints T.τ →+ U) (ω : E)
    (hf : ∀ p, f (D.rational p) = ω • f p)

include hf in
/-- The power action on projected points. -/
theorem image_iterate (k : ℕ) (p : rationalPoints T.τ) :
    f ((D.rational^[k]) p) = ω ^ k • f p := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', hf, ih, ← mul_smul, pow_succ']

include hf in
/-- Independent projected endpoints supply integral independence
of the entire list of their rotation translates of orders below n. -/
theorem orbit_independent [Fintype J] {p : J → rationalPoints T.τ}
    (hp : LinearIndependent E (fun j => f (p j)))
    (σ : Fin n → E →+* K) (hσ : Function.Injective (fun i => σ i ω)) :
    LinearIndependent ℤ (D.points n p) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hs : ∑ j, (∑ k : Fin n, (c (j,k) : E) * ω ^ k.val) • f (p j) = 0 := by
    have he := congrArg f hc
    simp only [map_sum, map_zsmul, map_zero, Fintype.sum_prod_type, points,
      D.image_iterate f ω hf] at he
    simpa only [sum_smul, mul_smul, Int.cast_smul_eq_zsmul] using he
  rintro ⟨j,k⟩
  have hj := Fintype.linearIndependent_iff.mp hp _ hs j
  have hz : (fun i : Fin n => (c (j,i) : K)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hσ
    intro i
    simpa only [map_sum, map_mul, map_pow, map_intCast, map_zero] using congrArg (σ i) hj
  have hh : (c (j,k) : K) = 0 := congrFun hz k
  exact Int.cast_eq_zero.mp hh

end Rotation
end OddZeta.V3.Beta

#lint+ docBlameThm
