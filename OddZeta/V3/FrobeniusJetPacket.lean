module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusJetNewton
public import Mathlib.Algebra.Polynomial.Roots

/-! # Exponential polynomial coordinates · v3.0.0

An eigenvalue is required to be a unit. Evaluating on all natural
inputs detects both the scalar polynomial and its first coefficient.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Frobenius

open Polynomial

variable {K : Type} [Field K]

open fwdDiff

/-- An exponential polynomial at a single nonzero eigenvalue. -/
def packet (a : Kˣ) (p : K[X]) (n : ℕ) : K := (a:K)^n * p.eval (n : K)

/-- The scalar polynomial is additive in a fixed packet. -/
theorem packet_add (a : Kˣ) (p q : K[X]) :
    packet a (p + q) = packet a p + packet a q := by
  funext n
  simp only [packet,eval_add,mul_add,Pi.add_apply]

/-- The zero polynomial gives the zero packet. -/
theorem packet_zero (a : Kˣ) : packet a 0 = 0 := by
  funext n
  simp only [packet,eval_zero,mul_zero,Pi.zero_apply]

/-- The polynomial and geometric factors each multiply separately. -/
theorem packet_mul (a b : Kˣ) (p q : K[X]) :
    packet (a*b) (p*q) = packet a p * packet b q := by
  funext n
  simp only [packet,eval_mul,Units.val_mul,mul_pow,Pi.mul_apply]
  exact mul_mul_mul_comm ..

/-- Restriction to the natural numbers commutes with forward differences. -/
theorem difference_nat (f : K → K) (k n : ℕ) :
    (Δ_[1]^[k] (fun j : ℕ => f j)) n = (Δ_[1]^[k] f) (n : K) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have hs := ih (n+1)
    rw [Nat.cast_succ] at hs
    exact congrArg₂ (· - ·) hs (ih n)

/-- Every exponential polynomial belongs to the indicated generalized
eigenspace of the shift on all sequences. -/
theorem packet_wave (a : Kˣ) (p : K[X]) : packet a p ∈ waves (a:K) := by
  refine mem_waves.mpr ⟨p.natDegree + 1,?_⟩
  funext n
  unfold packet
  rw [weighted_delta,difference_nat p.eval,p.fwdDiff_iter_degree_add_one_eq_zero,Pi.zero_apply,mul_zero,Pi.zero_apply]

variable [CharZero K]

/-- Conversely, every generalized wave with a nonzero eigenvalue
has a single exponential polynomial description. -/
theorem wave_packet {a : Kˣ} {x : ℕ → K} (h : x ∈ waves (a:K)) :
    ∃ p : K[X], x = packet a p := by
  let f (j : ℕ) := ((a:K)^j)⁻¹ * x j
  have he : x = fun j => (a:K)^j * f j := by
    funext j
    exact (mul_inv_cancel_left₀ (pow_ne_zero j a.ne_zero) _).symm
  obtain ⟨m,hm⟩ := mem_waves.mp h
  rw [he] at hm
  have hf : Δ_[1]^[m] f = 0 := by
    funext n
    have hi := congrFun hm n
    rw [weighted_delta,Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ a.ne_zero)
  obtain ⟨p,hp⟩ := interpolate hf
  exact ⟨p,he.trans (funext fun j => congrArg _ (hp j))⟩

/-- Distinct scalar polynomials give distinct packets. -/
theorem packet_eq_zero {a : Kˣ} {p : K[X]} (h : packet a p = 0) : p = 0 := by
  apply p.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
  rintro _ ⟨n,rfl⟩
  exact (mul_eq_zero.mp (congrFun h n)).resolve_left (pow_ne_zero _ a.ne_zero)

end Frobenius

end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
