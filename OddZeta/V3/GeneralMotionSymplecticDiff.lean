module

import Batteries.Tactic.Lint
public import OddZeta.V3.CompactIntegrate

/-! # Translated first derivatives for regular tests · v3.0.0

The group is tested in its original coefficient algebra. The first
coefficient on left translates is regular in the translated point.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Polynomial
open GeneralMotion (Regular PolynomialMap)
open Compact (Tangent first_coeff)

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

open scoped Classical

/-- First coefficient on the line from the identity acting on the left.
The definition off regular functions will never be needed. -/
def diff (v : A) (f : A → K) (x : A) : K :=
  if h : Regular f then ((Compact.restrict v h).choose x).coeff 1 else 0

namespace diff

variable {f g : A → K} (v : A)

/-- The derivative is again regular. -/
theorem regular (hf : Regular f) : Regular (diff v f) := by
  unfold diff
  simp only [dite_eq_left hf]
  exact (Compact.restrict v hf).choose_spec.2

/-- The derivative is the first coefficient of a polynomial restriction. -/
theorem restriction (hf : Regular f) (x : A) :
    ∃ p : K[X], (∀ t, p.eval t = f ((1+t • v)*x)) ∧ diff v f x = p.coeff 1 :=
  ⟨_,(Compact.restrict v hf).choose_spec.1 x,by rw [diff,dite_eq_left hf]⟩

variable [CharZero K]

/-- Any polynomial with the same restrictions computes this derivative. -/
theorem compute (hf : Regular f) (x : A) (p : K[X])
    (hp : ∀ t, p.eval t = f ((1+t • v)*x)) : diff v f x = p.coeff 1 := by
  obtain ⟨q,hq,h⟩ := restriction v hf x
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have he : q = p := Polynomial.funext (fun t => (hq t).trans (hp t).symm)
  rw [h,he]

/-- Constants have zero derivative. -/
theorem const (c : K) : diff v (fun _ => c) = (fun _ => 0) := by
  funext x
  rw [compute v (.const c) x (C c) (fun _ => eval_C),coeff_C_succ]

/-- Linear coordinates read the infinitesimal left action. -/
theorem linear (l : A →ₗ[K] K) :
    diff v (fun x => l x) = (fun x => l (v*x)) := by
  funext x
  rw [compute v (.linear l) x (C (l x) + X*C (l (v*x))),
    coeff_add,coeff_C_succ,coeff_mul_C,coeff_X_one,one_mul,zero_add]
  intro t
  simp only [eval_add,eval_mul,eval_X,eval_C,add_mul,one_mul,smul_mul_assoc,
    map_add,map_smul,smul_eq_mul]

/-- Derivatives are additive on regular tests. -/
theorem add (hf : Regular f) (hg : Regular g) :
    diff v (fun x => f x + g x) = (fun x => diff v f x + diff v g x) := by
  funext x
  obtain ⟨p,hp,ep⟩ := restriction v hf x
  obtain ⟨q,hq,eq⟩ := restriction v hg x
  rw [compute v (hf.add hg) x (p+q),coeff_add,ep,eq]
  exact fun t => by rw [eval_add,hp,hq]

/-- Leibniz rule on arbitrary regular tests. -/
theorem mul (hf : Regular f) (hg : Regular g) :
    diff v (fun x => f x * g x) = (fun x => diff v f x * g x + f x * diff v g x) := by
  funext x
  obtain ⟨p,hp,ep⟩ := restriction v hf x
  obtain ⟨q,hq,eq⟩ := restriction v hg x
  rw [compute v (hf.mul hg) x (p*q),ep,eq]
  · simp only [first_coeff,derivative_mul,eval_add,eval_mul,hp,hq,zero_smul,add_zero,one_mul]
  · exact fun t => by rw [eval_mul,hp,hq]

end diff
end OddZeta.V3.Symplectic

#lint+ docBlameThm
