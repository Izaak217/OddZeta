module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticRegular
public import OddZeta.V3.EllipticDerived
public import Mathlib.Algebra.Polynomial.Roots

/-! # Polynomial curves and derived subgroups · v3.0.0

We test simultaneous invertible matrices by functions polynomial on
every one-parameter curve whose entries and inverse entries are
polynomial. This includes every regular function of the entries alone.
Word substitutions preserve the tests, so we can iterate commutators
without requiring any topological density on the field of coefficients.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open Polynomial
open scoped commutatorElement

variable {Γ K I : Type} [Group Γ] [Field K]

/-- A polynomial function in one variable. -/
def ScalarCurve (f : K → K) : Prop := ∃ p : K[X], ∀ t, p.eval t = f t

namespace ScalarCurve

variable {f g : K → K}

/-- A constant scalar is polynomial. -/
theorem const (a : K) : ScalarCurve (fun _ => a) := ⟨C a, fun _ => eval_C⟩

/-- The identity parameter. -/
theorem param : ScalarCurve (fun t : K => t) := ⟨X, fun _ => eval_X⟩

/-- Sum of polynomial curves. -/
theorem add (hf : ScalarCurve f) (hg : ScalarCurve g) : ScalarCurve (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, fun t => by rw [eval_add, hp, hq]⟩

/-- Product of polynomial curves. -/
theorem mul (hf : ScalarCurve f) (hg : ScalarCurve g) : ScalarCurve (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, fun t => by rw [eval_mul, hp, hq]⟩

/-- Difference of polynomial curves. -/
theorem sub (hf : ScalarCurve f) (hg : ScalarCurve g) : ScalarCurve (fun t => f t - g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q, fun t => by rw [eval_sub, hp, hq]⟩

/-- Infinite arithmetic progressions detect polynomial identities. -/
theorem on_multiples [CharZero K] (hf : ScalarCurve f) {a : K} (ha : a ≠ 0)
    (hz : ∀ n : ℕ, f (n*a) = 0) (t : K) : f t = 0 := by
  obtain ⟨p,hp⟩ := hf
  have hi : Function.Injective (fun n : ℕ => (n : K)*a) := by
    intro m n h
    exact Nat.cast_injective (R := K) (mul_right_cancel₀ ha h)
  have he : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    exact (hp _).trans (hz n)
  rw [← hp, he, eval_zero]

end ScalarCurve

/-- Product of the linear groups on the marked two-dimensional spaces. -/
abbrev Frame (K I : Type) [Field K] := I → (V K ≃ₗ[K] V K)

/-- Polynomiality of the forward action on fixed vectors. -/
def Forward (A : K → Frame K I) : Prop :=
  ∀ i v, ScalarCurve (fun t => (A t i v).1) ∧ ScalarCurve (fun t => (A t i v).2)

/-- Both the action and its inverse depend polynomially on the parameter. -/
def MatrixCurve (A : K → Frame K I) : Prop :=
  Forward A ∧ Forward (fun t => (A t)⁻¹)

variable {A B : K → Frame K I}

/-- Products preserve polynomiality of the forward action. -/
theorem Forward.mul (ha : Forward A) (hb : Forward B) : Forward (fun t => A t * B t) := by
  intro i v
  have he (t : K) : (A t * B t) i v =
      ((B t i v).1 * (A t i (1,0)).1 + (B t i v).2 * (A t i (0,1)).1,
       (B t i v).1 * (A t i (1,0)).2 + (B t i v).2 * (A t i (0,1)).2) :=
    columns (A t i) (B t i v)
  simp only [he]
  exact ⟨((hb i v).1.mul (ha i (1,0)).1).add ((hb i v).2.mul (ha i (0,1)).1),
    ((hb i v).1.mul (ha i (1,0)).2).add ((hb i v).2.mul (ha i (0,1)).2)⟩

namespace MatrixCurve

/-- A fixed frame is a polynomial curve. -/
theorem const (a : Frame K I) : MatrixCurve (fun _ => a) :=
  ⟨fun _ _ => ⟨ScalarCurve.const _, ScalarCurve.const _⟩,
    fun _ _ => ⟨ScalarCurve.const _, ScalarCurve.const _⟩⟩

/-- Products of polynomial matrix curves. -/
theorem mul (ha : MatrixCurve A) (hb : MatrixCurve B) :
    MatrixCurve (fun t => A t * B t) := by
  refine ⟨ha.1.mul hb.1,?_⟩
  simp only [mul_inv_rev]
  exact hb.2.mul ha.2

/-- Inverses of polynomial matrix curves. -/
theorem inv (ha : MatrixCurve A) : MatrixCurve (fun t => (A t)⁻¹) := by
  refine ⟨ha.2,?_⟩
  simpa only [inv_inv] using ha.1

/-- Taking a commutator preserves polynomiality. -/
theorem comm (ha : MatrixCurve A) (hb : MatrixCurve B) :
    MatrixCurve (fun t => ⁅A t,B t⁆) :=
  ((ha.mul hb).mul ha.inv).mul hb.inv

end MatrixCurve

/-- A test remains polynomial on all marked matrix curves. -/
def Test (f : Frame K I → K) : Prop :=
  ∀ A, MatrixCurve A → ScalarCurve (fun t => f (A t))

/-- Every polynomial in the matrix entries is among the tests. -/
theorem Regular.test {f : (I → Mat K) → K} (hf : Regular f) :
    Test (fun a : Frame K I => f (fun i => point (a i))) := by
  intro A ha
  induction hf with
  | const a => exact ScalarCurve.const a
  | X i => exact (ha.1 i (1,0)).1
  | Y i => exact (ha.1 i (0,1)).1
  | Z i => exact (ha.1 i (1,0)).2
  | W i => exact (ha.1 i (0,1)).2
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

/-- The simultaneous linear image, as a group homomorphism. -/
def frame (ρ : Action Γ K I) : Γ →* Frame K I where
  toFun g i := ρ i g
  map_one' := funext fun i => (ρ i).map_one
  map_mul' g h := funext fun i => (ρ i).map_mul g h

/-- Every polynomial test vanishing on the indicated subgroup vanishes at this frame. -/
def Visible (ρ : Action Γ K I) (L : Subgroup Γ) (a : Frame K I) : Prop :=
  ∀ f : Frame K I → K, Test f → (∀ g ∈ L, f (frame ρ g) = 0) → f a = 0

namespace Visible

variable {ρ : Action Γ K I} {L : Subgroup Γ} {a b : Frame K I}

/-- An actual group element satisfies all required tests. -/
theorem image {g : Γ} (hg : g ∈ L) : Visible ρ L (frame ρ g) :=
  fun _ _ hz => hz _ hg

/-- The identity is always visible. -/
theorem one : Visible ρ L 1 := by
  rw [← map_one (frame ρ)]
  exact image L.one_mem

/-- Tests on a product can be applied one input at a time. -/
theorem mul (ha : Visible ρ L a) (hb : Visible ρ L b) : Visible ρ L (a*b) := by
  intro f hf hz
  apply ha (fun x => f (x*b)) (fun A hA => hf _ (hA.mul (MatrixCurve.const b)))
  intro g hg
  apply hb (fun y => f (frame ρ g * y))
    (fun B hB => hf _ ((MatrixCurve.const _).mul hB))
  intro h hh
  rw [← map_mul]
  exact hz _ (L.mul_mem hg hh)

/-- Commutators of visible elements pass one step into the derived subgroup. -/
theorem comm (ha : Visible ρ L a) (hb : Visible ρ L b) : Visible ρ ⁅L,L⁆ ⁅a,b⁆ := by
  intro f hf hz
  apply ha (fun x => f ⁅x,b⁆) (fun A hA => hf _ (hA.comm (MatrixCurve.const b)))
  intro g hg
  apply hb (fun y => f ⁅frame ρ g,y⁆)
    (fun B hB => hf _ ((MatrixCurve.const _).comm hB))
  intro h hh
  rw [← map_commutatorElement]
  exact hz _ (Subgroup.commutator_mem_commutator hg hh)

/-- Arithmetic powers fill a polynomial curve of frames. -/
theorem powers [CharZero K] (ha : MatrixCurve A) {g : Γ} (hg : g ∈ L)
    {r : K} (hr : r ≠ 0) (he : ∀ n : ℕ, frame ρ (g^n) = A (n*r)) (t : K) :
    Visible ρ L (A t) := by
  intro f hf hz
  apply (hf A ha).on_multiples hr _ t
  intro n
  rw [← he]
  exact hz _ (L.pow_mem hg n)

end Visible

end OddZeta.V3.Elliptic

#lint+ docBlameThm
