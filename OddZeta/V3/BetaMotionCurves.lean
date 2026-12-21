module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticCurves
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Algebra.Bilinear

/-! # Polynomial curves for the arithmetic image of the beta rows · v3.0.0

A vector curve is built from fixed vectors and polynomial scalar
functions. This works without choosing tensor bases on the old
coefficient space. In particular the tests are stable under the
translations and group products used below.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Elliptic (ScalarCurve)

/-- Vector-valued polynomial curves, expressed by sums and scalar multiplication. -/
inductive Curve (K : Type) [Field K] {X : Type} [AddCommGroup X] [Module K X] :
    (K → X) → Prop where
  /-- Constant curve. -/
  | const (x : X) : Curve K (fun _ => x)
  /-- Sum of polynomial curves. -/
  | add {f g : K → X} : Curve K f → Curve K g → Curve K (fun t => f t + g t)
  /-- A polynomial scalar times a polynomial curve. -/
  | smul {p : K → K} {f : K → X} : ScalarCurve p → Curve K f → Curve K (fun t => p t • f t)

variable {K X Y Z A : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z] [Ring A] [Algebra K A]

namespace Curve

/-- Finite sums are polynomial. -/
theorem sum {D : Type} (s : Finset D) {x : D → K → X} (h : ∀ i ∈ s, Curve K (x i)) :
    Curve K (fun t => ∑ i ∈ s, x i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (K := K) (0 : X))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Composition with a linear map. -/
theorem map {x : K → X} (hx : Curve K x) (L : X →ₗ[K] Y) :
    Curve K (fun t => L (x t)) := by
  induction hx with
  | const u => exact const _
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | smul hp _ ih => simp only [map_smul]; exact smul hp ih

/-- Every scalar coordinate of the curve is a polynomial. -/
theorem read {x : K → X} (hx : Curve K x) (L : X →ₗ[K] K) :
    ScalarCurve (fun t => L (x t)) := by
  induction hx with
  | const u => exact ScalarCurve.const _
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | smul hp _ ih => simp only [map_smul, smul_eq_mul]; exact hp.mul ih

/-- Bilinear pairings are polynomial in both arguments simultaneously. -/
theorem pair {x : K → X} {y : K → Y} (hx : Curve K x) (hy : Curve K y)
    (B : X →ₗ[K] Y →ₗ[K] Z) : Curve K (fun t => B (x t) (y t)) := by
  induction hx with
  | const u => exact hy.map (B u)
  | add _ _ ih ik =>
    simp only [map_add, LinearMap.add_apply]
    exact ih.add ik
  | smul hp _ ih =>
    simp only [map_smul, LinearMap.smul_apply]
    exact smul hp ih

/-- Products in the possibly noncommutative old endomorphism algebra. -/
theorem mul {x y : K → A} (hx : Curve K x) (hy : Curve K y) :
    Curve K (fun t => x t * y t) := hx.pair hy (LinearMap.mul K A)

end Curve

/-- Tests on the old unipotent increment, first displacement, and pole coordinates. -/
def Test (f : A → X → Z → K) : Prop :=
  ∀ (a : K → A) (x : K → X) (z : K → Z), Curve K a → Curve K x → Curve K z →
    ScalarCurve (fun t => f (a t) (x t) (z t))

namespace Test

variable {f g : A → X → Z → K}

/-- A constant test. -/
theorem const (b : K) : Test (fun (_ : A) (_ : X) (_ : Z) => b) :=
  fun _ _ _ _ _ _ => ScalarCurve.const _

/-- A linear entry of the old coefficient system, in increment coordinates. -/
theorem old (L : A →ₗ[K] K) : Test (fun a (_ : X) (_ : Z) => L a) :=
  fun _ _ _ ha _ _ => ha.read L

/-- A linear first path entry. -/
theorem first (L : X →ₗ[K] K) : Test (fun (_ : A) x (_ : Z) => L x) :=
  fun _ _ _ _ hx _ => hx.read L

/-- A linear retained central entry. -/
theorem centre (L : Z →ₗ[K] K) : Test (fun (_ : A) (_ : X) z => L z) :=
  fun _ _ _ _ _ hz => hz.read L

/-- Addition of tests. -/
theorem add (hf : Test f) (hg : Test g) :
    Test (fun a x z => f a x z + g a x z) :=
  fun a x z ha hx hz => (hf a x z ha hx hz).add (hg a x z ha hx hz)

/-- Multiplication of tests. -/
theorem mul (hf : Test f) (hg : Test g) :
    Test (fun a x z => f a x z * g a x z) :=
  fun a x z ha hx hz => (hf a x z ha hx hz).mul (hg a x z ha hx hz)

/-- Powers of a test. -/
theorem pow (hf : Test f) (n : ℕ) : Test (fun a x z => f a x z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (A := A) (X := X) (Z := Z) (1 : K))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Finite sums of tests. -/
theorem sum {D : Type} (s : Finset D) (u : D → A → X → Z → K)
    (h : ∀ i ∈ s, Test (u i)) : Test (fun a x z => ∑ i ∈ s, u i a x z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (A := A) (X := X) (Z := Z) (0 : K))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Finite products of tests. -/
theorem prod {D : Type} (s : Finset D) (u : D → A → X → Z → K)
    (h : ∀ i ∈ s, Test (u i)) : Test (fun a x z => ∏ i ∈ s, u i a x z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (A := A) (X := X) (Z := Z) (1 : K))
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Test

end OddZeta.V3.Beta

#lint+ docBlameThm
