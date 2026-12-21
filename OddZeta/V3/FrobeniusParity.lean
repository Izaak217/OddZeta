module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusSpectrum
public import OddZeta.V3.BetaMotionCurves

/-! # Parity extraction for all polynomial tests · v3.0.0

The joint image is tested by arbitrary sums and products of linear
entries and constants. Specializing the powers of one Frobenius
element therefore tests a point of the joint algebraic closure.
No density claim about the full group of linear automorphisms is used.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y]

/-- Regular scalar tests on an affine space in vector coordinates. -/
inductive Regular : (X → K) → Prop where
  /-- A constant. -/
  | const (c : K) : Regular (fun _ => c)
  /-- A linear form on the given vector space. -/
  | linear (f : X →ₗ[K] K) : Regular (fun x => f x)
  /-- Sums of polynomial tests. -/
  | add {f g : X → K} : Regular f → Regular g → Regular (fun x => f x + g x)
  /-- Products of polynomial tests. -/
  | mul {f g : X → K} : Regular f → Regular g → Regular (fun x => f x * g x)

namespace Regular

variable {f : X → K}

/-- Pulling back a polynomial test by a marked affine action. -/
theorem affine (hf : Regular f) (b : X) (L : Y →ₗ[K] X) :
    Regular (fun y => f (b + L y)) := by
  induction hf with
  | const c => exact const _
  | linear φ =>
    simp only [map_add]
    exact (const _).add (linear (φ.comp L))
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

/-- Evaluation on a scalar-polynomial vector trajectory. -/
theorem curve (hf : Regular f) {u : K → X} (hu : Beta.Curve K u) :
    Elliptic.ScalarCurve (fun t => f (u t)) := by
  induction hf with
  | const c => exact Elliptic.ScalarCurve.const _
  | linear φ => exact hu.read φ
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

/-- Evaluation on a trajectory with a specified Frobenius sign reading. -/
theorem signed (hf : Regular f) {W : Frobenius.Scale K} {u : ℕ → X} {v : X}
    (hu : Frobenius.Path W u v) : Frobenius.Signed W (fun n => f (u n)) (f v) := by
  induction hf with
  | const c => exact Frobenius.Signed.const _
  | linear φ => exact hu.read φ
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

/-- A power of a polynomial test. -/
theorem pow (hf : Regular f) (n : ℕ) : Regular (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (X := X) (1 : K))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Any finite sum of polynomial tests. -/
theorem sum {I : Type} (s : Finset I) (v : I → X → K) (h : ∀ i ∈ s, Regular (v i)) :
    Regular (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (X := X) (0 : K))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Any finite product of polynomial tests. -/
theorem prod {I : Type} (s : Finset I) (v : I → X → K) (h : ∀ i ∈ s, Regular (v i)) :
    Regular (fun x => ∏ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (X := X) (1 : K))
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Regular

namespace Frobenius

variable {W : Scale K}

/-- Combine two simultaneous trajectories without changing the common parameter. -/
theorem Path.prod {u : ℕ → X} {v : ℕ → Y} {x : X} {y : Y} (hu : Path W u x) (hv : Path W v y) :
    Path W (fun n => (u n,v n)) (x,y) := by
  have h := (hu.map (LinearMap.inl K X Y)).add (hv.map (LinearMap.inr K X Y))
  simpa using h

/-- Extract the sign point in the joint algebraic closure. -/
theorem parity [CharZero K] {u : ℕ → X} {v : X} (hu : Path W u v)
    {f : X → K} (hf : Regular f) (h : ∀ n, f (u n) = 0) : f v = 0 :=
  (hf.signed hu).zero h

end Frobenius
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
