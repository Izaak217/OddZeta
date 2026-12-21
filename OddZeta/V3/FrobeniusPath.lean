module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusSigned
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Bilinear

/-! # Vector readings at the Frobenius sign · v3.0.0

Polynomial coordinates of simultaneous matrices can be treated
without choosing a basis for their tensor algebra. A trajectory
is a finite sum of fixed vectors times scalar signed trajectories.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Frobenius

variable {K X Y Z : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z] {W : Scale K}

/-- A vector trajectory and its reading at the sign element. -/
inductive Path (W : Scale K) : (ℕ → X) → X → Prop where
  /-- A scalar sequence times a fixed vector. -/
  | term {f : ℕ → K} {a : K} :
      Signed W f a → (x : X) → Path W (fun n => f n • x) (a • x)
  /-- Finite sums of such trajectories. -/
  | add {x y : ℕ → X} {a b : X} :
      Path W x a → Path W y b → Path W (fun n => x n + y n) (a+b)

namespace Path

variable {x y : ℕ → X} {a b : X} {v : ℕ → Y} {w : Y}

/-- Constants are unchanged. -/
theorem const (a : X) : Path W (fun _ => a) a := by
  simpa only [one_smul] using term (Signed.const (W := W) 1) a

/-- Scalar multiplication by a signed trajectory. -/
theorem smul {f : ℕ → K} {t : K} (hf : Signed W f t) (hx : Path W x a) :
    Path W (fun n => f n • x n) (t • a) := by
  induction hx with
  | term hg u =>
    simp only [← mul_smul]
    exact term (hf.mul hg) _
  | add _ _ ih ik =>
    simp only [smul_add]
    exact ih.add ik

/-- Any linear coordinate is a scalar signed trajectory. -/
theorem read (hx : Path W x a) (f : X →ₗ[K] K) :
    Signed W (fun n => f (x n)) (f a) := by
  induction hx with
  | term hg u =>
    simp only [map_smul,smul_eq_mul]
    exact hg.mul (.const _)
  | add _ _ ih ik =>
    simp only [map_add]
    exact ih.add ik

/-- Linear transformation of the entire trajectory. -/
theorem map (hx : Path W x a) (f : X →ₗ[K] Y) :
    Path W (fun n => f (x n)) (f a) := by
  induction hx with
  | term hg u =>
    simp only [map_smul]
    exact term hg _
  | add _ _ ih ik =>
    simp only [map_add]
    exact ih.add ik

/-- Subtraction of trajectories. -/
theorem sub (hx : Path W x a) (hy : Path W y b) :
    Path W (fun n => x n - y n) (a-b) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hx.add (smul (Signed.const (-1 : K)) hy)

/-- Bilinear pairings of trajectories preserve the sign reading. -/
theorem pair (hx : Path W x a) (hv : Path W v w) (B : X →ₗ[K] Y →ₗ[K] Z) :
    Path W (fun n => B (x n) (v n)) (B a w) := by
  induction hx with
  | term hg u =>
    simp only [map_smul,LinearMap.smul_apply]
    exact smul hg (hv.map (B u))
  | add _ _ ih ik =>
    simp only [map_add,LinearMap.add_apply]
    exact ih.add ik

/-- Finite sums of vector trajectories. -/
theorem sum {I : Type} (s : Finset I) {u : I → ℕ → X} {p : I → X}
    (h : ∀ i ∈ s, Path W (u i) (p i)) :
    Path W (fun n => ∑ i ∈ s, u i n) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (W := W) (0 : X))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A finite-dimensional trajectory is determined by its scalar coordinates. -/
theorem of_reads [FiniteDimensional K X] (h : ∀ f : X →ₗ[K] K,
    Signed W (fun n => f (x n)) (f a)) : Path W x a := by
  let b := Module.finBasis K X
  have he (v : X) : ∑ i, b.coord i v • b i = v := b.sum_repr v
  have hs := sum Finset.univ (u := fun i n => b.coord i (x n) • b i)
    (p := fun i => b.coord i a • b i) (fun i _ => term (h _) _)
  simpa only [he] using hs

end Path

end Frobenius
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
