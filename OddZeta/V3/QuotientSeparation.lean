module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientSlow
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientSeparation · v3.0.0

Shift windows §4.1, vector form. A finite family of polynomial
sequences involves only finitely many rational basis coordinates.
The scalar separation result can therefore be applied simultaneously,
even in a quotient space and without a finite dimension hypothesis.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Finset Filter

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {h : ℕ → ℕ} {f g : ℕ → V}

/-- Sequences in the rational span of finitely many fixed vectors,
with polynomial dependence on the integer parameters. -/
inductive Moving (h : ℕ → ℕ) : (ℕ → V) → Prop
  /-- A polynomial scalar multiplying a fixed vector. -/
  | term {u : ℕ → ℚ} (hu : Slow h u) (x : V) : Moving h (fun n => u n • x)
  /-- Finite linear superposition. -/
  | add {f g : ℕ → V} (hf : Moving h f) (hg : Moving h g) : Moving h (fun n => f n + g n)

/-- Constant vector sequences are allowed. -/
theorem Moving.const (h : ℕ → ℕ) (v : V) : Moving h (fun _ => v) := by
  simpa using Moving.term (Slow.const (h := h) 1) v

/-- Rational linear maps preserve the coefficient class. -/
theorem Moving.map (hf : Moving h f) (L : V →ₗ[ℚ] W) : Moving h (fun n => L (f n)) := by
  induction hf with
  | term hu x => simpa only [map_smul] using Moving.term hu (L x)
  | add hf hg ihf ihg => simpa only [map_add] using ihf.add ihg

/-- Rational coordinates of moving vectors are admissible scalar sequences. -/
theorem Moving.coord (hf : Moving h f) (L : V →ₗ[ℚ] ℚ) : Slow h (fun n => L (f n)) := by
  induction hf with
  | term hu x => simpa only [map_smul, smul_eq_mul] using hu.mul (.const (L x))
  | add hf hg ihf ihg => simpa only [map_add] using ihf.add ihg

/-- In any rational basis only finitely many coordinates can occur in the whole sequence. -/
theorem Moving.support (hf : Moving h f) {ι : Type*} (B : Module.Basis ι ℚ V) :
    ∃ I : Finset ι, ∀ n i, i ∉ I → B.coord i (f n) = 0 := by
  classical
  induction hf with
  | term hu x =>
    refine ⟨(B.repr x).support, fun n i hi => ?_⟩
    have hz : B.coord i x = 0 := Finsupp.notMem_support_iff.mp hi
    rw [map_smul, hz, smul_zero]
  | add hf hg ihf ihg =>
    obtain ⟨I, hI⟩ := ihf
    obtain ⟨J, hJ⟩ := ihg
    refine ⟨I ∪ J, fun n i hi => ?_⟩
    rw [map_add, hI n i (fun h => hi (mem_union_left _ h)),
      hJ n i (fun h => hi (mem_union_right _ h)), add_zero]

/-- Finite sums of admissible moving vectors are admissible. -/
theorem Moving.sum {ι : Type*} (S : Finset ι) (f : ι → ℕ → V)
    (hf : ∀ i ∈ S, Moving h (f i)) : Moving h (fun n => ∑ i ∈ S, f i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Moving.const h (0 : V)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hf _ (mem_insert_self _ _)).add (ih (fun j hj => hf _ (mem_insert_of_mem hj)))

/-- Simultaneous coefficient separation in any rational vector space. -/
theorem separate (S : Finset ℚ) (hh : Tendsto h atTop atTop) (hs : ∀ a ∈ S, 0 < a)
    (f : ℚ → ℕ → V) (hf : ∀ a ∈ S, Moving h (f a))
    (he : ∀ᶠ n in atTop, ∑ a ∈ S, a ^ h n • f a n = 0) :
    ∀ᶠ n in atTop, ∀ a ∈ S, f a n = 0 := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ V
  rw [eventually_all_finset]
  intro a ha
  obtain ⟨I, hI⟩ := (hf a ha).support B
  have hi : ∀ᶠ n in atTop, ∀ i ∈ I, B.coord i (f a n) = 0 := by
    rw [eventually_all_finset]
    intro i _
    apply (separate_rational S hh hs (fun b n => B.coord i (f b n))
      (fun b hb => (hf b hb).coord _) _).mono
    · exact fun _ hn => hn a ha
    · filter_upwards [he] with n hn
      have hx := congrArg (B.coord i) hn
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hx
      simpa only [mul_comm] using hx
  filter_upwards [hi] with n hn
  apply B.repr.injective
  rw [map_zero]
  ext i
  exact if hi' : i ∈ I then hn i hi' else hI n i hi'

/-- Separation modulo an arbitrary rational subspace, with repeated bases
grouped before taking coefficients. -/
theorem separate_mod {ι : Type*} (S : Finset ι) (hh : Tendsto h atTop atTop)
    (b : ι → ℚ) (hb : ∀ i ∈ S, 0 < b i) (f : ι → ℕ → V)
    (hf : ∀ i ∈ S, Moving h (f i)) (M : Submodule ℚ V)
    (he : ∀ᶠ n in atTop, ∑ i ∈ S, b i ^ h n • f i n ∈ M) :
    ∀ᶠ n in atTop, ∀ a ∈ S.image b, ∑ i ∈ S with b i = a, f i n ∈ M := by
  classical
  let T := fun a => S.filter (fun i => b i = a)
  let g : ℚ → ℕ → V ⧸ M := fun a n => M.mkQ (∑ i ∈ T a, f i n)
  have hg : ∀ a ∈ S.image b, Moving h (g a) := by
    intro a _
    exact (Moving.sum (T a) f (fun i hi => hf i (mem_filter.mp hi).1)).map M.mkQ
  have hpos : ∀ a ∈ S.image b, 0 < a := by
    rintro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact hb i hi
  have hz : ∀ᶠ n in atTop, ∑ a ∈ S.image b, a ^ h n • g a n = 0 := by
    filter_upwards [he] with n hn
    have hq : M.mkQ (∑ i ∈ S, b i ^ h n • f i n) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr hn
    rw [← sum_fiberwise_of_maps_to (t := S.image b) (g := b)
      (fun i hi => mem_image_of_mem b hi), map_sum] at hq
    rw [← hq]
    apply sum_congr rfl
    intro a _
    unfold g T
    rw [← map_smul, Finset.smul_sum]
    congr 1
    exact sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
  filter_upwards [separate _ hh hpos g hg hz] with n hn a ha
  exact (Submodule.Quotient.mk_eq_zero _).mp (hn a ha)

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
