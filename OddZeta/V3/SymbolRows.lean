module

import Batteries.Tactic.Lint
public import OddZeta.V3.RowDescent
public import OddZeta.V3.LadderBrackets
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # From formal symbols to arbitrary finite increments · v3.0.0

Old rows can be dependent. Each is fixed separately. The test space may
be infinite, but only finite sums of directions are used.
-/

@[expose] public section

namespace OddZeta.V3.Symbols

noncomputable section

open Finset

variable {K I O T : Type} [Field K] [Fintype I] [Fintype O]

/-- A linear functional in coordinates on a finite product. -/
theorem coordinate_sum [DecidableEq I] (f : Module.Dual K (I → K)) (x : I → K) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have h : (∑ i, x i • Pi.single i 1) = x := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]
  conv => lhs; rw [← h]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- An increment vector lies in the span of evaluations whenever every
linear relation among the row functions annihilates that vector. -/
theorem evaluation (X : I → T → K) (v : I → K)
    (h : ∀ c : I → K, (∀ t, ∑ i, c i * X i t = 0) → (∑ i, c i * v i) = 0) :
    v ∈ Submodule.span K (Set.range (flip X)) := by
  classical
  by_contra hv
  obtain ⟨f, hf, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  apply hf
  rw [coordinate_sum]
  apply h
  intro t
  have hs : flip X t ∈ Submodule.span K (Set.range (flip X)) :=
    Submodule.subset_span ⟨t, rfl⟩
  have hm : f (flip X t) ∈ Submodule.map f (Submodule.span K (Set.range (flip X))) :=
    Submodule.mem_map_of_mem hs
  rw [hz, Submodule.mem_bot, coordinate_sum] at hm
  exact hm

/-- Independence of the observed row functions modulo all individual old rows. -/
def FreeMod (X : I → T → K) (B : O → T → K) : Prop :=
  ∀ (c : I → K) (d : O → K),
    (∀ t, (∑ i, c i * X i t) + (∑ i, d i * B i t) = 0) → ∀ i, c i = 0

/-- Arbitrary observed increments with zero on every old row. -/
theorem prescribe {X : I → T → K} {B : O → T → K} (h : FreeMod X B) (v : I → K) :
    Sum.elim v (fun _ : O => 0) ∈
      Submodule.span K (Set.range (flip (Sum.elim X B))) := by
  apply evaluation
  intro c hc
  have eq := h (c ∘ Sum.inl) (c ∘ Sum.inr) (by
    intro t
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] using hc t)
  have hz (i : I) : c (.inl i) = 0 := eq i
  simp [Fintype.sum_sum_type, hz]

/-- A pair of first-step functionals and the subsequent tests of the step. -/
structure Test (V K : Type) [Field K] [AddCommGroup V] [Module K V] (r : ℕ) where
  /-- First letter. -/
  a : Module.Dual K V
  /-- Second letter. -/
  b : Module.Dual K V
  /-- The remaining letters, in reverse bracket order. -/
  ls : List (Module.Dual K V)
  /-- The order is r+2. -/
  size : ls.length = r

variable {V : Type} [AddCommGroup V] [Module K V] {r : ℕ}

/-- Evaluation of the alternating symbol with r final equal tensor entries. -/
def symbol (A B : V) (t : Test V K r) : K :=
  (t.a A * t.b B - t.b A * t.a B) * (t.ls.map fun f => f B).prod

/-- Exact operator interpretation of the symbol for every ambient height. -/
theorem bracket_eq (A B : V) (t : Test V K r) (n : ℕ) :
    Ladder.word n (t.a A) (t.a B) (t.b A) (t.b B) (t.ls.map fun f => (f A, f B)) =
      Ladder.point n (r+2) (symbol A B t) := by
  rw [Ladder.word_eq]
  simp [symbol, List.map_map, Function.comp_def, t.size]

end

end OddZeta.V3.Symbols

#lint+ docBlameThm
