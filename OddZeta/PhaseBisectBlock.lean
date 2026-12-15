module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectSuite
public import OddZeta.PhaseBisectFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectBlock · v0.3.1

All offsets, exact output and aggregate budgets for probes and primitive evaluations.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- Budget for primitive function evaluations in recursive sign partitioning.
Each midpoint asks for one value and a forward difference. At the preceding
level each call to the difference itself expands into two primitive calls. -/
def samples : ℕ → (ℕ → ℚ) → Segment → ℕ → ℕ
  | 0, _, _, _ => 0
  | d+1, f, s, q =>
      2*samples d (delta f) s q + 3*tests f q (parts d (delta f) s q)

/-- An explicit bound for any callback. The factor two on the left avoids
a special convention for the exponent in degree zero. -/
theorem samples_le (d : ℕ) (f : ℕ → ℚ) (s : Segment) (q : ℕ) :
    2*samples d f s q ≤ 3*d*2^d*q := by
  induction d generalizing f with
  | zero => simp [samples]
  | succ d ih =>
    have ht := tests_le f q (parts d (delta f) s q)
    rw [parts_length] at ht
    rw [samples,pow_succ]
    nlinarith only [ht,ih (delta f)]

/-- One primitive test per final tile suffices for the nonpositive output filter. -/
def sampleBudget (d : ℕ) (f : ℕ → ℚ) (lo hi : ℕ) : ℕ :=
  let s := (lo,max lo hi)
  let q := fuel lo hi
  samples d f s q + (parts d f s q).length

/-- For degree nine this upper bound has a single logarithmic factor. -/
theorem sampleBudget_nine (f : ℕ → ℚ) (lo hi : ℕ) :
    sampleBudget 9 f lo hi ≤ 6912*fuel lo hi + 512 := by
  simp only [sampleBudget,parts_length]
  have h := samples_le 9 f (lo,max lo hi) (fuel lo hi)
  norm_num at h ⊢
  omega

namespace Signal

/-- Budget of primitive score evaluations at all generated labels. -/
def allSamples (f : Signal) (X : ℕ) : ℕ :=
  let qa := approximate X f.α
  ((f.labels qa.1).map fun j => sampleBudget 9 (f.score qa.1 qa.2 j)
    (after X qa.1 qa.2 j) (after (2*X) qa.1 qa.2 j)).sum

/-- The primitive score budget includes all finite differences and final filters. -/
theorem allSamples_le (f : Signal) (X : ℕ) :
    (f.allSamples X : ℚ) ≤ (2*f.width+1)*(6912*Nat.clog 2 (2*X+1)+512) := by
  let qa := approximate X f.α
  let g := fun j => sampleBudget 9 (f.score qa.1 qa.2 j)
    (after X qa.1 qa.2 j) (after (2*X) qa.1 qa.2 j)
  have hs (L : List ℤ) : (L.map g).sum ≤
      L.length*(6912*Nat.clog 2 (2*X+1)+512) := by
    induction L with
    | nil => simp
    | cons j L ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      refine Nat.add_le_add ih ?_
      exact (sampleBudget_nine _ _ _).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (window_depth _ _ _ _)) _)
  have he : (f.allSamples X:ℚ) ≤
      ((f.labels qa.1).length:ℚ)*(6912*Nat.clog 2 (2*X+1)+512) := by
    exact_mod_cast hs (f.labels qa.1)
  exact he.trans (mul_le_mul_of_nonneg_right (f.labels_length _) (by positivity))

end Signal


/-- Search each offset once and tag its answers with the offset.
The returned coordinates are offset, order, and integer in that order. -/
def block (g : ℕ → Signal) (E X : ℕ) : List (ℕ × ℕ × ℤ) :=
  (List.range (E+1)).flatMap fun e => ((g e).enumerate X).map (fun p => (e,p))

variable {E X : ℕ}

/-- All offsets through E are covered, including both zero and E. -/
theorem block_spec (g : ℕ → Signal) (hX : 0 < X) (E e n : ℕ) (m : ℤ) :
    (e,n,m) ∈ block g E X ↔ e ≤ E ∧ X < n ∧ n ≤ 2*X ∧ (g e).passes n m := by
  rw [block,List.mem_flatMap]
  constructor
  · rintro ⟨e',he,hp⟩
    obtain ⟨p,hp,he'⟩ := List.mem_map.mp hp
    have heq : e' = e := congrArg Prod.fst he'
    have hpq : p = (n,m) := congrArg Prod.snd he'
    subst e' p
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp he),((g e).enumerate_spec hX n m).mp hp⟩
  · rintro ⟨he,hp⟩
    exact ⟨e,List.mem_range.mpr (Nat.lt_succ_of_le he),List.mem_map.mpr
      ⟨(n,m),((g e).enumerate_spec hX n m).mpr hp,rfl⟩⟩

/-- Distinct tags and distinct within-offset pairs ensure absence of duplicates. -/
theorem block_nodup (g : ℕ → Signal) (hX : 0 < X) (E : ℕ) :
    (block g E X).Nodup := by
  rw [block,List.nodup_flatMap]
  constructor
  · intro e _
    exact ((g e).enumerate_nodup hX).map (fun _ _ he => congrArg Prod.snd he)
  · refine List.Pairwise.imp ?_ List.nodup_range
    intro e e' h p hp hp'
    obtain ⟨u,_,hu⟩ := List.mem_map.mp hp
    obtain ⟨v,_,hv⟩ := List.mem_map.mp hp'
    exact h (congrArg Prod.fst (hu.trans hv.symm))

/-- A bound per offset multiplies by exactly the number of searched offsets. -/
theorem block_length (g : ℕ → Signal) {B : ℕ}
    (h : ∀ e, e ≤ E → ((g e).enumerate X).length ≤ B) :
    (block g E X).length ≤ (E+1)*B := by
  have hs (L : List ℕ) (hL : ∀ e ∈ L, e ≤ E) :
      (L.flatMap fun e => ((g e).enumerate X).map (fun p => (e,p))).length ≤ L.length*B := by
    induction L with
    | nil => simp
    | cons e L ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,
        add_comm]
      exact Nat.add_le_add (ih fun j hj => hL j (List.mem_cons_of_mem _ hj))
        (h e (hL e List.mem_cons_self))
  simpa only [block,List.length_range] using
    hs (List.range (E+1)) (fun _ he => Nat.le_of_lt_succ (List.mem_range.mp he))

/-- Any height-uniform per-offset cost can be summed without scanning orders. -/
def total (g : ℕ → Signal) (E : ℕ) (cost : Signal → ℕ) : ℕ :=
  ((List.range (E+1)).map fun e => cost (g e)).sum

/-- One uniform rational cost bound for all natural-valued counters. -/
theorem total_le (g : ℕ → Signal) {cost : Signal → ℕ} {B : ℚ}
    (h : ∀ e, e ≤ E → (cost (g e):ℚ) ≤ B) : (total g E cost:ℚ) ≤ ((E:ℚ)+1)*B := by
  have hs (L : List ℕ) (hL : ∀ e ∈ L, e ≤ E) :
      (((L.map fun e => cost (g e)).sum:ℕ):ℚ) ≤ (L.length:ℚ)*B := by
    induction L with
    | nil => simp
    | cons e L ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul,add_comm]
      exact add_le_add (ih fun j hj => hL j (List.mem_cons_of_mem _ hj))
        (h e (hL e List.mem_cons_self))
  simpa only [total,List.length_range,Nat.cast_add,Nat.cast_one] using
    hs (List.range (E+1)) (fun _ he => Nat.le_of_lt_succ (List.mem_range.mp he))



/-- All counters over a block when the three reciprocal coefficients have
a common magnitude bound. This excludes the cost of constructing the coefficients. -/
theorem block_costs (g : ℕ → Signal) (E X : ℕ) {B : ℚ}
    (h : ∀ e, e ≤ E → |(g e).γ| ≤ B ∧ |(g e).d| ≤ B ∧ |(g e).e| ≤ B) :
    (total g E (fun f => (run X (Nat.clog 2 X) (start f.α)).2):ℚ) ≤
        ((E:ℚ)+1)*(2*Nat.clog 2 X) ∧
    (total g E (fun f => (f.labels (f.fast X).q).length):ℚ) ≤ ((E:ℚ)+1)*(7+6*B) ∧
    (total g E (fun f => (f.fast X).tiles.length):ℚ) ≤ ((E:ℚ)+1)*((7+6*B)*512) ∧
    (total g E (fun f => f.allProbes X):ℚ) ≤
        ((E:ℚ)+1)*((7+6*B)*(511*Nat.clog 2 (2*X+1))) ∧
    (total g E (fun f => f.allSamples X):ℚ) ≤
        ((E:ℚ)+1)*((7+6*B)*(6912*Nat.clog 2 (2*X+1)+512)) := by
  have hb (e : ℕ) (he : e ≤ E) := (g e).search_bounds X
    (h e he).1 (h e he).2.1 (h e he).2.2
  refine ⟨total_le g ?_,total_le g ?_,total_le g ?_,total_le g ?_,total_le g ?_⟩
  · intro e _
    exact_mod_cast run_cost X (Nat.clog 2 X) (start (g e).α)
  · exact fun e he => (hb e he).1
  · exact fun e he => (hb e he).2.1
  · exact fun e he => (hb e he).2.2
  · intro e he
    obtain ⟨h₁,h₂,h₃⟩ := h e he
    have hw : 2*(g e).width+1 ≤ 7+6*B := by linarith only [Signal.width_le h₁ h₂ h₃]
    exact ((g e).allSamples_le X).trans (mul_le_mul_of_nonneg_right hw (by positivity))

open Filter

/-- The same no-five condition as the logarithmic counting lemma implies
at most four reported pairs per searched offset for all large blocks. -/
theorem block_eventual_four {P : ℕ → ℕ → Prop}
    (h : ∃ M : ℕ, 0 < M ∧ ∀ᶠ Z : ℝ in atTop, ∀ e : ℕ, ∀ u : Fin 5 → ℕ,
      (∀ i, Z^M ≤ (u i:ℝ) ∧ (u i:ℝ) ≤ Z^(M+1) ∧ P (u i) e) → ¬ Function.Injective u) :
    ∀ᶠ X : ℕ in atTop, ∀ E : ℕ, ∀ g : ℕ → Signal,
      (∀ e, e ≤ E → ∀ n m, X < n → n ≤ 2*X → (g e).passes n m → P n e) →
      (block g E X).length ≤ (E+1)*4 := by
  filter_upwards [Signal.eventual_four h] with X hx E g hg
  exact block_length g (fun e he => hx e (g e) (hg e he))

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
