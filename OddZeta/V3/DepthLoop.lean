module

import Batteries.Tactic.Lint
public import OddZeta.V3.DepthBracket
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset



/-! # Recovering tangential path coefficients from an ordinary loop · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Binary


open Finset
variable {B : IntermediateField ℚ ℂ}
variable {S Y : List Letter → ℂ}

/-- Coefficients are indexed by reversed words. In the product of
two series the first factor reads the prefix of this reversed word. -/
def convolution (Y S : List Letter → ℂ) (w : List Letter) : ℂ :=
  ∑ i ∈ range (w.length + 1), Y (w.take i) * S (w.drop i)

/-- S is the series of a path with one tangential end. Y is the
normalized logarithm of the loop at its ordinary endpoint. In reverse
order the identity is Y S = S Z. -/
structure Loop (B : IntermediateField ℚ ℂ) (S Y : List Letter → ℂ) : Prop where
  /-- Logarithms of ordinary unipotent loops are polynomial at finite level. -/
  main : ∀ w, Y w ∈ B
  /-- Zero constant term. -/
  empty : Y [] = 0
  /-- The loop about zero winds once at zero and not at one. -/
  first : ∀ b, Y [b] = if b = Letter.Z then 1 else 0
  /-- The coefficient identity for words ending in Z. -/
  transport : ∀ w, S w = convolution Y S (w ++ [Letter.Z])
  /-- The pure terms are powers of one logarithm divided by factorials. -/
  logs : ∀ n, S (List.replicate n Letter.Z) ∈ B

namespace Loop

variable (h : Loop B S Y)
include h

/-- At a known length it suffices to handle the term with prefix of length one. -/
theorem step (w : List Letter) (ih : ∀ v : List Letter, v.length < w.length → S v ∈ B)
    (head : Y ((w ++ [Letter.Z]).take 1) * S ((w ++ [Letter.Z]).drop 1) ∈ B) :
    S w ∈ B := by
  rw [h.transport,convolution]
  refine sum_mem fun i hi => ?_
  by_cases z : i = 0
  · simp [z,h.empty]
  by_cases o : i = 1
  · exact o.symm ▸ head
  refine mul_mem (h.main _) (ih _ ?_)
  have bound := mem_range.mp hi
  simp only [List.length_drop,List.length_append,List.length_cons,List.length_nil] at bound ⊢
  omega

/-- Peel off letters of the reversed word, moving any initial Z
to the end. This does not introduce a same-length cycle. -/
theorem rotate (v : List Letter) (k : ℕ)
    (ih : ∀ u : List Letter, u.length < v.length + k → S u ∈ B) :
    S (v ++ List.replicate k Letter.Z) ∈ B := by
  induction v generalizing k with
  | nil => simpa using h.logs k
  | cons b v rec =>
    apply h.step
    · simpa only [List.length_append,List.length_replicate] using ih
    simp only [List.cons_append,List.take_succ_cons,List.take_zero,h.first,
      List.drop_succ_cons,List.drop_zero]
    split
    · rw [one_mul,List.append_assoc,← List.replicate_one (a := Letter.Z),
        ← List.replicate_add]
      apply rec
      intro u hu
      apply ih
      simp only [List.length_cons]
      omega
    · simp

/-- Every tangential coefficient lies in the ordinary curve-period field. -/
theorem ordinary (w : List Letter) : S w ∈ B := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w rec =>
    have q := h.rotate w 0 (fun u hu => rec u hu)
    simpa using q

end Loop

end OddZeta.V3.Binary

#lint+ docBlameThm
