module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowFixedStep
/-! # OddZeta.SingleRowFixedPairs · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Polynomial

/-- Admissible zeros with b fixed, including the boundary a+b=p. -/
def fixedZeros (p b : ℕ) : Finset ℕ :=
  (range p).filter fun a => p ≤ a+b ∧ (carrySum p b a:ZMod p)=0

/-- Left endpoints of zero pairs at a specified gap. -/
def gapPairs (S : Finset ℕ) (h : ℕ) : Finset ℕ := S.filter fun a => a+h ∈ S

variable {p b h : ℕ} [hp : Fact p.Prime]

/-- The fixed-b slice has at most 4h−3 pairs at gap h. -/
theorem fixed_pairs (hb : b<p) (hh : 0<h) (hp' : 2*h<p) :
    (gapPairs (fixedZeros p b) h).card ≤ 4*h-3 := by
  have hn : transport (fixedN p) (fixedD p b) (fixedL p b) h ≠ 0 := by
    intro he
    have ht := fixed_constant p b h
    rw [he,eval_zero] at ht
    have hd := digit_ne (by omega : 0<2*h) hp'
    rw [Nat.cast_mul,Nat.cast_ofNat] at hd
    exact hd ht.symm
  have hi : Set.InjOn (fun a : ℕ => (a:ZMod p)⁻¹) (gapPairs (fixedZeros p b) h) := by
    intro x hx y hy he
    exact cast_inj (p:=p) (S:=gapPairs (fixedZeros p b) h)
      (fun _ hz => mem_range.mp (mem_filter.mp (mem_filter.mp hz).1).1) hx hy
      (inv_injective he)
  refine (root_count hn hi ?_).trans ?_
  · intro a ha
    obtain ⟨ha,hah⟩ := mem_filter.mp ha
    obtain ⟨_,hc,h₁⟩ := mem_filter.mp ha
    obtain ⟨hsize,_,h₂⟩ := mem_filter.mp hah
    rw [mem_range] at hsize
    apply transport_root (Y:=fun i => fixedY p b a i)
    · simp [fixedY,h₁]
    · simp [fixedY,h₂]
    · exact fun i hi => fixed_step (by omega) hb hc (by omega)
  · cases h with
    | zero => omega
    | succ h => exact (fixed_degree p b h).trans (by omega)

end OddZeta.SingleRow

#lint+ docBlameThm

