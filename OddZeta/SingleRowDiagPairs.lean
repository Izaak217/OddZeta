module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowDiagEdge
/-! # OddZeta.SingleRowDiagPairs · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Polynomial

/-- Diagonal slice including the boundary carry. -/
def diagZeros (p e : ℕ) : Finset ℕ := (range p).filter fun b =>
  b+e<p ∧ p ≤ 2*b+e ∧ (carrySum p b (b+e):ZMod p)=0

variable {p e h : ℕ} [hp : Fact p.Prime]

/-- At a short gap the strictly carried pairs are counted by the polynomial.
There is at most one additional left endpoint on the boundary. -/
theorem diag_pairs (hp' : 13<p) (he : e ≤ 1) (hh : 0<h) (hs : 2*h+1<p) :
    (gapPairs (diagZeros p e) h).card ≤ 5*h+2 := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  let S := gapPairs (diagZeros p e) (h+1)
  let T := S.filter fun b => p < 2*b
  have h₁ : (S \ T).card ≤ 1 := by
    have hspec {b : ℕ} (hb : b ∈ S \ T) : 2*b+e=p := by
      obtain ⟨h₀,ht⟩ := mem_sdiff.mp hb
      have hu := (mem_filter.mp (mem_filter.mp h₀).1).2.2.1
      have hv : ¬p<2*b := fun h => ht (mem_filter.mpr ⟨h₀,h⟩)
      have ho : p%2=1 := (Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega)))
      omega
    exact card_le_one.mpr fun x hx y hy => by
      have hx' := hspec hx
      have hy' := hspec hy
      omega
  have hi : Set.InjOn (fun b : ℕ => (b:ZMod p)) T :=
    cast_inj (fun b hb => mem_range.mp
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1)
  have h₂ : T.card ≤ 5*h+6 := by
    refine (root_count (diag_nonzero hp' hs he) hi ?_).trans (diag_degree p e h)
    intro b hb
    obtain ⟨hb,hc⟩ := mem_filter.mp hb
    obtain ⟨hl,hr⟩ := mem_filter.mp hb
    obtain ⟨_,_,_,hl⟩ := mem_filter.mp hl
    obtain ⟨_,hu,_,hr⟩ := mem_filter.mp hr
    exact diag_root hp' he hc hu hl hr
  have ht : T ⊆ S := filter_subset _ _
  change S.card ≤ 5*(h+1)+2
  rw [← card_sdiff_add_card_eq_card ht]
  omega

/-- Both requested diagonal slices have O(p^{2/3}) zeros, with the
same numerical constant as for the fixed-b bound. -/
theorem diag_zeros (p : ℕ) [hp : Fact p.Prime] (he : e ≤ 1) :
    ((diagZeros p e).card:ℝ) ≤ 16*(cube p)^2 := by
  refine spacing_cube hp.out.pos (filter_subset _ _) ?_
  intro hp' h hh hs
  exact (diag_pairs hp' he hh hs).trans (by omega)

end OddZeta.SingleRow

#lint+ docBlameThm

