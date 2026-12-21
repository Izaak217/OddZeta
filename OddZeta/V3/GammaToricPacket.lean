module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaJacobiWitness
public import OddZeta.V3.PeriodOldRow



/-! # All conjugate columns over a triangular coefficient system · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric


open Finset GammaWeight Period
open scoped Classical

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I] {B : IntermediateField ℚ ℂ}

/-- One simultaneous rational projector for each support point.
The inputs are comparison, a flag on the coefficient row and
Frobenius values. No independence on the enlarged system is assumed. -/
structure Packet (d : I → Num N → ℤ) (M : ℤ) (v : I × (ZMod N)ˣ → ℂ)
    (c : I × (ZMod N)ˣ → B) where
  /-- The group after adjoining the field of definition. -/
  Γ : Type
  /-- Multiplication in the group. -/
  [group : Group Γ]
  /-- Splitting field of the arithmetic comparison. -/
  K : Type
  /-- Field operations. -/
  [field : Field K]
  /-- The comparison category. -/
  T : RowTheory Γ K
  /-- Common denominator and an old row for the finite list. -/
  old : OldRow T c
  /-- The triangular basis order. -/
  [order : LinearOrder old.B]
  /-- Graded characters of the coefficient row. -/
  diag : old.B → Γ → K
  /-- The arithmetic flag. -/
  flag : CM.Flag old.r diag
  /-- The characters of the synchronized Fermat row. -/
  χ : I × (ZMod N)ˣ → Γ → K
  /-- The characters respect products. -/
  mult : ∀ i g h, χ i (g*h) = χ i g * χ i h
  /-- All characters take nonzero values. -/
  nz : ∀ i g, χ i g ≠ 0
  /-- At a single good split prime use the algebraic spectrum, its
  reduction, norm and the geometric Frobenius formula. -/
  probe : ∃ (p m : ℕ) (_ : Fact p.Prime) (A : Type) (_ : CommGroup A)
    (P : Split A N p m), Nonempty (Split.Witness P d M χ diag)
  /-- Comparison for the direct sum of the projected products. -/
  compared : T.presented _ (fun g i => χ i g) v
  /-- Admissibility of tensor products. -/
  pair : PairClosed T
  /-- The fixed line test. -/
  fixed : T.FixedLine


/-- All conjugate columns of the shifted blocks are independent
over the old field, even with nontrivial triangular extensions. -/
theorem block (hN : 2 ≤ N) {d : I → Num N → ℤ} {M : ℤ}
    (hi : Function.Injective (fun i => symbol (d i)))
    (hp : 0 < M) (hm : ∀ i u, |symbol (d i) u| < M)
    {v : I × (ZMod N)ˣ → ℂ}
    (data : ∀ c : I × (ZMod N)ˣ → B, Nonempty (Packet d M v c)) :
    LinearIndependent B v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨D⟩ := data c
  let := D.group
  let := D.field
  let := D.order
  refine D.old.detect D.fixed D.pair D.compared ?_ hc
  intro H hH
  obtain ⟨p,m,hp',A,hA,S,⟨W⟩⟩ := D.probe
  let _ := hp'
  let _ := hA
  let P := W.profile H hH
  have f := P.cyclic hN hi hp hm D.flag (D.old.cyclic H hH) D.mult D.nz
  rw [Cyclic,total_iff]
  intro y hy j
  apply (total_iff _).mp f (fun k => y (k.2,k.1)) _ (j.2,j.1)
  intro g
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have e := hy g
  rw [Fintype.sum_prod_type] at e
  simpa only [CM.row,mul_comm] using e

end OddZeta.V3.GammaToric

#lint+ docBlameThm
