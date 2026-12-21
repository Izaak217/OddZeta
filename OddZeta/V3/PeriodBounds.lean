module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodFree
public import OddZeta.V3.PeriodBox



/-! # Unbounded relations from finite row tests · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Elliptic Finset
variable {F K I A T : Type} [Field F] [Field K] [Algebra F K] [Fintype I] [Fintype A]

/-- Every finite list of products fits in a single rectangular degree bound. -/
theorem bounded (s : Finset (Mark I A)) :
    ∃ N : ℕ, ∃ f : s → Box I A N, ∀ a, embed (f a) = a.val := by
  classical
  let n (a : Mark I A) := (Finset.univ.sup (fun i => (a.1 i).1)) ⊔ Finset.univ.sup a.2
  let N := s.sup n
  have hs (a : s) : n a.val ≤ N := Finset.le_sup (f := n) a.property
  have hi (a : s) (i : I) : (a.val.1 i).1 < N+1 := by
    apply Nat.lt_succ_of_le
    exact (Finset.le_sup (f := fun j => (a.val.1 j).1) (mem_univ i)).trans
      (le_sup_left.trans (hs a))
  have ha (a : s) (i : A) : a.val.2 i < N+1 := by
    apply Nat.lt_succ_of_le
    exact (Finset.le_sup (f := a.val.2) (mem_univ i)).trans (le_sup_right.trans (hs a))
  refine ⟨N, (fun a => ((fun i => ⟨⟨(a.val.1 i).1, hi a i⟩, (a.val.1 i).2⟩),
    (fun i => ⟨a.val.2 i, ha a i⟩))), ?_⟩
  intro a
  rfl

/-- A finite bound need only be checked one at a time. -/
theorem unbounded {v : Mark I A → K}
    (h : ∀ N : ℕ, LinearIndependent F (v ∘ (embed (N := N)))) :
    LinearIndependent F v := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨N,f,hf⟩ := bounded s
  have he : embed ∘ f = Subtype.val := funext hf
  have hi : Function.Injective f := by
    intro a b hab
    exact Subtype.ext ((hf a).symm.trans ((congrArg embed hab).trans (hf b)))
  rw [← he, ← Function.comp_assoc]
  exact (h N).comp f hi

/-- Finite fixed-line table tests imply joint algebraic independence on
the determinant chart. There is no a priori bound on polynomial degrees. -/
theorem free_of_boxes [CharZero F] [Infinite F] (M : I → Mat K) (x : A → K) (δ : I → F)
    (hd : ∀ i, det (M i) = algebraMap F K (δ i))
    (hi : ∀ N : ℕ, LinearIndependent F (table M x ∘ (embed (N := N)))) :
    AlgebraicIndependent F (retained M x) :=
  independent M x δ hd (unbounded hi)

end OddZeta.V3.Period

#lint+ docBlameThm
