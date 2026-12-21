module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodCyclic
public import OddZeta.V3.PeriodBounds



/-! # Affine symmetric powers and degree bounds · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Finset

variable {I A : Type} [Fintype I] [Fintype A]

/-- For a single symmetric power one bounds the total affine degree.
The rectangular box alone need not be stable under a change of frame. -/
abbrev Slice (I A : Type) [Fintype A] (N : ℕ) :=
  {j : Box I A N // ∑ a, (j.2 a).val ≤ N}

/-- The column in the unbounded table represented by a slice index. -/
def code {N : ℕ} (j : Slice I A N) : Mark I A := embed j.val

/-- A finite set of columns fits in one affine symmetric power. -/
theorem finite_slice (s : Finset (Mark I A)) :
    ∃ N : ℕ, ∃ f : s → Slice I A N, ∀ a, code (f a) = a.val := by
  classical
  let n (a : Mark I A) := (Finset.univ.sup (fun i => (a.1 i).1)) ⊔ ∑ j, a.2 j
  let N := s.sup n
  have hs (a : s) : n a.val ≤ N := Finset.le_sup (f := n) a.property
  have hi (a : s) (i : I) : (a.val.1 i).1 < N+1 :=
    Nat.lt_succ_of_le ((Finset.le_sup (f := fun j => (a.val.1 j).1) (mem_univ i)).trans
      (le_sup_left.trans (hs a)))
  have hx (a : s) : ∑ j, a.val.2 j ≤ N := le_sup_right.trans (hs a)
  have ha (a : s) (i : A) : a.val.2 i < N+1 := by
    apply Nat.lt_succ_of_le
    exact (Finset.single_le_sum (f := a.val.2) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hx a)
  exact ⟨N, (fun a => ⟨((fun i => ⟨⟨(a.val.1 i).1, hi a i⟩, (a.val.1 i).2⟩),
    (fun i => ⟨a.val.2 i, ha a i⟩)), hx a⟩), fun _ => rfl⟩

/-- Independence on the geometric slices suffices in every degree. -/
theorem of_slices {F K : Type} [Field F] [Field K] [Algebra F K] {v : Mark I A → K}
    (h : ∀ N : ℕ, LinearIndependent F (v ∘ (code (N := N)))) :
    LinearIndependent F v := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨N,f,hf⟩ := finite_slice s
  have he : code ∘ f = Subtype.val := funext hf
  have hi : Function.Injective f := by
    intro a b hab
    exact Subtype.ext ((hf a).symm.trans ((congrArg code hab).trans (hf b)))
  rw [← he, ← Function.comp_assoc]
  exact (h N).comp f hi

omit [Fintype A] in
/-- Restricting a spanning list of orbit rows to fewer columns preserves
the spanning property. -/
theorem cyclic_cut {Γ K : Type} [Group Γ] [Field K]
    {H : Subgroup Γ} {v : Γ → A → K} (h : Cyclic H v) (p : A → Prop) :
    Cyclic H (fun g (a : Subtype p) => v g a.val) := by
  classical
  let π : (A → K) →ₗ[K] (Subtype p → K) :=
    { toFun := fun x a => x a.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hon : Function.Surjective π := by
    intro y
    exact ⟨fun a => if ha : p a then y ⟨a,ha⟩ else 0, funext fun a => dite_eq_left a.property⟩
  change Submodule.span K (Set.range (π ∘ fun g : H => v g.val)) = ⊤
  unfold Cyclic at h
  rw [Set.range_comp, ← Submodule.map_span, h, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hon

end OddZeta.V3.Period

#lint+ docBlameThm
