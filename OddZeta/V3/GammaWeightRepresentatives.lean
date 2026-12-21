module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightPrimePower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact prime-power criterion for arbitrary representative lists · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


variable {N : ℕ} [NeZero N] {ι : Type}

/-- At any level, an independent family cannot contain repetitions or
both signs. The condition includes a self-opposite slot at level two. -/
theorem necessary [Nontrivial (ZMod N)] {x : ι → (ZMod N)ˣ}
    (h : LinearIndependent ℚ (unitWeight ∘ x)) :
    Function.Injective x ∧ ∀ i j, x i ≠ -x j := by
  refine ⟨fun i j he ↦ h.injective (congrArg unitWeight he),?_⟩
  intro i j he
  have hc : (1 : ℚ) • (unitWeight ∘ x) i = (-1 : ℚ) • (unitWeight ∘ x) j := by
    simp only [Function.comp_apply,he,unit_neg,one_smul,neg_smul]
  have hi := h.eq_of_smul_apply_eq_smul_apply 1 (-1) i j one_ne_zero hc
  subst j
  have hh := h.smul_left_injective i hc
  norm_num at hh

/-- Injectivity of the selected half labels follows from precisely the
two combinatorial exclusions. -/
theorem representatives (hn : 3 ≤ N) {x : ι → (ZMod N)ˣ}
    (hi : Function.Injective x) (hs : ∀ i j, x i ≠ -x j) :
    ∃ y : ι → Half N, Function.Injective y ∧ ∀ i, x i = rep (y i) ∨ x i = -rep (y i) := by
  have : Fact (2 < N) := ⟨hn⟩
  choose t ht using fun i ↦ signed_surjective (ZMod.neg_one_ne_one (n := N)) (x i)
  let y := fun i ↦ (t i).2
  have hy (i) : x i = rep (y i) ∨ x i = -rep (y i) := by
    have he := ht i
    unfold signed at he
    split at he
    · exact .inr he.symm
    · exact .inl he.symm
  refine ⟨y,?_,hy⟩
  intro i j he
  have hu := hy i
  rw [he] at hu
  rcases hu with h|h <;> rcases hy j with h'|h'
  · exact hi (h.trans h'.symm)
  · exact (hs i j (by rw [h,h',neg_neg])).elim
  · exact (hs i j (by rw [h,h'])).elim
  · exact hi (h.trans h'.symm)

/-- At a prime power there are no further dependencies at exact
denominator, even for arbitrary sublists and repeated entries. -/
theorem unit_iff (hN : IsPrimePow N) (x : ι → (ZMod N)ˣ) :
    LinearIndependent ℚ (unitWeight ∘ x) ↔
      Function.Injective x ∧ ∀ i j, x i ≠ -x j := by
  have hh := hN.one_lt
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hh.ne'
  refine ⟨necessary,?_⟩
  rintro ⟨hi,hs⟩
  by_cases hn : 3 ≤ N
  · obtain ⟨y,hy,he⟩ := representatives hn hi hs
    let c := fun i ↦ if x i = rep (y i) then (1 : ℚˣ) else -1
    have hc : unitWeight ∘ x = c • ((unitWeight ∘ rep) ∘ y) := by
      funext i
      by_cases ht : x i = rep (y i)
      · simp [Function.comp_apply,c,ht]
      have h' := (he i).resolve_left ht
      have hneg : c i = -1 := ite_eq_right ht
      simp only [Function.comp_apply,Pi.smul_apply',hneg,h',unit_neg,
        Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul]
    rw [hc]
    exact ((half_independent hN hn).comp y hy).units_smul c
  · have he : (-1 : ZMod N) = 1 := by
      have e : N = 2 := by omega
      subst N
      decide
    have : IsEmpty ι := ⟨fun i ↦ hs i i (by
      apply Units.ext
      rw [Units.val_neg,← neg_one_mul (x i).val,he,one_mul])⟩
    exact linearIndependent_empty_type

end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
