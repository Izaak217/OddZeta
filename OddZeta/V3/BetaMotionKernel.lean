module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionSplit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Separation on the entire pure kernel · v3.0.0

The pure representation may contain further CM systems. A cocycle
annihilating its whole kernel would be a coboundary by commutativity.
Conjugation then separates distinct characters while preserving all
the columns of the same character together.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open scoped Classical

namespace Split

variable {Γ K X S C : Type} [Group Γ] [Field K] [AddCommGroup X] [Module K X]
    [CommGroup S] {L : C → Type} {π : Γ →* S} {τ : Γ →* Kˣ} {x : Γ → X}
    (D : Split π τ x L)

/-- The span of all first displacements on the pure kernel. -/
def firstSpan (K : Type) [Field K] {X : Type} [AddCommGroup X] [Module K X]
    (π : Γ →* S) (x : Γ → X) : Submodule K X := Submodule.span K (x '' (π.ker : Set Γ))

/-- Conjugation makes this span stable under the entire group. -/
theorem stable (g : Γ) {v : X} (hv : v ∈ firstSpan K π x) :
    D.act g v ∈ firstSpan K π x := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨k,hk,rfl⟩ := h
    rw [← D.conjugate g k hk]
    exact Submodule.subset_span ⟨g*k*g⁻¹,(inferInstance : π.ker.Normal).conj_mem k hk g,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-- Eliminate a finite list of competing characters by repeated conjugation differences. -/
theorem remove (a : C) {v : X} (hv : v ∈ firstSpan K π x)
    (s : Finset C) (ha : a ∉ s) : ∃ y ∈ firstSpan K π x,
      D.E y a = D.E v a ∧ ∀ b ∈ s, D.E y b = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,hv,rfl,by simp⟩
  | @insert b s _ ih =>
    obtain ⟨hab,hs⟩ : a ≠ b ∧ a ∉ s := by simpa using ha
    obtain ⟨y,hy,hey,hys⟩ := ih hs
    obtain ⟨g,hg⟩ := D.distinct a b hab
    let t := D.val a g - D.val b g
    have ht : t ≠ 0 := sub_ne_zero.mpr (fun e => hg (Units.ext e))
    let z := t⁻¹ • (D.act g y - D.val b g • y)
    have he (d : C) (j : L d) :
        D.E z d j = t⁻¹ * ((D.val d g - D.val b g) * D.E y d j) := by
      simp only [z, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply,
        D.coordinate, smul_eq_mul, sub_mul]
    refine ⟨z,Submodule.smul_mem _ _ (Submodule.sub_mem _ (D.stable g hy)
      (Submodule.smul_mem _ _ hy)),?_,?_⟩
    · funext j
      rw [he, inv_mul_cancel_left₀ ht, hey]
    · intro d hd
      funext j
      rw [he]
      rcases Finset.mem_insert.mp hd with rfl|hm
      · simp
      · simp [hys _ hm]

/-- Retain all columns of just one character. -/
theorem isolate [Fintype C] (a : C) {v : X} (hv : v ∈ firstSpan K π x) :
    D.put a (D.E v a) ∈ firstSpan K π x := by
  obtain ⟨y,hy,he,hs⟩ := D.remove a hv (Finset.univ.erase a) (by simp)
  have h : D.put a (D.E v a) = y := by
    apply D.E.injective
    funext b
    by_cases hb : b = a
    · subst b
      rw [D.put_same, he]
    · rw [D.put_other hb, hs _ (by simp [hb])]
  rw [h]
  exact hy

variable [∀ a, Fintype (L a)]

/-- Exact cohomological content needed for the repeated occurrences of each character. -/
def Independent : Prop :=
  ∀ a (b : L a → K) (u : K),
    (∀ g, ∑ j, b j * D.E (x g) a j = (D.val a g - 1) * u) → b = 0

/-- The cocycle of a combination on one character space. -/
theorem combination (a : C) (b : L a → K) (g h : Γ) :
    (∑ j, b j * D.E (x (g*h)) a j) =
      (∑ j, b j * D.E (x g) a j) + D.val a g * (∑ j, b j * D.E (x h) a j) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [D.crossed, mul_add]
  exact congrArg (_ + ·) (mul_left_comm (b j) (D.val a g) _)

/-- Vanishing on the kernel of an abelian quotient gives a coboundary
when the character is nontrivial. -/
theorem sah (a : C) (b : L a → K)
    (hz : ∀ g ∈ π.ker, ∑ j, b j * D.E (x g) a j = 0) :
    ∃ u, ∀ g, ∑ j, b j * D.E (x g) a j = (D.val a g-1)*u := by
  let v := fun g => ∑ j, b j * D.E (x g) a j
  have hv (g h) : v (g*h) = v g + D.val a g * v h := D.combination a b g h
  obtain ⟨s,hs⟩ := D.unequal a 0
  rw [zpow_zero] at hs
  have hn : D.val a s - 1 ≠ 0 := sub_ne_zero.mpr (fun e => hs (Units.ext e))
  refine ⟨v s / (D.val a s-1), fun g => ?_⟩
  have hm : (g*s)⁻¹ * (s*g) ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (π s), inv_mul_cancel]
  have h0 : v ((g*s)⁻¹ * (s*g)) = 0 := hz _ hm
  have he := hv (g*s) ((g*s)⁻¹ * (s*g))
  rw [mul_inv_cancel_left, h0, mul_zero, add_zero, hv, hv] at he
  change v g = _
  rw [← mul_div_assoc, eq_div_iff hn]
  calc
    _ = v s + D.val a s * v g - v s - v g := by ring
    _ = _ := by rw [he]; ring

/-- All first displacements occur in the span on the entire pure kernel. -/
theorem kernel_top [Fintype C] (hi : D.Independent) : firstSpan K π x = ⊤ := by
  apply D.assemble
  intro a y
  let M := (firstSpan K π x).comap (D.put a)
  change y ∈ M
  suffices he : M = ⊤ by rw [he]; exact Submodule.mem_top
  by_contra hn
  obtain ⟨f,hf,hM⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  let b : L a → K := fun j => f (Pi.single j 1)
  have hv (g : Γ) (hg : g ∈ π.ker) : ∑ j, b j * D.E (x g) a j = 0 := by
    have hx : x g ∈ firstSpan K π x := Submodule.subset_span ⟨g,hg,rfl⟩
    have hm : f (D.E (x g) a) ∈ M.map f := ⟨_,D.isolate a hx,rfl⟩
    rw [hM, Submodule.mem_bot, Elliptic.dual_row] at hm
    exact hm
  obtain ⟨u,hu⟩ := D.sah a b hv
  have hb := hi a b u hu
  apply hf
  apply LinearMap.ext
  intro v
  rw [Elliptic.dual_row]
  change (∑ j, b j * v j) = 0
  simp [hb]

end Split

end OddZeta.V3.Beta

#lint+ docBlameThm
