module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionAvailable
public import OddZeta.V3.EllipticRank
import Mathlib.Tactic.Ring

/-! # Split compact characters and the pure kernel · v3.0.0

The same reduced fraction may label many endpoint coordinates.
Only the different character spaces are separated by conjugation.
Within each such space all point columns are kept together. A
relation on the pure kernel descends to a cocycle on the abelian
pure image and is therefore a coboundary.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open scoped Classical

variable {Γ K X S C : Type} [Group Γ] [Field K] [AddCommGroup X] [Module K X]
    [CommGroup S] {L : C → Type}

/-- A decomposition by compact character, with repeated occurrences
indexed by `L a` and a common abelian pure representation `π`. -/
structure Split (π : Γ →* S) (τ : Γ →* Kˣ) (x : Γ → X) (L : C → Type) where
  /-- Regroup columns carrying the same compact character. -/
  E : X ≃ₗ[K] (∀ a, L a → K)
  /-- The individual first-weight characters. -/
  χ : C → Γ →* Kˣ
  /-- The compact lines are trivial on the full pure kernel. -/
  pure : ∀ g ∈ π.ker, ∀ a, χ a g = 1
  /-- Distinct compact characters are separated by an arithmetic element. -/
  distinct : ∀ a b, a ≠ b → ∃ g, χ a g ≠ χ b g
  /-- No compact character is an integral Tate power. -/
  unequal : ∀ a, ∀ k : ℤ, ∃ g, χ a g ≠ τ g ^ k
  /-- Compact endpoint displacements on the whole group. -/
  crossed : ∀ g h a j, E (x (g*h)) a j = E (x g) a j + χ a g * E (x h) a j

namespace Split

variable {π : Γ →* S} {τ : Γ →* Kˣ} {x : Γ → X} (D : Split π τ x L)

/-- The character value as a scalar. -/
def val (a : C) (g : Γ) : K := D.χ a g

/-- The induced linear action in the original coordinates. -/
def act : Γ →* Module.End K X where
  toFun g :=
    { toFun := fun v => D.E.symm (fun a j => D.val a g * D.E v a j)
      map_add' := by
        intro v w
        apply D.E.injective
        rw [map_add, map_add, D.E.apply_symm_apply, D.E.apply_symm_apply, D.E.apply_symm_apply]
        funext a j
        exact mul_add _ _ _
      map_smul' := by
        intro t v
        apply D.E.injective
        simp only [RingHom.id_apply, map_smul, D.E.apply_symm_apply]
        funext a j
        exact mul_left_comm _ _ _ }
  map_one' := by
    apply LinearMap.ext
    intro v
    apply D.E.injective
    simp [val]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    apply D.E.injective
    simp [val, mul_apply_eq_comp, mul_assoc]

/-- Coordinate formula on each character block. -/
theorem coordinate (g : Γ) (v : X) (a : C) (j : L a) :
    D.E (D.act g v) a j = D.val a g * D.E v a j := by
  change D.E (D.E.symm (fun b k => D.val b g * D.E v b k)) a j = _
  rw [D.E.apply_symm_apply]

include D in
/-- The pure kernel acts by translations. -/
theorem add {g : Γ} (hg : g ∈ π.ker) (h : Γ) : x (g*h) = x g + x h := by
  apply D.E.injective
  funext a j
  rw [D.crossed, D.pure _ hg, map_add]
  simp

/-- Conjugation on those translations is by the split action. -/
theorem conjugate (g h : Γ) (hh : h ∈ π.ker) :
    x (g*h*g⁻¹) = D.act g (x h) := by
  have he := D.add ((inferInstance : π.ker.Normal).conj_mem h hh g) g
  rw [inv_mul_cancel_right] at he
  apply D.E.injective
  funext a j
  have hp := congrFun (congrFun (congrArg D.E he) a) j
  rw [D.crossed, map_add, Pi.add_apply, Pi.add_apply, add_comm (D.E (x g) a j)] at hp
  rw [D.coordinate]
  exact (add_right_cancel hp).symm

/-- The inclusion of one entire character block. -/
def put (a : C) : (L a → K) →ₗ[K] X :=
  D.E.symm.toLinearMap.comp (LinearMap.single K (fun b => L b → K) a)

/-- Evaluation on the specified character. -/
theorem put_same (a : C) (v : L a → K) : D.E (D.put a v) a = v := by
  simp [put]

/-- No occurrence in another character block. -/
theorem put_other {a b : C} (hab : b ≠ a) (v : L a → K) : D.E (D.put a v) b = 0 := by
  simp [put, Pi.single_eq_of_ne hab]

/-- The action on an isolated character block is by that scalar. -/
theorem eigen (a : C) (v : L a → K) (g : Γ) :
    D.act g (D.put a v) = D.val a g • D.put a v := by
  apply D.E.injective
  funext b j
  rw [D.coordinate, map_smul]
  by_cases h : b = a
  · subst b; rfl
  · simp [D.put_other h]

/-- Assemble a spanning family from the complete character blocks. -/
theorem assemble [Fintype C] (W : Submodule K X) (h : ∀ a y, D.put a y ∈ W) : W = ⊤ := by
  apply top_unique
  intro v _
  have he : v = ∑ a, D.put a (D.E v a) := by
    apply D.E.injective
    rw [map_sum]
    have hs (a : C) : D.E (D.put a (D.E v a)) = Pi.single a (D.E v a) := by simp [put]
    simp only [hs, Finset.univ_sum_single]
  rw [he]
  exact W.sum_mem fun a _ => h a _

/-- Distinction from every Tate character rules out the corresponding graded quotient. -/
theorem nonTate [Fintype C] : NonTate D.act τ := by
  intro k W h
  apply D.assemble
  intro a y
  obtain ⟨g,hg⟩ := D.unequal a k
  have hn : D.val a g - ((τ g ^ k : Kˣ) : K) ≠ 0 := sub_ne_zero.mpr (fun e => hg (Units.ext e))
  have hm := h g (D.put a y)
  rw [D.eigen, ← sub_smul] at hm
  simpa only [inv_smul_smul₀ hn] using W.smul_mem (D.val a g - ((τ g ^ k : Kˣ) : K))⁻¹ hm

end Split

end OddZeta.V3.Beta

#lint+ docBlameThm
