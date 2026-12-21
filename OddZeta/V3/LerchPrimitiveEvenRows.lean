module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveFive
public import OddZeta.V3.LerchPrimitiveSuborder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact nonconstant support in the remaining even cases · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


/-- The eleven even rows, including the exceptional quadratic signs
at period fifteen. The conductor variable M is still undoubled. -/
abbrev EvenRows (p M e : ℕ) : Prop :=
  (p = 2 ∧ M = 4 ∧ e = 5) ∨
  (p = 2 ∧ M = 4 ∧ e = 15) ∨
  (p = 2 ∧ M = 8 ∧ e = 17) ∨
  (p = 2 ∧ M = 12 ∧ e = 13) ∨
  (p = 2 ∧ M = 12 ∧ e = 65) ∨
  (p = 2 ∧ M = 20 ∧ e = 41) ∨
  (p = 2 ∧ M = 20 ∧ e = 123) ∨
  (p = 3 ∧ M = 4 ∧ e = 5) ∨
  (p = 3 ∧ M = 4 ∧ e = 15) ∨
  (p = 3 ∧ M = 8 ∧ e = 41) ∨
  (p = 5 ∧ M = 4 ∧ e = 13)

/-- An ordinary character or a conductor with the full power of two
in the common conductor. -/
abbrev EvenSupport (M m : ℕ) : Prop :=
  m = 1 ∨ (2 ∣ m ∧ m ∣ M ∧ ¬m ∣ M / 2)

variable {V P : Type} [AddCommGroup V] [Module ℂ V] {J : Finset Index} {D : Places V P}
    {p M e : ℕ}

/-- The last split row has already been eliminated by the fifth-order
profile average. -/
theorem Failure.even_rows (R : Failure J D.v) (H : Ordinary.Archimedean D)
    (A : Supply J D.v) : EvenRows R.q.val R.M R.e := by
  have ht := (R.remaining H A).2
  have hn : ¬(R.q.val = 5 ∧ R.M = 5 ∧ R.e = 11) := by
    rintro ⟨hp,hm,he⟩
    have hc : R.e.Coprime (2 * R.M) := by rw [hm,he]; decide
    obtain ⟨C,S,hw⟩ := R.solution H hc
    have haux {e M Q : ℕ} [NeZero e] [NeZero Q] {I : Type} [Fintype I]
        {x : I → Index} {c : I → ℂ} (B : Band J R.q e M Q x c) (C : Chart e (2*M) Q)
        (S : C.Solution R.q) (hw : S.w = B.w) (he : e = 11) (hm : M = 5) : False := by
      subst e M
      exact B.no_split C S hw hp
    exact haux R.B C S hw he hm
  unfold EvenRows
  rcases ht with ⟨hp,⟨hM,he|he⟩ | ⟨hM,he⟩ | ⟨hM,he|he⟩ | ⟨hM,he|he⟩⟩ |
    ⟨hp,⟨hM,he|he⟩ | ⟨hM,he⟩⟩ | ⟨hp,⟨hM,he⟩ | ⟨hM,he⟩⟩
  · left
    exact ⟨hp,hM,he⟩
  · right
    left
    exact ⟨hp,hM,he⟩
  · right; right
    left
    exact ⟨hp,hM,he⟩
  · right; right; right
    left
    exact ⟨hp,hM,he⟩
  · right; right; right; right
    left
    exact ⟨hp,hM,he⟩
  · right; right; right; right; right
    left
    exact ⟨hp,hM,he⟩
  · right; right; right; right; right; right
    left
    exact ⟨hp,hM,he⟩
  · right; right; right; right; right; right; right
    left
    exact ⟨hp,hM,he⟩
  · right; right; right; right; right; right; right; right
    left
    exact ⟨hp,hM,he⟩
  · right; right; right; right; right; right; right; right; right
    left
    exact ⟨hp,hM,he⟩
  · right; right; right; right; right; right; right; right; right; right
    exact ⟨hp,hM,he⟩
  · exact (hn ⟨hp,hM,he⟩).elim

set_option maxRecDepth 4096 in
/-- Exact finite suborder check. The only potentially excluded orders
are four under eight, three under twelve and five under twenty. -/
theorem EvenRows.support (h : EvenRows p M e) :
    M ≤ 20 ∧ ∀ f : Fin 21, f.val ∣ M → (f.val % 2 = 1 ∨ 4 ∣ f.val) →
      (3 ≤ f.val → M ∣ 4 * f.val → ¬(p ^ f.val - 1).Coprime e) →
        EvenSupport M f.val := by
  rcases h with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ <;> decide +kernel

/-- All nonconstant characters in a remaining band have the full
two-primary conductor. -/
theorem Failure.even_support (R : Failure J D.v) (A : Supply J D.v)
    (h : EvenRows R.q.val R.M R.e) (i : R.I) : EvenSupport R.M (R.x i).f := by
  have hf := R.B.divides i
  have hp : 0 < R.M := by
    have ht := R.residue_pos.out
    omega
  have hle := (Nat.le_of_dvd hp hf).trans h.support.1
  have hr : (R.x i).f ∈ orders (2 * R.e) R.B.w := by
    rw [R.B.orders_eq]
    exact mem_image_of_mem _ (mem_univ i)
  have ha := admissible (2 * R.e) R.x R.c hr
  rw [Nat.odd_iff] at ha
  exact h.support.2 ⟨(R.x i).f,by omega⟩ hf ha (R.shared_factor A i)

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
