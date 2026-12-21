module

import Batteries.Tactic.Lint
public import OddZeta.V3.CMWeights
public import OddZeta.V3.PeriodOldRow



/-! # Independence of the two CM periods · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM

open Period Finset
variable {I : Type} [Fintype I] {B : IntermediateField ℚ ℂ}

/-- Realization data for one finite coefficient list. Arithmetic
bases can be chosen independently of the de Rham columns. -/
structure Packet (l : I → ℤ × ℤ) (v : I → ℂ) (c : I → B) where
  /-- Arithmetic group, after defining all endomorphisms. -/
  Γ : Type
  /-- Group law. -/
  [group : Group Γ]
  /-- Dyadic comparison field. -/
  K : Type
  /-- Field structure. -/
  [field : Field K]
  /-- Characteristic zero. -/
  [char : CharZero K]
  /-- Admissible comparisons. -/
  T : RowTheory Γ K
  /-- The coefficient row. -/
  old : OldRow T c
  /-- Triangular weight basis. -/
  [order : LinearOrder old.B]
  /-- Powers of the Tate character. -/
  w : old.B → ℤ
  /-- CM and Tate characters. -/
  L : Lines Γ K
  /-- Matrix action in the chosen basis. -/
  flag : Flag old.r (L.diag w)
  /-- Unramified CM and Tate data at 5. -/
  five : ∀ H : Subgroup Γ, H.index ≠ 0 → Nonempty (L.Probe H 5)
  /-- Unramified CM and Tate data at 7. -/
  seven : ∀ H : Subgroup Γ, H.index ≠ 0 → Nonempty (L.Probe H 7)
  /-- The sum of pure powers and their conjugates. -/
  compared : T.presented I (fun g i => L.chi l i g) v
  /-- Tensor closure. -/
  pair : PairClosed T
  /-- The fixed line test. -/
  fixed : T.FixedLine

/-- Independence of each finite signed block over the old field. -/
theorem block {l : I → ℤ × ℤ} (hl : Function.Injective l) {v : I → ℂ}
    (h : ∀ c : I → B, Nonempty (Packet l v c)) : LinearIndependent B v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨D⟩ := h c
  let := D.group
  let := D.field
  let := D.char
  let := D.order
  refine D.old.detect D.fixed D.pair D.compared ?_ hc
  intro H hH
  obtain ⟨P⟩ := D.five H hH
  obtain ⟨Q⟩ := D.seven H hH
  exact Lines.cyclic P Q hl D.flag (D.old.cyclic H hH)

/-- A finite sum of rational CM projectors containing every required
holomorphic column. Both signs may occur. -/
structure Cover (B : IntermediateField ℚ ℂ) (x : Fin 2 → ℂ) (N : ℕ) where
  /-- The columns, including conjugates. -/
  I : Type
  /-- Finite dimension. -/
  [finite : Fintype I]
  /-- Signed exponents. -/
  l : I → ℤ × ℤ
  /-- No repetitions. -/
  distinct : Function.Injective l
  /-- The complex row. -/
  v : I → ℂ
  /-- Holomorphic columns. -/
  e : Powers (Fin 2) N ↪ I
  /-- Their period values. -/
  eval : v ∘ e = moments N x
  /-- Comparison data on this sum. -/
  data : ∀ c : I → B, Nonempty (Packet l v c)

/-- The two CM periods are independent simultaneously over the preceding field. -/
theorem independent (x : Fin 2 → ℂ) (data : ∀ N, Nonempty (Cover B x N)) :
    AlgebraicIndependent B x := by
  let : Infinite B := Infinite.of_injective (algebraMap ℚ B) (algebraMap ℚ B).injective
  apply of_moments
  intro N
  obtain ⟨D⟩ := data N
  let := D.finite
  rw [← D.eval]
  exact (block D.distinct D.data).comp D.e D.e.injective

end OddZeta.V3.CM

#lint+ docBlameThm
