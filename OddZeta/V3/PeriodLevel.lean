module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodLevelPlace
public import OddZeta.V3.LevelMotionNumerical
public import OddZeta.V3.PeriodOldRow



/-! # Independence at every integral level · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion


open Finset Period
open scoped Classical
variable {I : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    [Fintype I] [∀ i, Fintype (J i)] {t : ∀ i, J i → ℝ}
    {B : IntermediateField ℚ ℂ}

/-- Relative comparisons for one finite coefficient list. No
independence of the new period values is assumed. -/
structure Packet (q : I → ℕ) (t : ∀ i, J i → ℝ) (N : ℕ)
    (c : Powers (Affine q J) N → B) where
  /-- Arithmetic group. -/
  Γ : Type
  /-- Group law. -/
  [group : Group Γ]
  /-- The dyadic comparison field. -/
  K : Type
  /-- Field structure. -/
  [field : Field K]
  /-- The dyadic embedding. -/
  [alg : Algebra ℚ_[2] K]
  /-- Characteristic zero. -/
  [char : CharZero K]
  /-- An algebraically closed field for eigenvectors. -/
  [closed : IsAlgClosed K]
  /-- Rows admitted by the fixed line test. -/
  T : RowTheory Γ K
  /-- A finite tensor row for all coefficients together. -/
  old : OldRow T c
  /-- Étale readings of the marked paths. -/
  v : Γ → Affine q J → K
  /-- The point criterion and good place data on each finite restriction. -/
  place : ∀ H : Subgroup Γ, H.index ≠ 0 → Nonempty (Place H old.r v)
  /-- The complex comparison matrices. -/
  V : Evaluation q t
  /-- Joined symmetric power of the marked paths. -/
  comparison : T.presented (Powers (Affine q J) N) (moments N ∘ v) (moments N (V.C.move 1 0))
  /-- The tensor rule. -/
  pair : PairClosed T
  /-- The fixed line test on finite restrictions. -/
  fixed : T.FixedLine

/-- Every relation between retained moments has zero coefficients. -/
theorem Packet.detect {N : ℕ} {c : Powers (Affine q J) N → B} (A : Packet q t N c)
    (hq : ∀ i, 3 ≤ q i)
    (hc : (∑ i, c i • moments N (readValues q t) i) = 0) : ∀ i, c i = 0 := by
  let := A.group
  let := A.field
  let := A.alg
  let := A.char
  let := A.closed
  have hp := A.comparison
  rw [A.V.column] at hp
  refine A.old.affine A.fixed A.pair (v := A.v) hp ?_ hc
  intro H hH
  obtain ⟨P⟩ := A.place H hH
  exact P.lift hq N

/-- All retained incomplete integrals are jointly independent. -/
theorem independent (hq : ∀ i, 3 ≤ q i)
    (data : ∀ N (c : Powers (Affine q J) N → B), Nonempty (Packet q t N c)) :
    AlgebraicIndependent B (readValues q t) := by
  let : Infinite B := Infinite.of_injective (algebraMap ℚ B) (algebraMap ℚ B).injective
  apply of_moments
  intro N
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨A⟩ := data N c
  exact A.detect hq hc

end OddZeta.V3.LevelMotion

#lint+ docBlameThm
