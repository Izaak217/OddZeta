module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticDetection
public import OddZeta.V3.GeneralMotionSymplecticBox
public import OddZeta.V3.GeneralMotionSymplecticPlace

/-! # Compact and affine independence on one symplectic factor · v3.0.0

One finite packet is used for each rectangular polynomial test.
The rational quotient, comparison field and arithmetic group can
all depend on the chosen test.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic


open Module
open scoped Classical
open Period (Powers moments OldRow PairClosed)

variable {U I J F : Type} [Fintype U] [Fintype I] [LinearOrder J] [Fintype J]
    [Field F] [Algebra F ℂ]

/-- Data of one compact plus relative test. Fixed lines and presentation
of the two comparisons are distinguished from all group-theoretic input. -/
structure Packet (x : U → ℂ) (y : Affine I J → ℂ) (N : ℕ)
    (c : Powers U N × Powers (Affine I J) N → F) where
  /-- Labels of raw compact words. -/
  D : Type
  /-- Finite list of words. -/
  [finD : Fintype D]
  /-- Degrees in the original matrix entries. -/
  degree : D → ℕ
  /-- Rational compact space. -/
  V₀ : Type
  /-- Additive structure of the rational space. -/
  [addV : AddCommGroup V₀]
  /-- Scalar structure of the rational space. -/
  [modV : Module ℚ V₀]
  /-- Rational polynomials. -/
  R : Words ℚ V₀ degree
  /-- The rational compact locus. -/
  S₀ : Set (End ℚ V₀)
  /-- Column labels for the quotient. -/
  C : Type
  /-- Finite quotient basis. -/
  [finC : Fintype C]
  /-- The rational frame, with its chosen lifts. -/
  E : Frame R S₀ C
  /-- Free coordinates and complex comparison of compact entries. -/
  cell : Cell R S₀ F N x
  /-- Numerical comparison maps of the complete endpoint rows. -/
  chart : Charts ℂ I J
  /-- The selected path columns are the given values. -/
  marked : chart.move 1 0 = y
  /-- Arithmetic group. -/
  Γ : Type
  /-- Group law. -/
  [group : Group Γ]
  /-- Arithmetic coefficient field. -/
  K : Type
  /-- Field structure. -/
  [field : Field K]
  /-- Dyadic scalar comparison. -/
  [alg : Algebra ℚ_[2] K]
  /-- Characteristic zero. -/
  [char : CharZero K]
  /-- Chosen fixed-line comparison theory. -/
  T : RowTheory Γ K
  /-- One coefficient row after compact expansion and old-field divisions. -/
  old : OldRow T (cell.expandPair E c)
  /-- Compact arithmetic translates in the quotient basis. -/
  u : Γ → C → K
  /-- Arithmetic translates of the retained paths. -/
  v : Γ → Affine I J → K
  /-- Markings and arithmetic on every finite restriction. -/
  place : ∀ H : Subgroup Γ, H.index ≠ 0 → Nonempty (Place H E old.r u v)
  /-- The compact homogeneous quotient comparison. -/
  pure : T.presented C u (E.reduced cell.W cell.base)
  /-- The relative symmetric power in the boundary-one chart. -/
  relative : T.presented (Powers (Affine I J) N) (moments N ∘ v)
    (moments N (chart.move 1 0))
  /-- Admissibility of tensoring two comparisons. -/
  pair : PairClosed T
  /-- Fixed-line criterion. -/
  fixed : T.FixedLine

variable {x : U → ℂ} {y : Affine I J → ℂ} {N : ℕ}

/-- Each packet detects every coefficient of its own rectangular test. -/
theorem Packet.detect [CharZero F] {c : Powers U N × Powers (Affine I J) N → F}
    (P : Packet x y N c)
    (hc : (∑ j, c j • (moments N x j.1 * moments N y j.2)) = 0) :
    ∀ j, c j = 0 := by
  let := P.finD
  let := P.addV
  let := P.modV
  let := P.finC
  let := P.group
  let := P.field
  let := P.alg
  let := P.char
  have h := P.relative
  rw [P.marked] at h
  apply P.cell.detect P.E P.fixed P.pair P.old P.pure h _ hc
  intro H hH
  obtain ⟨X⟩ := P.place H hH
  exact X.cyclic (P.old.cyclic H hH) N

/-- Simultaneous independence of the free compact entries and the complete
retained affine family over the field of old coefficients. -/
theorem independent [CharZero F]
    (data : ∀ N (c : Powers U N × Powers (Affine I J) N → F), Nonempty (Packet x y N c)) :
    AlgebraicIndependent F (Sum.elim x y) := by
  let : Infinite F := Infinite.of_injective (algebraMap ℚ F) (algebraMap ℚ F).injective
  apply of_pair_moments
  intro n
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨P⟩ := data n c
  exact P.detect hc
end OddZeta.V3.Symplectic

#lint+ docBlameThm
