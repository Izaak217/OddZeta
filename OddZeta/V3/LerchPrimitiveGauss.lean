module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveQuadratic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit quadratic Gauss sums for the odd-prime sign action · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Ordinary

variable {p d : ℕ} [Fact p.Prime] {σ : Gamma}

/-- The standard additive phase with algebraic coefficients. -/
def algPhase (p : ℕ) [NeZero p] : AddChar (ZMod p) AlgNumbers :=
  ⟨ph, ph_zero p, ph_add⟩

/-- The algebraic additive phase is primitive. -/
theorem algPhase_primitive (p : ℕ) [NeZero p] : (algPhase p).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro a ha
  exact ph_injective ((show ph a = 1 from ha).trans (ph_zero p).symm)

/-- The ordinary quadratic character with values in the algebraic
coefficient field. -/
def algQuadratic (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) AlgNumbers :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom AlgNumbers)

/-- The ordinary (unnormalized) quadratic Gauss sum. -/
def oddGauss (p : ℕ) [Fact p.Prime] : AlgNumbers := gaussSum (algQuadratic p) (algPhase p)

/-- The sign of the square is positive exactly at one modulo four. -/
theorem gauss_square (hp : p ≠ 2) :
    oddGauss p ^ 2 = if p % 4 = 3 then -(p : AlgNumbers) else p := by
  have hf : ringChar (ZMod p) ≠ 2 := by rw [ringChar_zmod_n]; exact hp
  have hn : algQuadratic p ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (show Function.Injective (Int.castRingHom AlgNumbers)
      from Int.cast_injective)).mpr (quadraticChar_ne_one hf)
  have hq : (algQuadratic p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  rw [oddGauss,gaussSum_sq hn hq (algPhase_primitive p), ZMod.card]
  change (quadraticChar (ZMod p) (-1) : AlgNumbers) * p = _
  by_cases h : p % 4 = 3
  · have hu : quadraticChar (ZMod p) (-1) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr
        (by rw [FiniteField.isSquare_neg_one_iff, ZMod.card]; exact not_not.mpr h)
    rw [hu, Int.cast_neg, Int.cast_one, neg_one_mul, ite_eq_left h]
  · have hu : quadraticChar (ZMod p) (-1) = 1 :=
      (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
        (by rw [FiniteField.isSquare_neg_one_iff, ZMod.card]; exact h)
    rw [hu, Int.cast_one, one_mul, ite_eq_right h]

/-- The Galois action on the phases multiplies the sum by the corresponding
quadratic character. -/
theorem gauss_action (h : Multiplier σ p d) (a : (ZMod p)ˣ)
    (ha : (d : ZMod p) = a.val) :
    σ (oddGauss p) = (quadraticChar (ZMod p) a.val : AlgNumbers) * oddGauss p := by
  have hq : (algQuadratic p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have he : σ (oddGauss p) = gaussSum (algQuadratic p) ((algPhase p).mulShift a.val) := by
    rw [oddGauss,gaussSum,map_sum,gaussSum]
    refine sum_congr rfl fun i _ => ?_
    change σ ((quadraticChar (ZMod p) i : AlgNumbers) * ph i) =
      (quadraticChar (ZMod p) i : AlgNumbers) * ph (a.val * i)
    rw [map_mul, map_intCast,h i,ha,mul_comm i]
  rw [he,gaussSum_mulShift_eq,hq.inv]
  rfl

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
