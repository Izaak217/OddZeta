module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerReciprocity
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerFields · v3.0.0

Field-level form of the reciprocal identity. The base needs
only the indicated algebraic numbers and principal logarithms.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


variable {B : IntermediateField ℚ ℂ}

/-- Every rotation is an algebraic scalar. -/
theorem root_mem (k : Slot q) : root k ∈ algebraicClosure ℚ ℂ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (level_pos k)
  rw [root_pow]
  exact mem_algebraicClosure_iff.mp (algebraicClosure ℚ ℂ).one_mem

/-- Positive ordinates at algebraic endpoints are algebraic. -/
theorem Y_mem (hq : 0 < q) (ht : t ∈ Ico (0:ℝ) 1)
    (ha : (t:ℂ) ∈ algebraicClosure ℚ ℂ) : (Y q t:ℂ) ∈ algebraicClosure ℚ ℂ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [← Complex.ofReal_pow,Y_sq hq ht,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
  let A := algebraicClosure ℚ ℂ
  exact mem_algebraicClosure_iff.mp (A.sub_mem A.one_mem (A.pow_mem ha q))

/-- The coefficient in each bilinear product already belongs to the
field of algebraic numbers. -/
theorem weight_mem (k a : Slot q) : weight k a ∈ algebraicClosure ℚ ℂ := by
  let A := algebraicClosure ℚ ℂ
  exact A.mul_mem (A.sub_mem (A.natCast_mem (index a))
    (A.div_mem (A.natCast_mem q) (by exact_mod_cast A.natCast_mem 2)))
    (A.pow_mem (root_mem k) (index a))

/-- The single-variable logarithmic term belongs to the prescribed
coefficient field. -/
theorem L_mem (hq : 0 < q) (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 →
    Complex.log z ∈ B) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : (t:ℂ) ∈ algebraicClosure ℚ ℂ) : (L q t:ℂ) ∈ B := by
  let A := algebraicClosure ℚ ℂ
  have hp := Y_pos hq (show t ∈ Ico (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)
  have h : 0 < 2/(1+Y q t) := by positivity
  have hc : ((2/(1+Y q t):ℝ):ℂ) ∈ A := by
    push_cast
    exact A.div_mem (by exact_mod_cast A.natCast_mem 2)
      (A.add_mem A.one_mem (Y_mem hq ⟨ht.1.le,ht.2⟩ ha))
  rw [L,correction,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_log ht.1.le,
    Complex.ofReal_log h.le]
  refine B.add_mem (hlog _ ha (Complex.ofReal_ne_zero.mpr ht.1.ne')) (B.mul_mem ?_
    (hlog _ hc (Complex.ofReal_ne_zero.mpr h.ne')))
  push_cast
  exact B.div_mem (by exact_mod_cast B.natCast_mem 2) (B.natCast_mem q)

/-- Reversal with inverse rotation is recovered by field operations
from the chosen orientation and the compact entries. -/
theorem reciprocal_mem (k : Slot q) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : (s:ℂ) ∈ algebraicClosure ℚ ℂ) (hb : (t:ℂ) ∈ algebraicClosure ℚ ℂ)
    (his : ∀ a : Slot q, (I a s:ℂ) ∈ B) (hit : ∀ a : Slot q, (I a t:ℂ) ∈ B)
    (hj : J k s t ∈ B) : J (opposite k) t s ∈ B := by
  rw [← sub_sub_cancel (J k s t) (J (opposite k) t s),reciprocity k hs ht]
  apply B.sub_mem hj
  exact B.add_mem (B.sub_mem (B.sub_mem (L_mem (level_pos k) hlog hs ha)
    (L_mem (level_pos k) hlog ht hb))
    (hlog _ ((algebraicClosure ℚ ℂ).neg_mem (root_mem k)) (neg_ne_zero.mpr (root_ne_zero k))))
    (B.sum_mem (fun a _ => B.mul_mem (hB (weight_mem k a)) (B.mul_mem (his _) (hit _))))


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
