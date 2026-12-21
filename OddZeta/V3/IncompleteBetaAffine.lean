module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaParts
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational units and algebraic corrections at a fixed endpoint · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


variable {z w v : ℂ} {t : ℝ}

/-- Two entries differ by a nonzero rational multiplier and an algebraic term. -/
def Affine (z w : ℂ) : Prop :=
  ∃ c : ℚ, c ≠ 0 ∧ ∃ d : ℂ, d ∈ algebraicClosure ℚ ℂ ∧ z = (c : ℂ) * w + d

/-- Zero shifts. -/
theorem Affine.refl (z : ℂ) : Affine z z :=
  ⟨1,one_ne_zero,0,zero_mem _,by simp⟩

/-- Consecutive shifts retain the precise rational multiplier. -/
theorem Affine.trans (h : Affine z w) (g : Affine w v) : Affine z v := by
  obtain ⟨c,hc,d,hd,he⟩ := h
  obtain ⟨e,he',f,hf,hg⟩ := g
  let A := algebraicClosure ℚ ℂ
  refine ⟨c*e,mul_ne_zero hc he',(c:ℂ)*f+d,A.add_mem
    (A.mul_mem (SubfieldClass.ratCast_mem A c) hf) hd,?_⟩
  rw [he,hg,Rat.cast_mul]
  ring

/-- A nonzero rational shift multiplier can be reversed. -/
theorem Affine.symm (h : Affine z w) : Affine w z := by
  obtain ⟨c,hc,d,hd,he⟩ := h
  let A := algebraicClosure ℚ ℂ
  refine ⟨c⁻¹,inv_ne_zero hc,-(c:ℂ)⁻¹*d,
    A.mul_mem (A.neg_mem (A.inv_mem (SubfieldClass.ratCast_mem A c))) hd,?_⟩
  rw [he,Rat.cast_inv,mul_add,inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hc),neg_mul]
  ring

/-- Membership in a field containing the algebraic numbers passes through
both directions of every shift. -/
theorem Affine.mem_iff (h : Affine z w) {B : IntermediateField ℚ ℂ}
    (hB : algebraicClosure ℚ ℂ ≤ B) : z ∈ B ↔ w ∈ B := by
  have aux {x y : ℂ} (g : Affine x y) (hy : y ∈ B) : x ∈ B := by
    obtain ⟨c,_,d,hd,he⟩ := g
    rw [he]
    exact B.add_mem (B.mul_mem (SubfieldClass.ratCast_mem B _) hy) (hB hd)
  exact ⟨aux h.symm,aux h⟩

/-- The chosen real rational power of a nonnegative algebraic number
is algebraic, also for a negative exponent. -/
theorem rpow_mem (ht : 0 ≤ t) (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) (a : ℚ) :
    ((t ^ (a : ℝ) : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero a.den_ne_zero)
  rw [← Complex.ofReal_pow,← rpow_mul_natCast ht,Rat.cast_def,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr a.den_ne_zero),rpow_intCast,
    Complex.ofReal_zpow]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).toSubfield.zpow_mem ht' _)

/-- The boundary correction belongs to the algebraic numbers at every
algebraic endpoint strictly between zero and one. -/
theorem boundary_mem (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) (a b : ℚ) :
    (boundary (a : ℝ) (b : ℝ) t : ℂ) ∈ algebraicClosure ℚ ℂ := by
  let A := algebraicClosure ℚ ℂ
  rw [boundary,Complex.ofReal_mul]
  refine A.mul_mem (rpow_mem ht.1.le ht' a) (rpow_mem (sub_nonneg.mpr ht.2.le) ?_ b)
  rw [Complex.ofReal_sub,Complex.ofReal_one]
  exact A.sub_mem A.one_mem ht'

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
