module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerOddPolar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerOddSum · v3.0.0

Evaluation of the odd rotations by a single logarithm of a positive
algebraic number.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


variable {B : IntermediateField ℚ ℂ}

/-- The coefficient inside the single real logarithm in (5). -/
def oddRatio (q m : ℕ) (s t : ℝ) : ℝ :=
  (A (t^m) (s^m)-Y q t)/(A (t^m) (s^m)+Y q t) * ((1+Y q t)/(1-Y q t))

/-- All logarithms combine with no change of branch. -/
theorem log_ratio (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1) :
    oddPrimitive t s - oddPrimitive t 0 =
      Real.log ((A t s-Y 2 t)/(A t s+Y 2 t) * ((1+Y 2 t)/(1-Y 2 t))) := by
  obtain ⟨ha,hb⟩ := A_pos ht (show s ∈ Ico (0:ℝ) 1 from ⟨hs.1.le,hs.2⟩)
  have hc : 0 < 1-Y 2 t ∧ 0 < 1+Y 2 t := by
    simpa [A] using A_pos ht (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,one_pos⟩)
  have he : A t 0 = 1 := by simp [A]
  rw [oddPrimitive,oddPrimitive,he,
    Real.log_mul (div_pos ha hb).ne' (div_pos hc.2 hc.1).ne',
    Real.log_div ha.ne' hb.ne',Real.log_div hc.2.ne' hc.1.ne']
  ring

/-- The exact odd-rotation identity in both diagonal and off-diagonal cases. -/
theorem odd_log_sum {m : ℕ} (hq : 2*m = q) (hm : 0 < m)
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∑ k ∈ oddRotations q, J k s t = (Real.log (oddRatio q m s t):ℂ) := by
  rw [odd_sum_integral hq hm hs ht,← Complex.ofReal_sub,
    log_ratio (pow_interior hm ht) (pow_interior hm hs),Y_double hq,oddRatio]

/-- The primitive at an algebraic argument uses only logarithms of
nonzero algebraic numbers. -/
theorem primitive_mem
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : (s:ℂ) ∈ algebraicClosure ℚ ℂ) (hb : (t:ℂ) ∈ algebraicClosure ℚ ℂ) :
    (oddPrimitive t s:ℂ) ∈ B := by
  let F := algebraicClosure ℚ ℂ
  have hy := Y_mem (by decide : 0 < 2) (show t ∈ Ico (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩) hb
  have hc : (A t s:ℂ) ∈ F := by
    unfold A
    push_cast
    exact F.add_mem F.one_mem (F.div_mem (F.mul_mem hb ha)
      (F.add_mem F.one_mem (Y_mem (by decide : 0 < 2) hs ha)))
  obtain ⟨hu,hv⟩ := A_pos ht hs
  rw [oddPrimitive,Complex.ofReal_sub,Complex.ofReal_log hu.le,Complex.ofReal_log hv.le]
  apply B.sub_mem
  · exact hlog _ (by rw [Complex.ofReal_sub]; exact F.sub_mem hc hy)
      (Complex.ofReal_ne_zero.mpr hu.ne')
  exact hlog _ (by rw [Complex.ofReal_add]; exact F.add_mem hc hy)
    (Complex.ofReal_ne_zero.mpr hv.ne')

/-- The odd sum is a constant over every base containing logarithms
of nonzero algebraic numbers. -/
theorem odd_sum_mem (hq : Even q) (hp : 0 < q)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : (s:ℂ) ∈ algebraicClosure ℚ ℂ) (hb : (t:ℂ) ∈ algebraicClosure ℚ ℂ) :
    (∑ k ∈ oddRotations q, J k s t) ∈ B := by
  obtain ⟨m,he⟩ := hq
  have hq : 2*m = q := by omega
  have hm : 0 < m := by omega
  have ht' := pow_interior hm ht
  have hs' := pow_interior hm hs
  let F := algebraicClosure ℚ ℂ
  have ha' : ((s^m:ℝ):ℂ) ∈ F := by rw [Complex.ofReal_pow]; exact F.pow_mem ha m
  have hb' : ((t^m:ℝ):ℂ) ∈ F := by rw [Complex.ofReal_pow]; exact F.pow_mem hb m
  rw [odd_sum_integral hq hm hs ht]
  exact B.sub_mem (primitive_mem hlog ⟨hs'.1.le,hs'.2⟩ ht' ha' hb')
    (primitive_mem hlog ⟨le_rfl,one_pos⟩ ht' (by rw [Complex.ofReal_zero]; exact F.zero_mem) hb')


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
