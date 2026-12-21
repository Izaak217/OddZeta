module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerFields
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerMiddle · v3.0.0

The middle slot in even degree. Its logarithmic value is over the
coefficient field and its reciprocal coefficient is zero.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


variable {B : IntermediateField ℚ ℂ}

/-- The rotation in the middle slot is the negative real rotation. -/
theorem root_middle (k : Slot q) (hk : 2*index k = q) : root k = -1 := by
  have h : root k ^ 2 = 1 ^ 2 := by
    rw [one_pow,root,← pow_mul,mul_comm (index k),hk]
    exact (Complex.isPrimitiveRoot_exp q (level_pos k).ne').pow_eq_one
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (root_ne_one k)

/-- In this slot the branch constant in reciprocity vanishes. -/
theorem log_middle (k : Slot q) (hk : 2*index k = q) :
    Complex.log (-root k) = 0 := by rw [root_middle k hk,neg_neg,Complex.log_one]

/-- The middle compact column never contributes a bilinear product. -/
theorem weight_middle (k a : Slot q) (ha : 2*index a = q) : weight k a = 0 := by
  have h : (2:ℂ)*index a = q := by exact_mod_cast ha
  rw [weight,← h]
  ring

/-- Derivative of the elementary compact primitive, including at the
lower endpoint. -/
theorem arcsin_deriv (a : Slot q) (ha : 2*index a = q) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (fun u => arcsin (u ^ index a) / index a) (first a x) x := by
  have hm := (index_bounds a).1
  have hu := pow_nonneg hx.1 (index a)
  have hv := pow_lt_one₀ hx.1 hx.2 hm.ne'
  have h := ((Real.hasDerivAt_arcsin (by linarith : x ^ index a ≠ -1)
    hv.ne).comp (h := fun u : ℝ => u ^ index a) x ((hasDerivAt_id' x).pow (index a))).div_const (index a:ℝ)
  change HasDerivAt (fun u => arcsin (u ^ index a) / index a)
    (1 / √(1-(x^index a)^2) * ((index a:ℝ)*x^(index a-1)*1) / index a) x at h
  convert h using 1
  rw [first,Y,← pow_mul,mul_comm (index a) 2,ha,show index a - 1 = a.val by simp [index]]
  have hn : (index a:ℝ) ≠ 0 := by positivity
  field_simp

/-- Explicit integral of the omitted compact column. -/
theorem I_middle (a : Slot q) (ha : 2*index a = q) (hs : s ∈ Ioo (0:ℝ) 1) :
    I a s = arcsin (s ^ index a) / index a := by
  rw [I,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx => arcsin_deriv a ha (interior hs hx)) (first_integrable a hs),
    zero_pow (index_bounds a).1.ne',arcsin_zero,zero_div,sub_zero]

/-- The principal logarithm of the point on the upper unit quarter-circle
is precisely the inverse sine multiplied by the imaginary unit. -/
theorem log_arcsin (hx : x ∈ Ico (0:ℝ) 1) :
    Complex.log ((√(1-x^2):ℂ)+(x:ℂ)*Complex.I) = (arcsin x:ℂ)*Complex.I := by
  have h := arcsin_mem_Icc x
  have he : Complex.exp ((arcsin x:ℂ)*Complex.I) =
      (√(1-x^2):ℂ)+(x:ℂ)*Complex.I := by
    rw [Complex.exp_ofReal_mul_I,cos_arcsin,sin_arcsin (by linarith [hx.1]) hx.2.le]
  rw [← he]
  apply Complex.log_exp <;> simp <;> linarith [h.1,h.2,Real.pi_pos]

/-- Every elementary compact value at an algebraic endpoint belongs to
the field containing algebraic numbers and their logarithms. -/
theorem I_middle_mem (a : Slot q) (ha : 2*index a = q) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (hs : s ∈ Ioo (0:ℝ) 1) (hb : (s:ℂ) ∈ algebraicClosure ℚ ℂ) :
    (I a s:ℂ) ∈ B := by
  let A := algebraicClosure ℚ ℂ
  have hm := (index_bounds a).1
  have hx : s ^ index a ∈ Ico (0:ℝ) 1 :=
    ⟨pow_nonneg hs.1.le _,pow_lt_one₀ hs.1.le hs.2 hm.ne'⟩
  have hi : Complex.I ∈ A := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [Complex.I_sq]
    exact mem_algebraicClosure_iff.mp (A.neg_mem A.one_mem)
  have hu : ((s ^ index a:ℝ):ℂ) ∈ A := by rw [Complex.ofReal_pow]; exact A.pow_mem hb (index a)
  have hv : (√(1-(s^index a)^2):ℂ)+((s ^ index a:ℝ):ℂ)*Complex.I ∈ A :=
    A.add_mem (Y_mem (by decide : 0 < 2) hx hu) (A.mul_mem hu hi)
  have hn : (√(1-(s^index a)^2):ℂ)+((s ^ index a:ℝ):ℂ)*Complex.I ≠ 0 := by
    have hh := Y_pos (by decide : 0 < 2) hx
    intro h
    apply hh.ne'
    simpa only [Y,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,
      neg_zero,add_zero,Complex.zero_re] using congrArg Complex.re h
  have h := hlog _ hv hn
  rw [log_arcsin hx] at h
  rw [I_middle a ha hs,Complex.ofReal_div,Complex.ofReal_natCast]
  exact B.div_mem (by simpa [Complex.I_ne_zero] using B.div_mem h (hB hi))
    (B.natCast_mem _)


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
