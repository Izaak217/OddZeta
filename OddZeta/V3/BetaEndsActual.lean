module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsQuadratic
public import OddZeta.V3.BetaEulerFields
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsActual · v3.0.0

Geometric ordinates and projection maps for the chosen positive
analytic branch of the integral.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


open Beta.Euler

/-- Ambient geometric field with its preferred embedding into ℂ. -/
abbrev Numbers := algebraicClosure ℚ ℂ

/-- The rational argument printed in the table. -/
def arg (p : ℕ) : ℝ := (p:ℝ)⁻¹

/-- Each selected reciprocal is an interior endpoint. -/
theorem arg_mem (hp : 1 < p) : arg p ∈ Set.Ioo (0:ℝ) 1 := by
  have ht : (1:ℝ) < p := by exact_mod_cast hp
  exact ⟨inv_pos.mpr (zero_lt_one.trans ht),inv_lt_one_of_one_lt₀ ht⟩

/-- The reciprocal-prime argument is algebraic. -/
theorem arg_alg (p : ℕ) : (arg p:ℂ) ∈ Numbers := by
  rw [arg,Complex.ofReal_inv,Complex.ofReal_natCast]
  exact Numbers.inv_mem (Numbers.natCast_mem p)

/-- Distinct primes give distinct marked arguments. -/
theorem arg_injective : Function.Injective arg := by
  intro p r h
  exact_mod_cast inv_injective h

variable {Q D : A → ℕ} (H : Spaced Q D)

include H in
/-- Selected arguments all lie on the required segment. -/
theorem Spaced.arg_mem (i : A) : arg (D i) ∈ Set.Ioo (0:ℝ) 1 :=
  Ends.arg_mem (H.prime i).one_lt

/-- The positive analytic branch, viewed in the field of algebraic
numbers. -/
def Spaced.ordinate (i : A) : Numbers :=
  ⟨(Y (Q i) (arg (D i)):ℂ), Y_mem (H.pos i)
    ⟨(H.arg_mem i).1.le,(H.arg_mem i).2⟩ (arg_alg _)⟩

/-- None of the chosen geometric roots vanish. -/
theorem Spaced.ordinate_ne (i : A) : H.ordinate i ≠ 0 := by
  have hp := Y_pos (H.pos i)
    (show arg (D i) ∈ Set.Ico (0:ℝ) 1 from ⟨(H.arg_mem i).1.le,(H.arg_mem i).2⟩)
  exact fun h => Complex.ofReal_ne_zero.mpr hp.ne' (congrArg Subtype.val h)

/-- Its square is the arithmetic radicand, with exactly the same
rational denominator as in the valuation calculation. -/
theorem Spaced.ordinate_sq (i : A) : H.ordinate i ^ 2 = rad Numbers (Q i) (D i) := by
  have hn : (D i:ℂ) ≠ 0 := by exact_mod_cast (H.prime i).ne_zero
  apply (Numbers.val).injective
  rw [map_pow,rad,map_div₀,map_sub,map_one,map_pow,map_natCast]
  change (Y (Q i) (arg (D i)):ℂ)^2 = _
  rw [← Complex.ofReal_pow,Y_sq (H.pos i) ⟨(H.arg_mem i).1.le,(H.arg_mem i).2⟩,arg]
  push_cast
  rw [inv_pow]
  field_simp

include H in
/-- The abscissa at a divisor level on the original real branch. -/
theorem Spaced.projection (i : A) (hd : d ∣ Q i) :
    Y (Q i) (arg (D i)) ^ 2 + (arg (D i) ^ (Q i/d))^d = 1 := by
  rw [Y_sq (H.pos i) ⟨(H.arg_mem i).1.le,(H.arg_mem i).2⟩,← pow_mul,
    Nat.div_mul_cancel hd,sub_add_cancel]


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
