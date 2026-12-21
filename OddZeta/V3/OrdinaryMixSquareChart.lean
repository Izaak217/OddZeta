module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixRadical
public import OddZeta.V3.LegendreForms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixSquareChart · v3.0.0

A square substitution regular at both ends of the closed Legendre path.
The elementary chart is the square case of the same substitution used
for the beta function.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace SquareChart

open Real Set Legendre.Forms Cover

variable {m r s t u : ℝ}

/-- The polynomial D_m used to make both branch points regular. -/
def den (m u : ℝ) : ℝ := (1-u)^2 + (1-m)*u^2

/-- The monotone square substitution taking [0,1] onto [0,1]. -/
def coord (u : ℝ) : ℝ := u^2 / den 0 u

/-- Its derivative. -/
def speed (u : ℝ) : ℝ := 2*u*(1-u) / den 0 u ^ 2

/-- The normalized endpoint in the square parameter. -/
def endpoint (s : ℝ) : ℝ := √s / (√s + √(1-s))

/-- The denominator has no real zero at the stated parameters. -/
theorem den_pos (hm : m < 1) (u : ℝ) : 0 < den m u := by
  by_cases hu : u = 0
  · simp [den,hu]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hm)
    (sq_pos_of_ne_zero hu))

/-- The substitution carries a scaled unit interval to the desired x interval. -/
theorem coord_deriv (u : ℝ) : HasDerivAt coord (speed u) u := by
  have hd : HasDerivAt (den 0) (2*(1-u)*(-1) + (1-0)*(2*u)) u := by
    unfold den
    convert (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).pow 2).add
      (((hasDerivAt_id' u).pow 2).const_mul (1-0)) using 1
    norm_num
  unfold coord speed
  convert (hasDerivAt_pow 2 u).div hd (den_pos zero_lt_one u).ne' using 1
  norm_num [den]
  ring

/-- Interior parameters have positive derivative. -/
theorem speed_pos (hu : u ∈ Ioo (0:ℝ) 1) : 0 < speed u :=
  div_pos (mul_pos (mul_pos (by norm_num) hu.1) (sub_pos.mpr hu.2))
    (pow_pos (den_pos zero_lt_one u) _)

/-- Elementary identity for all the extra linear factors in the forms. -/
theorem one_sub (m u : ℝ) : 1 - m * coord u = den m u / den 0 u := by
  have h := (den_pos zero_lt_one u).ne'
  unfold coord
  field_simp
  unfold den
  ring

/-- The inverse endpoint works also at the complete end. -/
theorem endpoint_spec (hs : s ∈ Ioc (0:ℝ) 1) :
    endpoint s ∈ Ioc (0:ℝ) 1 ∧ coord (endpoint s) = s := by
  have h₁ := sqrt_pos.mpr hs.1
  have h₂ := sqrt_nonneg (1-s)
  have h₃ := add_pos_of_pos_of_nonneg h₁ h₂
  have h₄ := sub_nonneg.mpr hs.2
  refine ⟨⟨div_pos h₁ h₃, (div_le_one h₃).mpr (le_add_of_nonneg_right h₂)⟩,?_⟩
  rw [coord,div_eq_iff (den_pos zero_lt_one _).ne']
  unfold den endpoint
  field_simp
  nlinarith only [sq_sqrt hs.1.le,sq_sqrt h₄,
    congrArg (fun x : ℝ => s*x) (sq_sqrt hs.1.le),
    congrArg (fun x : ℝ => s*x) (sq_sqrt h₄)]

/-- A nonnegative algebraic real has algebraic square root. -/
theorem sqrt_alg (hs : 0 ≤ s) (ha : (s:ℂ) ∈ AlgNumbers) : (√s:ℂ) ∈ AlgNumbers := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [← Complex.ofReal_pow,sq_sqrt hs]
  exact mem_algebraicClosure_iff.mp ha

/-- The inverse of the square change preserves algebraic endpoints. -/
theorem endpoint_alg (hs : s ∈ Icc (0:ℝ) 1) (ha : (s:ℂ) ∈ AlgNumbers) :
    (endpoint s:ℂ) ∈ AlgNumbers := by
  have hs' := sqrt_alg hs.1 ha
  rw [endpoint,Complex.ofReal_div,Complex.ofReal_add]
  exact AlgNumbers.div_mem hs' (AlgNumbers.add_mem hs'
    (sqrt_alg (sub_nonneg.mpr hs.2) (by
      rw [Complex.ofReal_sub,Complex.ofReal_one]
      exact AlgNumbers.sub_mem AlgNumbers.one_mem ha)))

/-- The positive branch, with no square roots of the two endpoint factors. -/
theorem ordinate (hm : m < 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    y m (coord u) = u*(1-u)*√(den 0 u * den m u) / den 0 u^2 := by
  have h := den_pos zero_lt_one u
  have h' := den_pos hm u
  have h₀ : 1 - coord u = (1-u)^2 / den 0 u := by
    simpa only [one_mul,den,sub_self,zero_mul,add_zero] using one_sub 1 u
  have he := sub_pos.mpr hu.2
  have hu' := hu.1
  rw [y,poly,h₀,one_sub]
  refine (sqrt_eq_iff_eq_sq (by unfold coord; positivity) (by positivity)).mpr ?_
  rw [div_pow,mul_pow,sq_sqrt (mul_pos h h').le]
  unfold coord
  field_simp

/-- Exact cancellation in the first-kind differential. -/
theorem pull (hm : m < 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    omega m (coord u) * speed u = 1 / √(den 0 u * den m u) := by
  have h := den_pos zero_lt_one u
  have h' := den_pos hm u
  have he := sub_pos.mpr hu.2
  have hu' := hu.1
  rw [omega,ordinate hm hu,speed]
  field_simp

end SquareChart

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
