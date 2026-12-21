module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterLogRow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Path and loop calculation for the weight-one comparison · v3.0.0

The geometric input is a comparison on the multiplicative group with
two distinct marked points, along an actual path together with lifts
to the power covers. The coincident endpoint is treated by a split
object. In particular no relative group with two copies of the same
point is counted as a rank-two group.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Kummer

open PrimeLogs

/-- An analytic path, restricted to the real unit interval in the integral. -/
def ray (v : ℂ) (s : ℂ) : ℂ := Complex.exp (s*v)

/-- Its lift through the 2^a-th power, starting at one. -/
def lifted (v : ℂ) (a : ℕ) : ℂ → ℂ := ray (v / ((2^a : ℕ) : ℂ))

/-- The logarithmic differential evaluated on an analytic path. -/
def pathIntegral (γ : ℂ → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, deriv γ (s : ℂ) / γ s

/-- The chosen parametrization is based at the identity. -/
theorem ray_zero (v : ℂ) : ray v 0 = 1 := by rw [ray, zero_mul, Complex.exp_zero]

/-- Endpoint of the path. -/
theorem ray_one (v : ℂ) : ray v 1 = Complex.exp v := by rw [ray, one_mul]

/-- All points are in the multiplicative group. -/
theorem ray_ne (v s : ℂ) : ray v s ≠ 0 := Complex.exp_ne_zero _

/-- The logarithmic derivative of the path is its defining velocity. -/
theorem ray_deriv (v s : ℂ) : HasDerivAt (ray v) (ray v s * v) s := by
  have h := ((hasDerivAt_id' s).mul_const v).cexp
  rw [one_mul] at h
  exact h

/-- The integral computes the marked velocity exactly. -/
theorem ray_integral (v : ℂ) : pathIntegral (ray v) = v := by
  have he (s : ℝ) : deriv (ray v) (s : ℂ) / ray v s = v := by
    rw [(ray_deriv _ _).deriv, mul_div_cancel_left₀ _ (ray_ne _ _)]
  simp only [pathIntegral, he, intervalIntegral.integral_const, sub_zero, one_smul]

/-- The lifts solve the power equation at every path parameter. -/
theorem lifted_pow (v : ℂ) (a : ℕ) (s : ℂ) : lifted v a s ^ 2 ^ a = ray v s := by
  rw [lifted, ray, ray, ← Complex.exp_nat_mul, mul_left_comm,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by positivity : 2 ^ a ≠ 0))]

/-- Successive lifts agree on the entire path. -/
theorem lifted_step (v : ℂ) (a : ℕ) (s : ℂ) :
    lifted v (a+1) s ^ 2 = lifted v a s := by
  rw [lifted, lifted, ray, ray, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

/-- The positive loop has the correct endpoint on every finite cover. -/
theorem loop_deck (a : ℕ) : lifted tau a 1 = (deck a 1 : ℂ) := by
  have he := deck_nat a 1
  rw [Nat.cast_one, pow_one] at he
  rw [he, lifted, ray_one]
  rfl

/-- An entire path through the multiplicative group and a compatible
system of based lifts with specified algebraic endpoints. -/
structure Arc (x : AlgNumbers) where
  /-- The analytic path. -/
  path : ℂ → ℂ
  /-- Holomorphicity on an open neighborhood of the interval. -/
  smooth : Differentiable ℂ path
  /-- The zero section is avoided. -/
  ne : ∀ s, path s ≠ 0
  /-- Start at the identity. -/
  start : path 0 = 1
  /-- The algebraic endpoint. -/
  finish : path 1 = x
  /-- The corresponding lifted paths. -/
  lift : ℕ → ℂ → ℂ
  /-- Regularity permits use of the covering map. -/
  continuous : ∀ a, Continuous (lift a)
  /-- Every lifted path also starts at one. -/
  based : ∀ a, lift a 0 = 1
  /-- The defining equation of the lifted path. -/
  cover : ∀ a s, lift a s ^ 2 ^ a = path s
  /-- Compatibility of the lifts. -/
  tower : ∀ a s, lift (a+1) s ^ 2 = lift a s
  /-- Each lifted endpoint is algebraic. -/
  point : ℕ → AlgNumbers
  /-- The prescribed endpoint in the distinguished embedding. -/
  endpoint : ∀ a, lift a 1 = point a

/-- The exponential path to a positive algebraic endpoint. -/
def positiveArc (x : AlgNumbers) (t : ℝ) (ht : 0 < t) (hx : (x : ℂ) = t)
    (r : ℕ → AlgNumbers)
    (hr : ∀ a, (r a : ℂ) = Complex.exp ((Real.log t : ℂ) / ((2 ^ a : ℕ) : ℂ))) :
    Arc x where
  path := ray (Real.log t : ℂ)
  smooth s := (ray_deriv _ s).differentiableAt
  ne := ray_ne _
  start := ray_zero _
  finish := by rw [ray_one, ← Complex.ofReal_exp, Real.exp_log ht, hx]
  lift := lifted (Real.log t : ℂ)
  continuous _ := Differentiable.continuous (fun s => (ray_deriv _ s).differentiableAt)
  based _ := ray_zero _
  cover := lifted_pow _
  tower := lifted_step _
  point := r
  endpoint a := (ray_one _).trans (hr a).symm

variable {H : Subgroup Gamma} {R : RowTheory H ℚ_[2]}

/-- External geometric comparison for the relative multiplicative group
in the path and loop bases. The formula uses the inverse action on the
dual. The exponent itself need not be specified by the input. -/
structure PathComparison (R : RowTheory H ℚ_[2]) : Prop where
  /-- Coincident endpoints use the zero marked entry of a split object. -/
  zero : R.presented Bool (fun _ => pairRow 0) (pairRow 0)
  /-- The path, the finite-cover action and ordinary period comparison. -/
  relative : ∀ (x : AlgNumbers), x ≠ 1 → (∀ g : H, g.val x = x) → ∀ P : Arc x,
    ∃ c : H → ℤ_[2], (∀ g a, g.val (P.point a) = deck a (c g) * P.point a) ∧
      R.presented Bool (fun g => pairRow (c g⁻¹ : ℚ_[2])) (pairRow (pathIntegral P.path))

/-- Conversion of an actual multiplicative path comparison to the rule
used to build the degree-one columns. -/
theorem PathComparison.rule (D : PathComparison R) : PathRule R := by
  intro x t ht hx hfix r z hr hz
  by_cases he : x = 1
  · have ht' : t = 1 := by
      apply Complex.ofReal_injective
      rw [← hx, he, Complex.ofReal_one]
      rfl
    have h1 (a : ℕ) : r a = 1 := by
      apply Subtype.ext
      rw [hr, ht', Real.log_one, Complex.ofReal_zero, zero_div, Complex.exp_zero]
      rfl
    have h0 (g : H) : z g = 0 := by
      apply PadicInt.ext_of_toZModPow.mp
      intro a
      apply (deck_eq a _ _).mp
      have h := hz g a
      rw [h1, map_one, mul_one] at h
      rw [← h]
      simp [deck]
    simp only [h0, PadicInt.coe_zero, ht', Real.log_one, Complex.ofReal_zero]
    exact D.zero
  let P := positiveArc x t ht hx r hr
  obtain ⟨c, hc, hrow⟩ := D.relative x he hfix P
  have hcz : c = z := by
    funext g
    apply PadicInt.ext_of_toZModPow.mp
    intro a
    apply (deck_eq a _ _).mp
    have hn : r a ≠ 0 := by
      intro h
      have h' := hr a
      rw [h] at h'
      exact Complex.exp_ne_zero _ h'.symm
    apply mul_right_cancel₀ hn
    exact (hc g a).symm.trans (hz g a)
  rw [hcz] at hrow
  change R.presented Bool (fun g => pairRow (z g⁻¹ : ℚ_[2]))
    (pairRow (pathIntegral (ray (Real.log t : ℂ)))) at hrow
  rwa [ray_integral] at hrow

end OddZeta.V3.Character.Kummer

#lint+ docBlameThm
