module

import Batteries.Tactic.Lint
public import OddZeta.BettiRows
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Primitive characters in their own conductor · v3.0.0

We work with the parity projection of the pair of periods at opposite arguments.
The finite Fourier identity holds at weight one as well, since the poles at the
trivial indices are excluded. No Euler factor from a larger level enters.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open DirichletCharacter Finset HurwitzZeta
open scoped ComplexConjugate

variable {f : ℕ} [NeZero f]

/-- An index of the noncritical list. The modulus is the conductor. -/
structure Index where
  /-- Positive integral weight. -/
  j : ℕ
  /-- Primitive conductor (including 1). -/
  f : ℕ
  /-- The character itself, without any identification with its conjugate. -/
  χ : DirichletCharacter ℂ f
  /-- We only use positive weights. -/
  hj : 0 < j
  /-- Level zero is not a conductor in this list. -/
  hf : 0 < f
  /-- The level is minimal. -/
  prim : χ.IsPrimitive
  /-- The sign of the desired projection. -/
  parity : χ (-1) = (-1 : ℂ) ^ (j - 1)
  /-- Omit the pole. -/
  regular : χ ≠ 1 ∨ j ≠ 1

/-- Each indexed conductor supports the standard additive character. -/
instance (i : Index) : NeZero i.f := ⟨i.hf.ne'⟩

/-- The actual complex value of the analytic Dirichlet L-function in Mathlib. -/
def Index.value (i : Index) : ℂ := i.χ.LFunction i.j

/-- Includes nonvanishing on the boundary of the half-plane of absolute convergence. -/
theorem Index.value_ne (i : Index) : i.value ≠ 0 := by
  apply LFunction_ne_zero_of_one_le_re
  · exact i.regular.imp_right (fun h h' => h (by exact_mod_cast h'))
  · rw [Complex.natCast_re]
    exact_mod_cast i.hj

/-- This convention uses the inverse character in the Gauss sum. -/
def gauss (χ : DirichletCharacter ℂ f) : ℂ := gaussSum χ⁻¹ ZMod.stdAddChar

omit [NeZero f] in
/-- The character on the coefficient side is the complex conjugate, also at nonunits. -/
theorem conjugate (χ : DirichletCharacter ℂ f) (a : ZMod f) :
    conj (χ a) = χ⁻¹ a := MulChar.star_apply' χ a

/-- The normalizing coefficient never vanishes, even at conductor one. -/
theorem gauss_ne {χ : DirichletCharacter ℂ f} (hχ : χ.IsPrimitive) : gauss χ ≠ 0 := by
  have hn : 0 < ‖gauss χ‖ := by
    rw [gauss, norm_gaussSum_stdAddChar hχ.inv]
    exact Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos f)
  exact norm_pos_iff.mp hn

/-- Character values are algebraic, with zero treated separately. -/
theorem char_mem (χ : DirichletCharacter ℂ f) (a : ZMod f) : χ a ∈ AlgNumbers := by
  by_cases ha : IsUnit a
  · apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (Nat.card_pos (α := (ZMod f)ˣ))
    have hp : a ^ Nat.card (ZMod f)ˣ = 1 := by
      simpa only [Units.val_pow_eq_pow_val, ha.unit_spec, Units.val_one] using
        congrArg Units.val (pow_card_eq_one' (x := ha.unit))
    rw [← map_pow, hp, map_one]
    exact isAlgebraic_one
  · rw [MulChar.map_nonunit χ ha]
    exact AlgNumbers.zero_mem

/-- Every additive phase at a rational argument is algebraic. -/
theorem phase_mem (a : ZMod f) : ZMod.stdAddChar a ∈ AlgNumbers := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (NeZero.pos f)
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

/-- The Gauss factor belongs to the coefficient field of the row test. -/
theorem gauss_mem (χ : DirichletCharacter ℂ f) : gauss χ ∈ AlgNumbers :=
  AlgNumbers.sum_mem fun a _ => AlgNumbers.mul_mem (char_mem χ⁻¹ a) (phase_mem a)

/-- Algebraic coefficients normalized so that the output is exactly L. -/
def coefficient (χ : DirichletCharacter ℂ f) (a : (ZMod f)ˣ) : AlgNumbers :=
  ⟨χ⁻¹ a / gauss χ, AlgNumbers.div_mem (char_mem χ⁻¹ a) (gauss_mem χ)⟩

/-- The two signs are combined before applying comparison, so there is no ambiguity
by a real multiple of the Tate period. -/
def projected (j : ℕ) (a : ZMod f) : ℂ :=
  (expZeta (ZMod.toAddCircle a) j + (-1 : ℂ) ^ (j - 1) *
    expZeta (ZMod.toAddCircle (-a)) j) / 2

/-- Primitive finite Fourier transform, including frequencies that are not units. -/
theorem gauss_frequency {χ : DirichletCharacter ℂ f} (hχ : χ.IsPrimitive) (k : ZMod f) :
    ∑ a : (ZMod f)ˣ, χ⁻¹ a * ZMod.stdAddChar (k * a.val) = χ k * gauss χ := by
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv k
  rw [inv_inv] at h
  refine Eq.trans ?_ h
  unfold gaussSum
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
  intro a ha
  rw [MulChar.map_nonunit _ (show ¬IsUnit a from fun h => ha ⟨h.unit, h.unit_spec⟩), zero_mul]

/-- The finite Gauss identity passes to the analytic function at positive weights.
Linearity in the Hurwitz expansion avoids a rearrangement of a series at weight one. -/
theorem analytic_gauss (i : Index) (b : (ZMod i.f)ˣ) :
    ∑ a : (ZMod i.f)ˣ, i.χ⁻¹ a * expZeta (ZMod.toAddCircle (a.val * b.val)) i.j =
      i.χ b * gauss i.χ * i.value := by
  have hreg (a : (ZMod i.f)ˣ) : a.val * b.val ≠ 0 ∨ (i.j : ℂ) ≠ 1 := by
    rcases i.regular with h | h
    · have : Nontrivial (ZMod i.f) :=
        ZMod.nontrivial_iff.mpr fun e => h (i.χ.level_one' e)
      exact .inl (a.isUnit.mul b.isUnit).ne_zero
    · exact .inr (by exact_mod_cast h)
  have hh (a : (ZMod i.f)ˣ) := ZMod.LFunction_stdAddChar_eq_expZeta _ _ (hreg a)
  simp_rw [← hh]
  unfold Index.value LFunction ZMod.LFunction
  simp_rw [← mul_assoc, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  have h := gauss_frequency i.prim (b.val * k)
  rw [map_mul] at h
  calc
    _ = (∑ a : (ZMod i.f)ˣ, i.χ⁻¹ a * ZMod.stdAddChar (b.val * k * a.val)) *
        ((i.f : ℂ) ^ (-(i.j : ℂ)) * hurwitzZeta (ZMod.toAddCircle k) i.j) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro a _
          rw [show a.val * b.val * k = b.val * k * a.val by ring]
          ring
    _ = _ := by rw [h]; ring

/-- Eigenvalue in every embedding. The sign condition removes the complementary
Tate direction and preserves the full Gauss component, also for even characters at one. -/
theorem projected_gauss (i : Index) (b : (ZMod i.f)ˣ) :
    ∑ a : (ZMod i.f)ˣ, i.χ⁻¹ a * projected i.j (a.val * b.val) =
      i.χ b * gauss i.χ * i.value := by
  have h := analytic_gauss i (-b)
  simp only [Units.val_neg, mul_neg] at h
  rw [show -(b : ZMod i.f) = -1 * b.val by ring, map_mul, i.parity] at h
  simp only [projected, ← mul_div_assoc, mul_add, ← mul_assoc, ← sum_div, sum_add_distrib]
  have he : ((-1 : ℂ) ^ (i.j - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h' := analytic_gauss i b
  calc
    _ = (i.χ b * gauss i.χ * i.value + (-1 : ℂ) ^ (i.j - 1) *
        ∑ a : (ZMod i.f)ˣ, i.χ⁻¹ a * expZeta (ZMod.toAddCircle (-(a.val * b.val))) i.j) / 2 := by
          rw [h', mul_sum]
          congr 2
          apply sum_congr rfl
          intro a _
          ring
    _ = _ := by rw [h]; linear_combination i.χ b * gauss i.χ * i.value / 2 * he

/-- The normalized formula for the actual L-value and all of its embedding rows.
The character values in the coefficients are kept fixed. -/
theorem transform (i : Index) (b : (ZMod i.f)ˣ) :
    ∑ a : (ZMod i.f)ˣ, (coefficient i.χ a : ℂ) * projected i.j (a.val * b.val) =
      i.χ b * i.value := by
  change ∑ a : (ZMod i.f)ˣ, i.χ⁻¹ a / gauss i.χ * projected i.j (a.val * b.val) = _
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  rw [projected_gauss, mul_right_comm, mul_div_cancel_right₀ _ (gauss_ne i.prim)]

end OddZeta.V3.Character

#lint+ docBlameThm

