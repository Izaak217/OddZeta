module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterDifference
public import OddZeta.V3.CharacterFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Exact archimedean projections · v3.0.0

The primitive transform uses true complex period values. These statements
identify each projected column with its normalized regulator, or with
a real logarithm of a positive algebraic number at weight one.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open HurwitzZeta
open scoped ComplexConjugate

variable {f : ℕ} [NeZero f]

/-- The phase at the negative angle is the complex conjugate of the phase. -/
theorem phase_neg (a : ZMod f) : ZMod.stdAddChar (-a) = conj (ZMod.stdAddChar a) := by
  rw [AddChar.map_neg_eq_inv]
  exact Complex.inv_eq_conj (show ‖ZMod.stdAddChar a‖ = 1 from Circle.norm_coe _)

/-- The excluded angle is exactly the one where the complementary argument vanishes. -/
theorem phase_ne {a : ZMod f} (ha : a ≠ 0) : ZMod.stdAddChar a ≠ 1 := by
  rw [← (ZMod.stdAddChar (N := f)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.ne ha

/-- Conjugation at higher weights is justified by absolute convergence. -/
theorem circle_conj {j : ℕ} (hj : 1 < j) (a : ZMod f) :
    expZeta (ZMod.toAddCircle (-a)) j = conj (expZeta (ZMod.toAddCircle a) j) := by
  have h : (1 : ℝ) < j := by exact_mod_cast hj
  rw [← Complex.ofReal_natCast]
  apply (circle_series (-a) h).unique
  apply (Complex.hasSum_conj'.mpr (circle_series a h)).congr_fun
  intro n
  rw [map_mul, map_pow, Complex.conj_ofReal, phase_neg]

/-- Pairing the two branches cancels the imaginary parts at weight one. -/
theorem projected_one {a : ZMod f} (ha : a ≠ 0) :
    projected 1 a = -(Real.log ‖1 - ZMod.stdAddChar a‖ : ℝ) := by
  have hh : 1 - ZMod.stdAddChar a ∈ Complex.slitPlane :=
    one_sub_slit (Circle.norm_coe _) (phase_ne ha)
  simp only [projected, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, expZeta_one ha,
    expZeta_one (neg_ne_zero.mpr ha), phase_neg]
  rw [show 1 - conj (ZMod.stdAddChar a) = conj (1 - ZMod.stdAddChar a) by simp,
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hh), ← neg_add, Complex.add_conj,
    Complex.log_re, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The totally real argument whose logarithm replaces the two conjugate branches. -/
def square (a : ZMod f) : ℝ := Complex.normSq (1 - ZMod.stdAddChar a)

/-- Every nonzero angle gives a strictly positive real argument. -/
theorem square_pos {a : ZMod f} (ha : a ≠ 0) : 0 < square a :=
  Complex.normSq_pos.mpr (sub_ne_zero.mpr (phase_ne ha).symm)

/-- Formula in the cyclotomic field, with the same angle at each embedding. -/
theorem square_eq (a : ZMod f) :
    (square a : ℂ) = 2 - ZMod.stdAddChar a - ZMod.stdAddChar (-a) := by
  have he : ZMod.stdAddChar a * conj (ZMod.stdAddChar a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe]
    norm_num
  rw [square, ← Complex.mul_conj, map_sub, map_one, phase_neg]
  linear_combination he

/-- The logarithmic arguments are algebraic. -/
theorem square_mem (a : ZMod f) : (square a : ℂ) ∈ AlgNumbers := by
  rw [square_eq]
  exact AlgNumbers.sub_mem (AlgNumbers.sub_mem (by norm_num) (phase_mem a)) (phase_mem (-a))

/-- The real squared-modulus normalization used in the weight-one formula. -/
theorem projected_one_square {a : ZMod f} (ha : a ≠ 0) :
    projected 1 a = -(Real.log (square a) : ℂ) / 2 := by
  rw [projected_one ha, square, Complex.normSq_eq_norm_sq, Real.log_pow, Complex.ofReal_mul]
  push_cast
  ring

/-- Tate conjugation with no parity restriction on the power. -/
theorem tate_conj (j : ℕ) : conj (tau ^ j) = (-1 : ℂ) ^ j * tau ^ j := by
  rw [map_pow, ← mul_pow]
  congr 1
  simp only [tau, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- The actual projection at every higher weight is exactly the normalized
Hodge imaginary part with its common scalar restored. -/
theorem projected_hodge {j : ℕ} (hj : 1 < j) (a : ZMod f) :
    projected j a = ((expZeta (ZMod.toAddCircle a) j / tau ^ j).im : ℂ) *
      Complex.I * tau ^ j := by
  let u := expZeta (ZMod.toAddCircle a) j / tau ^ j
  have he : expZeta (ZMod.toAddCircle a) j = u * tau ^ j :=
    (div_mul_cancel₀ _ (pow_ne_zero j tau_ne)).symm
  have hc : expZeta (ZMod.toAddCircle (-a)) j =
      conj u * ((-1 : ℂ) ^ j * tau ^ j) := by
    rw [circle_conj hj, he, map_mul, tate_conj]
  have hs : (-1 : ℂ) ^ (j - 1) * (-1 : ℂ) ^ j = -1 := by
    rw [← pow_add, show j - 1 + j = 2 * (j - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  calc
    _ = (u - conj u) * tau ^ j / 2 := by
      rw [projected, he, hc]
      linear_combination (conj u * tau ^ j / 2) * hs
    _ = _ := by
      rw [Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
      change 2 * (u.im : ℂ) * Complex.I * tau ^ j / 2 = (u.im : ℂ) * Complex.I * tau ^ j
      ring

/-- Weight one forces nontrivial conductor. An imprimitive vanishing Euler
factor can never intervene in the projected logarithm calculation. -/
theorem Index.level_ne_one (i : Index) (h : i.j = 1) : i.f ≠ 1 :=
  fun hf => i.regular.elim (fun hn => hn (i.χ.level_one' hf)) (fun hn => hn h)

/-- At conductor one the parity constraint is odd weight and the sole value
is the ordinary zeta value, using the v2 marking at this point. -/
theorem Index.at_one (i : Index) (hf : i.f = 1) (a : ZMod i.f) :
    1 < i.j ∧ Odd i.j ∧ projected i.j a = riemannZeta i.j ∧ i.value = riemannZeta i.j := by
  have hn : i.j ≠ 1 := fun h => i.level_ne_one h hf
  have hj : 1 < i.j := lt_of_le_of_ne i.hj hn.symm
  have hc := i.χ.level_one' hf
  have he : (-1 : ℂ) ^ (i.j - 1) = 1 := by
    rw [← i.parity, hc, MulChar.one_apply (isUnit_one.neg)]
  have ho : Odd i.j := by
    rcases Nat.even_or_odd (i.j - 1) with h | h
    · simpa only [show i.j - 1 + 1 = i.j by omega] using h.add_one
    · rw [h.neg_one_pow] at he
      norm_num at he
  refine ⟨hj, ho, ?_, ?_⟩
  · have h0 : a = 0 := by
      have hh : Subsingleton (ZMod i.f) := by rw [hf]; infer_instance
      exact Subsingleton.elim _ _
    rw [projected, h0, neg_zero, map_zero, expZeta_zero, he]
    ring
  · cases i with
    | mk j f χ _ _ _ _ _ =>
      dsimp only at hf
      subst f
      exact congrFun (DirichletCharacter.LFunction_modOne_eq (χ := χ)) (j : ℂ)

/-- Normalized archimedean reading: the real logarithm of a positive
algebraic number, or the Hodge imaginary part in the higher weights. -/
def detector (i : Index) (a : ZMod i.f) : ℂ :=
  if i.j = 1 then -(Real.log (square a) : ℂ) / 2
  else ((expZeta (ZMod.toAddCircle a) i.j / tau ^ i.j).im : ℂ) * Complex.I * tau ^ i.j

/-- The conductor-one marking and the nonzero logarithmic arguments are
both covered by the equality at the exact complex value. -/
theorem detector_eq (i : Index) {a : ZMod i.f} (ha : IsUnit a) :
    detector i a = projected i.j a := by
  unfold detector
  split
  next h =>
    have : Nontrivial (ZMod i.f) := ZMod.nontrivial_iff.mpr (i.level_ne_one h)
    rw [h, projected_one_square ha.ne_zero]
  next h => exact (projected_hodge (lt_of_le_of_ne i.hj (Ne.symm h)) a).symm

/-- The primitive logarithmic identity at every conjugate embedding,
with algebraic scalars held fixed and prime arguments kept separate. -/
theorem logarithmic_transform (i : Index) (h : i.j = 1) (b : (ZMod i.f)ˣ) :
    ∑ a : (ZMod i.f)ˣ, (coefficient i.χ a : ℂ) *
      (-(Real.log (square (a.val * b.val)) : ℂ) / 2) = i.χ b * i.value := by
  rw [← transform i b]
  apply Finset.sum_congr rfl
  intro a _
  rw [← detector_eq i (a.isUnit.mul b.isUnit), detector, ite_eq_left h]

/-- The high-weight identity uses normalized Hodge periods at the primitive
conductor, without an Euler correction at any larger comparison level. -/
theorem hodge_transform (i : Index) (h : 1 < i.j) (b : (ZMod i.f)ˣ) :
    ∑ a : (ZMod i.f)ˣ, (coefficient i.χ a : ℂ) *
      (((expZeta (ZMod.toAddCircle (a.val * b.val)) i.j / tau ^ i.j).im : ℂ) *
        Complex.I * tau ^ i.j) = i.χ b * i.value := by
  rw [← transform i b]
  apply Finset.sum_congr rfl
  intro a _
  rw [projected_hodge h]

end OddZeta.V3.Character

#lint+ docBlameThm

