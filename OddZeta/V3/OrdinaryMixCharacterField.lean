module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixLerchField
public import OddZeta.V3.CharacterConjugation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixCharacterField · v3.0.0

From the actual circular and logarithmic formulas to the full comparison
field. Real and imaginary parts use the actual conjugate character.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace PeriodField

open Character HurwitzZeta
open scoped ComplexConjugate

/-- The imaginary unit is an algebraic scalar. -/
theorem I_mem : Complex.I ∈ curvePeriodField := by
  apply alg
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [Complex.I_sq]
  exact mem_algebraicClosure_iff.mp (AlgNumbers.neg_mem AlgNumbers.one_mem)

/-- Real π is obtained by dividing the Tate period by its algebraic factor. -/
theorem pi_mem : (Real.pi:ℂ) ∈ curvePeriodField := by
  have he : (Real.pi:ℂ) = tau / (2 * Complex.I) := by
    unfold tau
    field_simp [Complex.I_ne_zero]
  rw [he]
  exact curvePeriodField.div_mem tau_mem (curvePeriodField.mul_mem (by norm_num) I_mem)

/-- Recover both real coordinates when the conjugate occurs in the same field. -/
theorem real_parts {z : ℂ} (h : z ∈ curvePeriodField) (hc : conj z ∈ curvePeriodField) :
    (z.re:ℂ) ∈ curvePeriodField ∧ (z.im:ℂ) ∈ curvePeriodField := by
  have hre : (z.re:ℂ) = (z + conj z) / 2 := by
    rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  have him : (z.im:ℂ) = (z - conj z) / (2 * Complex.I) := by
    rw [Complex.sub_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    field_simp [Complex.I_ne_zero]
  rw [hre,him]
  exact ⟨curvePeriodField.div_mem (curvePeriodField.add_mem h hc) (by norm_num),
    curvePeriodField.div_mem (curvePeriodField.sub_mem h hc)
      (curvePeriodField.mul_mem (by norm_num) I_mem)⟩

variable {f : ℕ} [NeZero f]

/-- At orders above one, the complex analytic circular value is exactly
the ordered value of the loop, with the zero angle supplied by the zeta loop. -/
theorem circle_mem {j : ℕ} (hj : 1 < j) (a : ZMod f) :
    expZeta (ZMod.toAddCircle a) j ∈ curvePeriodField := by
  by_cases ha : a = 0
  · rw [ha,map_zero,expZeta_zero]
    exact riemannZeta_mem hj
  have hn : ‖ZMod.stdAddChar a‖ = 1 := Circle.norm_coe _
  have hp : Polylog.Point (ZMod.stdAddChar a) :=
    ⟨Character.phase_mem _,norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero),phase_ne ha,hn.le⟩
  have hs : (1:ℝ) < j := by exact_mod_cast hj
  have ht := (circle_series a hs).tendsto_sum_nat
  apply hp.ordered_mem (show 0 < j by omega)
  have ht' (n : ℕ) : term j n = (((n:ℝ)+1)^j)⁻¹ := by
    rw [term,Real.rpow_neg (by positivity),Real.rpow_natCast]
  simpa only [ht',
      Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_add,
      Complex.ofReal_natCast,Complex.ofReal_one,div_eq_mul_inv] using ht

/-- Membership of the normalized noncritical projection at any primitive
unit. At order one we use the logarithm of the squared modulus. -/
theorem projected_mem (i : Character.Index) (a : (ZMod i.f)ˣ) :
    projected i.j a.val ∈ curvePeriodField := by
  by_cases h : i.j = 1
  · let : Nontrivial (ZMod i.f) := ZMod.nontrivial_iff.mpr (i.level_ne_one h)
    rw [h,projected_one_square a.isUnit.ne_zero]
    exact curvePeriodField.div_mem (curvePeriodField.neg_mem
      (log_algebraic_mem (square_pos a.isUnit.ne_zero) (square_mem _))) (by norm_num)
  have hj : 1 < i.j := lt_of_le_of_ne i.hj (Ne.symm h)
  rw [projected]
  exact curvePeriodField.div_mem (curvePeriodField.add_mem (circle_mem hj _)
    (curvePeriodField.mul_mem (pow_mem (curvePeriodField.neg_mem curvePeriodField.one_mem) _)
      (circle_mem hj _))) (by norm_num)

/-- The actual Dirichlet L-value, with all characters kept at their conductors. -/
theorem character_mem (i : Character.Index) : i.value ∈ curvePeriodField := by
  have he := transform i 1
  simp only [Units.val_one,mul_one,map_one,one_mul] at he
  rw [← he]
  exact curvePeriodField.sum_mem fun a _ => curvePeriodField.mul_mem
    (alg (coefficient i.χ a).property) (projected_mem i a)

/-- Real and imaginary parts of actual character values belong to the same field. -/
theorem character_parts (i : Character.Index) :
    (i.value.re:ℂ) ∈ curvePeriodField ∧ (i.value.im:ℂ) ∈ curvePeriodField :=
  real_parts (character_mem i) (i.bar_value ▸ character_mem i.bar)

/-- The entire first comparison field is inside the field used by (C). -/
theorem comparison_le : Lerch.comparisonField ≤ curvePeriodField.restrictScalars ℚ := by
  rw [Lerch.comparisonField,IntermediateField.adjoin_le_iff]
  rintro _ (ha | ⟨i,rfl⟩)
  · exact alg ha
  rcases i with _|(p|i)
  · exact pi_mem
  · exact log_mem p.property.pos
  · exact character_mem i

end PeriodField

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
