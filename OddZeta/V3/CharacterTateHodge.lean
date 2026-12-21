module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterTateLine
import Mathlib.Tactic.Ring

/-! # The Hodge reading from ordinary filtered comparison · v3.0.0

For an extension with a rational Betti splitting and a filtered
splitting, the difference is a multiple of the marked unit. Its
imaginary part is unchanged under rational changes of splitting.
The geometric map lands in the original relative space. The filtration
and the ordered top projection identify the normalized logarithmic
form uniquely, before evaluating the cube row.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

/-- A realization of a two-step Hodge extension over the complex numbers. -/
structure HodgeLine where
  /-- Complexified Betti space. -/
  V : Space ℂ
  /-- Marked unit. -/
  unit : V
  /-- Inclusion of the unit line. -/
  unit_ne : unit ≠ 0
  /-- Projection onto the Tate quotient in a Betti frame. -/
  top : V →ₗ[ℂ] ℂ
  /-- The unit lies in the kernel. -/
  zero : top unit = 0
  /-- The unit generates that kernel. -/
  ker : ∀ x, top x = 0 → ∃ c : ℂ, x = c • unit
  /-- Rational Betti splitting of the top generator. -/
  betti : V
  /-- Normalization of the rational splitting. -/
  betti_top : top betti = 1
  /-- Filtered splitting of the same generator. -/
  filtered : V
  /-- Normalization of the filtered splitting. -/
  filtered_top : top filtered = 1

namespace HodgeLine

variable (U : HodgeLine)

/-- The difference of these splittings has a unique coefficient. -/
theorem delta : ∃! c : ℂ, U.filtered - U.betti = c • U.unit := by
  obtain ⟨c,hc⟩ := U.ker (U.filtered - U.betti) (by
    rw [map_sub, U.filtered_top, U.betti_top, sub_self])
  exact ⟨c,hc, fun _ h => smul_left_injective ℂ U.unit_ne (h.symm.trans hc)⟩

/-- The normalized extension coordinate. -/
def coefficient := Classical.choose U.delta.exists

/-- The full difference before taking its imaginary part. -/
theorem difference : U.filtered - U.betti = U.coefficient • U.unit :=
  Classical.choose_spec U.delta.exists

/-- The real Hodge reading is unaffected by any real change of Betti splitting. -/
theorem real_change {v : U.V} {c : ℂ} (r : ℝ) (hv : v = U.betti + (r : ℂ) • U.unit)
    (hc : U.filtered - v = c • U.unit) : c.im = U.coefficient.im := by
  rw [hv, ← sub_sub, U.difference, ← sub_smul] at hc
  have he : U.coefficient - r = c := smul_left_injective ℂ U.unit_ne hc
  rw [← he, Complex.sub_im, Complex.ofReal_im, sub_zero]

end HodgeLine

variable {H : Subgroup Gamma} {N w : ℕ} {hN : 0 < N} {u : Point N}

/-- A filtered geometric comparison into the original relative pair.
The top Hodge filtration on the middle term is strict on the unit and
is sent into the given filtration on the residue. -/
structure HodgeMap (M : Marked H hN w u) (t : (ZMod N)ˣ) where
  /-- Hodge realization of the given motivic extension. -/
  ext : HodgeLine
  /-- Map to the ambient relative realization. -/
  send : ext.V →ₗ[ℂ] (M.arch t).D.E
  /-- The unit maps to the affine volume class. -/
  unit : send ext.unit = (M.arch t).D.unit
  /-- Ordered projection to the top product. -/
  top : ∀ v, (M.arch t).D.tower.top (w-1) ((M.arch t).D.res (send v)) = ext.top v
  /-- The chosen Betti splitting has rational cube pairing. -/
  rational : ∃ q : ℚ, (M.arch t).D.row (send ext.betti) = q
  /-- Highest filtration step in the ambient relative group. -/
  F : Submodule ℂ (M.arch t).D.E
  /-- Strictness on the unit line, whose Hodge type is zero. -/
  bound : ∀ c : ℂ, c • (M.arch t).D.unit ∈ F → c = 0
  /-- Compatibility with the filtration after taking residue. -/
  residue : ∀ v ∈ F, (M.arch t).D.res v ∈ (M.arch t).hodge.F (w-1)
  /-- The logarithmic form belongs to the top Hodge step. -/
  logarithmic : (M.arch t).omega ∈ F
  /-- The image of the filtered splitting belongs to the same step. -/
  filtered : send ext.filtered ∈ F

namespace HodgeMap

variable {M : Marked H hN w u} {t : (ZMod N)ˣ} (D : HodgeMap M t)

/-- Two vectors at the highest Hodge level with the same ordered
projection to the top product are identical. -/
theorem unique {x y : (M.arch t).D.E} (hx : x ∈ D.F) (hy : y ∈ D.F)
    (he : (M.arch t).D.tower.top (w-1) ((M.arch t).D.res x) =
      (M.arch t).D.tower.top (w-1) ((M.arch t).D.res y)) : x = y := by
  have hr := (M.arch t).hodge.unique (D.residue x hx) (D.residue y hy) he
  obtain ⟨c,hc⟩ := (M.arch t).D.ker (x-y) (by rw [map_sub, hr, sub_self])
  have hm := D.F.sub_mem hx hy
  rw [hc] at hm
  rw [D.bound c hm, zero_smul] at hc
  exact sub_eq_zero.mp hc

/-- The filtered comparison necessarily takes the prescribed value at
the normalized logarithmic form. -/
theorem omega (hw : 1 < w) :
    (M.arch t).omega = tau ^ w • D.send D.ext.filtered := by
  apply D.unique D.logarithmic (D.F.smul_mem _ D.filtered)
  rw [map_smul, map_smul, D.top, D.ext.filtered_top, smul_eq_mul, mul_one]
  have h := (M.diagram.form t).top
  rw [Nat.sub_add_cancel (le_of_lt hw)] at h
  exact h

/-- The two sections have equal residue because their difference is
a multiple of the marked unit. -/
theorem same_residue :
    (M.arch t).D.res (D.send D.ext.filtered) = (M.arch t).D.res (D.send D.ext.betti) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, D.ext.difference, map_smul, D.unit,
    map_smul, (M.arch t).D.zero, smul_zero]

/-- The comparison of the rational Betti lift lands on exactly the
projected top generator. -/
theorem generator : (M.diagram.arch t).D.res (D.send D.ext.betti) =
    (M.diagram.arch t).D.A.generator := by
  have h := (M.arch t).hodge.top_line hN _ (D.residue _ D.filtered)
  rw [D.top, D.ext.filtered_top, one_smul, D.same_residue] at h
  exact h

/-- The real Hodge coordinate is the imaginary part read on the actual
cube row, with the rational ambiguity retained until this last step. -/
theorem reading (hw : 1 < w) :
    D.ext.coefficient.im = ((M.arch t).D.row
      ((M.arch t).omega - tau ^ w • D.send D.ext.betti) / tau ^ w).im := by
  rw [D.omega hw, ← smul_sub, ← map_sub, D.ext.difference, map_smul, map_smul,
    D.unit, map_smul, (M.arch t).unit, smul_eq_mul, smul_eq_mul, mul_one,
    mul_div_cancel_left₀ _ (pow_ne_zero _ tau_ne)]

end HodgeMap


end OddZeta.V3.Character.Cube

#lint+ docBlameThm
