module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterReplacement
public import OddZeta.V3.CharacterFaceCones
public import OddZeta.V3.CharacterBoundary

/-! # Character results and comparison of common-level ranks · v3.0.0

The operative conditional numerical theorem is `joint_functorial`.
The substitution theorem is `Distribution.joint_replaced`.
The numerical boundary calculation `Index.boundary`, all Fourier
formulas and the real regulator rank require no geometric hypotheses.

The rank below takes arithmetic data before applying the fixed-line
test. It concerns the original marked entries after tensoring with the
dyadic field. It makes no assertion of surjectivity over the dyadic
integer lattice.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Distribution
open scoped Classical

/-- The prescribed common level contains the fourth roots and so
distinguishes the two signs. -/
theorem level_sign (s : Finset Index) : (-1 : ZMod (level s)) ≠ 1 := by
  intro h
  have he : ((2 : ℕ) : ZMod (level s)) = 0 := by
    rw [Nat.cast_ofNat, one_add_one_eq_two.symm]
    exact neg_eq_iff_add_eq_zero.mp h
  have hl := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have hm : 4 ≤ level s := Nat.le_of_dvd (level_pos s) (dvd_mul_right 4 _)
  omega

variable {s : Finset Index} {w : ℕ} {J : Subgroup Gamma}
  {R : RowTheory (group s) ℚ_[2]} {O : Baer.Operations (group s) R}
  {G : Cube.Smooth.Admission O}

/-- The actual dyadic entries at the canonical half of the common roots. -/
def OrdinaryDegree.row (D : OrdinaryDegree s w G) (a : Half (level s)) :=
  (D.pair (RealizedDegree.root (rep a))).diagram.b

/-- Full rank after restriction to the cyclotomic kernel over any finite
extension of the common field. -/
theorem OrdinaryDegree.kernel (D : OrdinaryDegree s w G) (hw : 1 < w)
    (h : J ≤ group s) (hj : J.index ≠ 0) :
    Submodule.span ℚ_[2] (Set.range fun g : {g : J // tate g.val = 1} =>
      fun a => D.row a (Subgroup.inclusion h g.val)) = ⊤ :=
  (((D.degree.degree hw).degree).degree hw).commonExtension rep
    Subtype.val_injective rep_ne hw h hj

/-- Exact ranks of the full real regulator and the dyadic translations.
The two coefficient fields enter separate linear-independence proofs. -/
theorem OrdinaryDegree.ranks (D : OrdinaryDegree s w G) (hw : 1 < w)
    (h : J ≤ group s) (hj : J.index ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range (realRow (m := level s) w))) = (level s).totient / 2 ∧
    Module.finrank ℚ_[2] (Submodule.span ℚ_[2]
      (Set.range fun g : {g : J // tate g.val = 1} =>
        fun a => D.row a (Subgroup.inclusion h g.val))) = (level s).totient / 2 := by
  refine ⟨real_rank (level_sign s) hw, ?_⟩
  rw [D.kernel hw h hj, finrank_top, Module.finrank_fintype_fun_eq_card,
    ← half_card (level_sign s)]
  omega

end OddZeta.V3.Character

#lint+ docBlameThm

