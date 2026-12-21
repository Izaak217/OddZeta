module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightRepresentatives
public import OddZeta.V3.GammaWeightOdd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime-power criterion in the original numerator notation · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


variable {N : ℕ} {ι : Type}

/-- A coprime numerator interpreted as a residue unit. -/
def unit (a : Num N) (h : a.val.Coprime N) : (ZMod N)ˣ := ZMod.unitOfCoprime a.val h

/-- Coprimality has not changed the normalization of any column. -/
theorem unit_weight (a : Num N) (h : a.val.Coprime N) : unitWeight (unit a h) = weight a := by
  funext u
  rw [unitWeight,weight,H,Units.val_mul,unit,ZMod.coe_unitOfCoprime]

/-- Equality of the units is ordinary equality of the two original labels. -/
theorem unit_eq_iff {a b : Num N} (ha : a.val.Coprime N) (hb : b.val.Coprime N) :
    unit a ha = unit b hb ↔ a = b := by
  refine ⟨fun h ↦ ?_,by rintro rfl; rfl⟩
  have he := congrArg (fun u : (ZMod N)ˣ ↦ u.val.val) h
  simp only [unit,ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt (lt a),
    ZMod.val_natCast_of_lt (lt b)] at he
  exact Subtype.ext he

/-- An opposite pair is precisely a pair whose integer sum is the level. -/
theorem opposite_iff {a b : Num N} (ha : a.val.Coprime N) (hb : b.val.Coprime N) :
    unit a ha = -unit b hb ↔ a.val + b.val = N := by
  have : NeZero N := ⟨((pos a).trans (lt a)).ne'⟩
  have : NeZero (b.val : ZMod N) := ⟨(ZMod.val_ne_zero _).mp
    (by rw [ZMod.val_natCast_of_lt (lt b)]; exact (pos b).ne')⟩
  rw [← Units.val_inj,← (ZMod.val_injective N).eq_iff,Units.val_neg,unit,unit,
    ZMod.coe_unitOfCoprime,ZMod.coe_unitOfCoprime,ZMod.val_neg_of_ne_zero,
    ZMod.val_natCast_of_lt (lt a),ZMod.val_natCast_of_lt (lt b)]
  have := lt b
  omega

variable [NeZero N]

/-- For prime powers, full rational column rank at exact denominator is
equivalent to choosing distinct numerators with no two adding to N.
At N = 2 the sole numerator is its own opposite, as required. -/
theorem numerator_iff (hN : IsPrimePow N) (a : ι → Num N)
    (ha : ∀ i, (a i).val.Coprime N) :
    LinearIndependent ℚ (weight ∘ a) ↔
      Function.Injective a ∧ ∀ i j, (a i).val + (a j).val ≠ N := by
  let x := fun i ↦ unit (a i) (ha i)
  have he : unitWeight ∘ x = weight ∘ a := funext fun i ↦ unit_weight _ _
  rw [← he,unit_iff hN]
  simp only [Function.Injective,x,unit_eq_iff,ne_eq,opposite_iff]

/-- The primitive columns already have the unrestricted dimension at
all prime-power levels, including the degenerate level two. -/
theorem unit_rank (hN : IsPrimePow N) :
    Module.finrank ℚ (span ℚ (Set.range (unitWeight (N := N)))) = N.totient / 2 := by
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN.one_lt.ne'
  have hs : span ℚ (Set.range (unitWeight (N := N))) =
      span ℚ (Set.range (weight (N := N))) := by
    apply le_antisymm _ (all_le hN)
    apply span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact subset_span ⟨numerator u,(unit_eq u).symm⟩
  rw [hs,rank_all]

end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
