module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchExteriorActual
public import OddZeta.V3.CharacterCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact marked dilogarithms at cyclotomic roots · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Alternating

open Finset
open scoped Classical

open Primitive Symbols
open scoped TensorProduct


open HurwitzZeta Character.Distribution

variable {m : ℕ} [NeZero m]

/-- The actual circular dilogarithm, with its full Tate coordinate. -/
def circularTwo (a : ZMod m) : ℂ :=
  expZeta (ZMod.toAddCircle a) (2 : ℕ)

/-- The inverse Fourier coefficients at the primitive conductors, including
the Gauss and all the nonzero Euler factors of the larger level. -/
def circularWeight (a : (ZMod m)ˣ) (χ : Band m 2) : AlgNumbers :=
  (⟨χ.val a, Character.char_mem χ.val a⟩ : AlgNumbers) * scalar χ / m.totient

/-- All terms at a given level as a finite coefficient family on the
primitive benchmark. The induced characters need not be primitive. -/
def circularRow (a : (ZMod m)ˣ) : {i : Character.Index // i.j = 2} →₀ AlgNumbers :=
  ∑ χ : Band m 2, Finsupp.single ⟨index (by decide : 1 < 2) χ,rfl⟩ (circularWeight a χ)

/-- Evaluation gives the projected period, with no rational Tate term. -/
theorem circular_projected (a : (ZMod m)ˣ) :
    (circularRow a).sum (fun i c ↦ c • i.val.value) = Character.projected 2 a.val := by
  let F := Finsupp.linearCombination AlgNumbers
    (fun i : {i : Character.Index // i.j = 2} ↦ i.val.value)
  change F (circularRow a) = _
  rw [circularRow,map_sum,projected_eq (⊥ : IntermediateField AlgNumbers ℂ) a (by decide)]
  refine sum_congr rfl fun χ _ ↦ ?_
  unfold F
  rw [Finsupp.linearCombination_single,inverse,algebraMap_smul]
  rfl

/-- The exact rational offset of the unprojected root period. -/
theorem circular_value (a : (ZMod m)ˣ) :
    circularTwo a.val = Character.tateCorrection 2 a.val • tau ^ 2 +
      (circularRow a).sum (fun i c ↦ c • i.val.value) := by
  rw [circular_projected,circularTwo,Character.unproject a.val (by decide : 1 < 2),
    Rat.smul_def,add_comm]

/-- At orders one and two all phases are opposite to themselves and only
the rational Tate part survives at weight two. -/
theorem circular_small (hm : m = 1 ∨ m = 2) (a : ZMod m) :
    circularTwo a = Character.tateCorrection 2 a • tau ^ 2 := by
  have ht : (2 : ZMod m) = 0 := by
    have hh : m ∣ 2 := by rcases hm with h|h <;> simp [h]
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 m).mpr hh
  have he : -a = a := neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,ht,zero_mul])
  rw [circularTwo,Character.unproject a (by decide : 1 < 2),Character.projected,he]
  norm_num [Rat.smul_def]

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
