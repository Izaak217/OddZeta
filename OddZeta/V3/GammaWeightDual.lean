module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightMaximum
public import OddZeta.V3.GammaWeightSaw
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The odd distribution space is spanned by the conjugate sawtooth rows · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Dist

open Character.Distribution


open Submodule

variable {N : ℕ} [NeZero N]

/-- The Fourier readings on one representative of each unit sign pair. -/
def readings (N : ℕ) [NeZero N] : space N →ₗ[ℂ] (Half N → ℂ) :=
  LinearMap.pi (fun a ↦
    (LinearMap.proj (-(rep a).val)).comp (ZMod.dft.toLinearMap.comp (space N).subtype))

/-- Every odd distribution is detected by these half as many readings.
This controls the dimension even when some imprimitive Euler factors vanish. -/
theorem space_upper (hn : 3 ≤ N) :
    Module.finrank ℂ (space N) ≤ N.totient / 2 := by
  have : Fact (2 < N) := ⟨hn⟩
  have hs := ZMod.neg_one_ne_one (n := N)
  have hi : Function.Injective (readings N) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro f h
    change f = 0
    apply Subtype.ext
    apply detect f.property
    intro u
    have he (a : Half N) : fourier f.val (rep a) = 0 :=
      congrFun (LinearMap.mem_ker.mp h) a
    obtain ⟨⟨i,a⟩,rfl⟩ := signed_surjective hs u
    cases i
    · exact he a
    · change fourier f.val (-rep a).val = 0
      have ho := ZMod.dft_odd_iff.mpr f.property.1 (-(rep a).val)
      rw [fourier,Units.val_neg,ho]
      exact neg_eq_zero.mpr (he a)
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi] at h
  have hc := half_card hs
  omega

/-- The conjugate rows have at least the expected dimension. The lower
bound comes from each odd character at its own primitive conductor. -/
theorem conjugate_lower (hn : 3 ≤ N) :
    N.totient / 2 ≤ Module.finrank ℂ (span ℂ (Set.range (conjugate (N := N)))) := by
  let M : Matrix (ZMod N)ˣ (Num N) ℂ := Matrix.of (fun u a ↦ column a u)
  let L := LinearMap.funLeft ℂ ℂ (fun a : Num N ↦ (a.val : ZMod N))
  have he : M.row = L ∘ conjugate := by
    funext u a
    exact (conjugate_num u a).symm
  have hr := lower_complex hn
  change _ ≤ Module.finrank ℂ (span ℂ (Set.range M.col)) at hr
  rw [← M.rank_eq_finrank_span_cols,M.rank_eq_finrank_span_row,he,
    Set.range_comp,← Submodule.map_span] at hr
  exact hr.trans (Submodule.finrank_map_le _ _)

/-- At all positive levels the conjugate centered residues span the full
space of odd distributions on the finite cyclic group. -/
theorem space_eq :
    space N = span ℂ (Set.range (conjugate (N := N))) := by
  have hs : span ℂ (Set.range (conjugate (N := N))) ≤ space N := by
    apply span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact conjugate_mem u
  by_cases hn : 3 ≤ N
  · exact (eq_of_le_of_finrank_le hs ((space_upper hn).trans (conjugate_lower hn))).symm
  have hp := NeZero.pos N
  have he : (-1 : ZMod N) = 1 := by
    rcases (show N = 1 ∨ N = 2 by omega) with rfl|rfl <;> decide
  refine le_antisymm (le_trans (show space N ≤ ⊥ from ?_) bot_le) hs
  intro f hf
  change f = 0
  funext x
  have h := hf.1 x
  rw [← neg_one_mul x,he,one_mul] at h
  have hz : (2 : ℂ)*f x = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

end Dist


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
