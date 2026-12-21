module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatJoin
public import OddZeta.V3.GeneralMotionSymplecticDenominator
public import OddZeta.V3.GammaToricMoments

/-! # All finite coefficient families in the independent Laurent field · v3.0.0

A common denominator and the bounded monomial list are chosen
before the simultaneous Fermat comparison. The ambient arithmetic
group, scalar field and row theory remain fixed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Fermat

open Period (OldRow Cyclic Powers moments PairClosed)
open GammaWeight (Num)
open GammaToric (symbol)
open scoped Classical

variable {Γ K I A : Type} [Group Γ] [Field K] {T : RowTheory Γ K}
    {B : IntermediateField ℚ ℂ} {N : ℕ} [NeZero N] [Fintype I]
    {d : I → Num N → ℤ} {M : ℤ} {c : A → B}

open GammaToric (rational total)
variable {L : Type} [Field L] [Algebra L ℂ]

/-- One simultaneous old row and its raw profiles for any finite list
from an independent Laurent field. This construction requires no
fixed-line criterion. -/
theorem rows [Fintype A] (hN : 2 ≤ N) (data : Available T B N)
    (hi : LinearIndependent ℚ (fun i => rational (d i))) (target : A → L)
    (mem : ∀ b, algebraMap L ℂ (target b) ∈
      IntermediateField.adjoin B (Set.range fun i => GammaToric.period (d i))) :
    ∃ row : OldRow T target, ∀ g (H : Subgroup Γ), H.index ≠ 0 →
      Nonempty (Profile g H row.r) := by
  obtain ⟨D,δ,hn,h⟩ := common_span (fun i => GammaToric.period (d i)) mem
  have hc (b : A) : ∃ a : Powers I D → B,
      (∑ j, a j • GammaToric.period (total d j)) = δ * algebraMap L ℂ (target b) := by
    simp only [GammaToric.periods]
    exact (Submodule.mem_span_range_iff_exists_fun B).mp (h b)
  choose a ha using hc
  obtain ⟨M,hp,hpos,hm⟩ := GammaToric.common_shift (total (D := D) d)
  obtain ⟨P⟩ := data _ _ (total d) M hpos (pad (N := N) a)
  exact P.coefficient_row hN (GammaToric.distinct d hi D) hp hm target δ hn ha

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
