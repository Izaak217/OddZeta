module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatBatch

/-! # One cyclic comparison for all positive shifted columns · v3.0.0

Distinct odd weights and the common shift separate every conjugate
twist. The resulting row retains a solvable arithmetic profile over
each finite-index subgroup.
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

namespace Batch

variable (P : Batch T d M c)

/-- The ordered column of old coefficients followed by conjugate twists. -/
def joint (s : Γ) (i : P.old.B × I × (ZMod N)ˣ) : K :=
  P.old.r s i.1 * P.χ i.2 s

/-- The full comparison is cyclic on every finite restriction. -/
theorem cyclic (hN : 2 ≤ N)
    (hi : Function.Injective (fun i => symbol (d i))) (hp : 0 < M)
    (hm : ∀ i u, |symbol (d i) u| < M)
    (H : Subgroup Γ) (hH : H.index ≠ 0) : Cyclic H P.joint := by
  obtain ⟨p,m,hp',L,hL,S,⟨w⟩⟩ := P.probe
  let _ := hp'
  let _ := hL
  let D := w.profile H hH
  have f := D.cyclic hN hi hp hm P.flag (P.old.cyclic H hH) P.mult P.nz
  rw [Cyclic,Period.total_iff]
  intro y hy j
  apply (Period.total_iff _).mp f (fun k => y (k.2,k.1)) _ (j.2,j.1)
  intro s
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have e := hy s
  rw [Fintype.sum_prod_type] at e
  simpa only [joint,CM.row,mul_comm] using e

/-- The old and pure arithmetic representations on the same subgroup
give the profile of exactly the ordered joint row. -/
def profile (g : ℕ) (H : Subgroup Γ) (hH : H.index ≠ 0) :
    Profile g H P.joint :=
  (Triangular.profile P.flag (P.old.cyclic H hH) g).tensor (P.pure H g)

end Batch

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
