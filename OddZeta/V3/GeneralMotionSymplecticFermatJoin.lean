module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatCyclic
public import OddZeta.V3.GammaToricLaurent

/-! # Clearing the distinguished Fermat columns · v3.0.0

Use only the identity embedding in the clearing equation. Its common
shift multiplies all target values by the same nonzero scalar. The
arithmetic test keeps every conjugate column.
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

variable {L : Type} [Field L] [Algebra L ℂ]

/-- Extend the coefficient matrix by zero on every nonidentity conjugate. -/
def pad (a : A → I → B) (x : A × I × (ZMod N)ˣ) :=
  if x.2.2 = 1 then a x.1 x.2.1 else 0

namespace Batch

variable {a : A → I → B} (P : Batch T d M (pad (N := N) a))

/-- The identity section recovers the original coefficient equation,
up to the common nonzero shift of all Laurent monomials. -/
theorem shifted {z : A → ℂ} {δ : ℂ}
    (hv : ∀ b, (∑ i, a b i • GammaToric.period (d i)) = δ * z b) (b : A) :
    (∑ j, pad (N := N) a (b,j) • P.value j) =
      (GammaToric.period (fun _ : Num N => M) * δ) * z b := by
  rw [Fintype.sum_prod_type,mul_assoc,← hv,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single 1]
  · have he : P.value (i,1) = GammaToric.period (fun j => M + d i j) := P.evaluate _
    rw [he,GammaToric.period_add (fun _ => M) (d i)]
    simp [pad,Algebra.smul_def,mul_left_comm]
  · intro u _ hu
    simp only [pad,ite_eq_right hu,zero_smul]
  · simp

include P in
/-- Clear any number of target values in one common comparison. The
arithmetic profiles of that very row work for every genus bound and
every finite restriction of the given group. -/
theorem coefficient_row (hN : 2 ≤ N) (hi : Function.Injective (fun i => symbol (d i)))
    (hp : 0 < M) (hm : ∀ i u, |symbol (d i) u| < M)
    (target : A → L) (δ : ℂ) (hn : δ ≠ 0)
    (hv : ∀ b, (∑ i, a b i • GammaToric.period (d i)) = δ * algebraMap L ℂ (target b)) :
    ∃ row : OldRow T target, ∀ g (H : Subgroup Γ), H.index ≠ 0 →
      Nonempty (Profile g H row.r) :=
  ⟨joinOld P.pair P.old P.compared (P.cyclic hN hi hp hm) target _
    (mul_ne_zero (GammaToric.period_ne _) hn) (P.shifted hv),
    fun g H hH => ⟨P.profile g H hH⟩⟩

end Batch

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
