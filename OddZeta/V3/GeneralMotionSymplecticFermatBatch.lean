module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticPureProfile
public import OddZeta.V3.GammaJacobiWitness
public import OddZeta.V3.GammaWeightBeta
public import OddZeta.V3.GeneralMotionSymplecticSuccessor

/-! # One common group for a finite packet of Fermat coefficients · v3.0.0

The coefficient index is arbitrary and independent of the Fermat
support. The old triangular row, the split diagonal action and their
comparison are all on the same arithmetic group and in the same
coefficient field.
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

/-- A finite family of old coefficients together with the synchronized
Fermat presentation for shift M. No twisted cyclicity is assumed. -/
structure Batch (T : RowTheory Γ K) (d : I → Num N → ℤ) (M : ℤ) (c : A → B) where
  /-- One cleared old row for all requested coefficients. -/
  old : OldRow T c
  /-- A weight-compatible order on its basis. -/
  [order : LinearOrder old.B]
  /-- Graded characters of the old row. -/
  diag : old.B → Γ → K
  /-- Actual triangular translation coefficients. -/
  flag : CM.Flag old.r diag
  /-- Synchronized diagonal arithmetic action on the conjugate columns. -/
  χ : I × (ZMod N)ˣ → Γ → K
  /-- Character multiplication on the same arithmetic group. -/
  mult : ∀ i g h, χ i (g*h) = χ i g * χ i h
  /-- Character values are nonzero. -/
  nz : ∀ i g, χ i g ≠ 0
  /-- One split Frobenius on the common group. All finite restrictions
  use powers of that single element. -/
  probe : ∃ (p m : ℕ) (_ : Fact p.Prime) (L : Type) (_ : CommGroup L)
    (P : GammaToric.Split L N p m), Nonempty (GammaToric.Split.Witness P d M χ diag)
  /-- The simultaneous numerical column. -/
  value : I × (ZMod N)ˣ → ℂ
  /-- Actual Laurent periods in the distinguished embedding. -/
  evaluate : ∀ i, value (i,1) = ∏ j, GammaWeight.beta j ^ (M+d i j)
  /-- The common comparison on every projected column. -/
  compared : T.presented _ (fun g i => χ i g) value
  /-- Admissibility of the product comparison. -/
  pair : PairClosed T

/-- Availability in a fixed period theory, with coefficient lists
independent of the geometric support and its conjugate columns. -/
def Available (T : RowTheory Γ K) (B : IntermediateField ℚ ℂ) (N : ℕ) [NeZero N] : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (d : I → Num N → ℤ) (M : ℤ),
    (∀ i j, 0 < M+d i j) → ∀ c : A → B, Nonempty (Batch T d M c)

attribute [instance] Batch.order

namespace Batch

variable (P : Batch T d M c)

/-- The diagonal representation on any subgroup after the common
field of definition has been chosen. -/
def characters (H : Subgroup Γ) : H →* (I × (ZMod N)ˣ → K) where
  toFun s i := P.χ i s.val
  map_one' := by
    funext i
    have he := P.mult i 1 1
    rw [one_mul] at he
    exact mul_left_cancel₀ (P.nz i 1) (he.symm.trans (mul_one _).symm)
  map_mul' s t := funext fun i => P.mult i s.val t.val

/-- The synchronized characters are coordinates of a commuting action. -/
def pure (H : Subgroup Γ) (g : ℕ) :
    Profile g H (fun s i => P.χ i s) :=
  Profile.commuting (σ := P.characters H)
    (fun i => ⟨_,.linear (LinearMap.proj i),fun _ => rfl⟩) (fun _ _ => Commute.all _ _) g

end Batch

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
