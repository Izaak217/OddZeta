module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatSelection
public import OddZeta.V3.GammaWeightFermat

/-! # Algebraic recovery of the whole Gamma table · v3.0.0

The distribution relations hold modulo algebraic exponentials
after extending to the field of selected even powers. The proof also
handles imprimitive and negative rational arguments.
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

open GammaWeight (weight gamma exponent reading reading_exp reading_iff two_pi_mem Nonpole)
open GammaWeight.Dist (relativeLogs transfer_span log_relation logs_le)

namespace Selection

variable (S : Selection N)

/-- Every numerator is algebraic over the actual field of selected
powers. The only old constant required is pi. -/
theorem recovered (hp : (Real.pi : ℂ) ∈ B) (j : Num N) :
    IsAlgebraic (S.base B) (gamma j) := by
  let F := S.base B
  have ht : IsAlgebraic F (2*(Real.pi:ℂ)) :=
    isAlgebraic_algebraMap (A := ℂ) (⟨_,two_pi_mem hp F⟩ : F)
  have iff' (i : Num N) : reading i ∈ relativeLogs F ↔ IsAlgebraic F (gamma i) :=
    reading_iff ht (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (reading_exp i)
  have picked (i : S.I) : reading (S.a i) ∈ relativeLogs F := by
    apply (iff' _).mpr
    apply IsAlgebraic.of_pow (Nat.mul_pos (show 0 < 2 by decide) (NeZero.pos N))
    exact isAlgebraic_algebraMap (A := ℂ)
      (⟨_,IntermediateField.subset_adjoin B _ ⟨i,rfl⟩⟩ : F)
  exact (iff' j).mp (transfer_span weight reading (relativeLogs F)
    (fun q hq => logs_le F (log_relation (id : Num N → Num N) q hq))
    S.a picked (i := j) (by rw [S.span]; exact Submodule.subset_span ⟨j,rfl⟩))

/-- Arbitrary rational nonpoles with denominators dividing this level. -/
theorem rational (hp : (Real.pi : ℂ) ∈ B) {x : ℚ} (hx : Nonpole x) (h : x.den ∣ N) :
    IsAlgebraic (S.base B) (Complex.Gamma (x : ℂ)) := by
  have hr (c : ℚ) : IsAlgebraic (S.base B) (c : ℂ) :=
    (isAlgebraic_algebraMap (A := ℂ) c).tower_top (S.base B)
  by_cases hd : x.den = 1
  · obtain ⟨c,_,he⟩ := GammaWeight.integer hx hd
    rw [he]
    exact hr c
  obtain ⟨a,c,_,he⟩ := GammaWeight.reduce_at hx hd h
  rw [he]
  exact (hr c).mul (S.recovered hp a)

end Selection

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
