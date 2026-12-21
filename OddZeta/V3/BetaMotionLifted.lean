module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionRelative
import Mathlib.Tactic.Ring

/-! # Multiplying the marked lifts and restoring the puncture scales · v3.0.0

The left factor acts trivially on compact absolute coordinates. The
right factor is arbitrary. This more general product is needed to
vary the marked path readings above a fixed old and pure orbit point.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

namespace Relative

variable {Γ K I S : Type} [Group Γ] [Field K] [Algebra ℚ_[2] K] [CommGroup S]
    {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)] {π : Γ →* S} {τ : Γ →* Kˣ}
    {P : ∀ i, Polarization K (q i)} {p : Γ → First K q J} {d : Γ → Dual K q J}
    {D : Arithmetic π τ P p} (R : Relative D d) [CharZero K]

/-- The central cross term is obtained from the actual action on a
single marked path, with its normalized puncture coordinates. -/
theorem lifted (L : PoleMarkings D d) {h : Γ} (hh : h ∈ π.ker) (g : Γ) :
    R.normalized (h*g) = R.normalized h + R.normalized g + cross P (p h) (p g) := by
  funext i b
  rcases b with ⟨⟨j,k⟩,hjk⟩
  let t : Punct (q i) j := ⟨k,hjk⟩
  let w := (R.row i j g (1,0,0)).2.2
  have hs := R.closed_shift L hh i j t (p g i j) w
  have hm : R.row i j (h*g) (1,0,0) =
      R.row i j h (1,0,0) + R.row i j h (0,p g i j,w) := by
    rw [map_mul,mul_apply_eq_comp,R.marked g,← map_add]
    congr 1
    ext <;> simp [w]
  change (R.pair i j t).normalizer * (R.row i j (h*g) (1,0,0)).2.2 t =
    (R.pair i j t).normalizer * (R.row i j h (1,0,0)).2.2 t +
    (R.pair i j t).normalizer * w t +
    (P i).ψ (rotate (P i).ζ (index t.val.2) (p h i t.val.1)) (p g i j)
  rw [hm,Prod.snd_add,Prod.snd_add,Pi.add_apply,← hs]
  ring

/-- In particular these are the required coordinates on the pure kernel. -/
theorem law (L : PoleMarkings D d) : Law π.ker p R.normalized (cross P) where
  first _ hh g _ := D.split.add hh g
  centre _ hh g _ := R.lifted L hh g

/-- The diagonal linear map restoring the actual puncture coordinates. -/
def restore : Centre K q J →ₗ[K] Centre K q J where
  toFun u i b := (R.scale i b)⁻¹ * u i b
  map_add' u v := by funext i b; exact mul_add _ _ _
  map_smul' a u := by funext i b; exact mul_left_comm _ a _

/-- On a moved path the result is its unscaled reading. -/
theorem restore_normalized (g : Γ) : R.restore (R.normalized g) = R.raw g := by
  funext i b
  exact inv_mul_cancel_left₀ (R.pair i b.val.1 ⟨b.val.2,b.property⟩).normalizer_ne _

/-- The unscaled central entries still range freely. -/
theorem restore_surjective : Function.Surjective R.restore := by
  intro u
  refine ⟨fun i b => R.scale i b * u i b,?_⟩
  funext i b
  exact inv_mul_cancel_left₀ (R.pair i b.val.1 ⟨b.val.2,b.property⟩).normalizer_ne _

end Relative
end OddZeta.V3.Beta

#lint+ docBlameThm
