module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionGeometry

/-! # Restoring the actual marked path readings · v3.0.0

Undo each chosen puncture normalization and its compact correction.
The resulting linear map is onto the entire affine array. Applied to
the geometric readings, it gives precisely the original path entries.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Module
open Beta (Slot index)

variable {Γ K I : Type} [Group Γ] [Field K]
    {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    {P : ∀ i, Polarization K (q i)} {p : Γ → First K q J}
    {ρ : ∀ i, Γ →* End K (Plane K (q i))} {τ : Γ →* Kˣ}

namespace Geometry

variable (R : Geometry P ρ τ p)

/-- The scalar used to normalize one chosen puncture. -/
def scale (i : I) (b : Pole (q i) (J i)) : K :=
  (R.pair i b.val.1 ⟨b.val.2,b.property⟩).normalizer

/-- The compact correction to the scalar reading. -/
def tilt (i : I) (b : Pole (q i) (J i)) : Plane K (q i) →ₗ[K] K :=
  (R.pair i b.val.1 ⟨b.val.2,b.property⟩).tilt

/-- The inverse change of coordinates on all retained first and central entries. -/
def restore : (First K q J × Centre K q J) →ₗ[K] (Affine q J → K) where
  toFun y := readAffine y.1 (fun i b =>
    (R.scale i b)⁻¹ * (y.2 i b - R.tilt i b (y.1 i b.val.1)))
  map_add' u v := by
    funext a
    rcases a with c|⟨i,b⟩
    · rfl
    · simp only [readAffine,Sum.elim_inr,Pi.add_apply,Prod.fst_add,Prod.snd_add,
        map_add,add_sub_add_comm,mul_add]
  map_smul' a u := by
    funext t
    rcases t with c|⟨i,b⟩
    · rfl
    · simp only [readAffine,Sum.elim_inr,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,
        RingHom.id_apply,map_smul,← smul_sub,mul_smul_comm]

variable [CharZero K]

/-- Nondegeneracy of every marked puncture scale. -/
theorem scale_ne (i : I) (b : Pole (q i) (J i)) : R.scale i b ≠ 0 :=
  (R.pair i b.val.1 ⟨b.val.2,b.property⟩).normalizer_ne

/-- The corrected orbit reads the actual coordinates after restoration. -/
theorem restore_normalized (g : Γ) :
    R.restore (p g,R.normalized g) = readAffine (p g) (R.raw g) := by
  funext a
  rcases a with c|⟨i,b⟩
  · rfl
  · change (R.scale i b)⁻¹ * (R.scale i b * R.raw g i b +
      R.tilt i b (p g i b.val.1) - R.tilt i b (p g i b.val.1)) = R.raw g i b
    rw [add_sub_cancel_right,inv_mul_cancel_left₀ (R.scale_ne i b)]

/-- No actual affine coordinate is lost when making the temporary correction. -/
theorem restore_surjective : Function.Surjective R.restore := by
  intro y
  obtain ⟨v,z,rfl⟩ := read_surjective y
  refine ⟨(v,fun i b => R.scale i b * z i b + R.tilt i b (v i b.val.1)),?_⟩
  funext a
  rcases a with c|⟨i,b⟩
  · rfl
  · change (R.scale i b)⁻¹ * (R.scale i b * z i b +
      R.tilt i b (v i b.val.1) - R.tilt i b (v i b.val.1)) = z i b
    rw [add_sub_cancel_right,inv_mul_cancel_left₀ (R.scale_ne i b)]

end Geometry
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
