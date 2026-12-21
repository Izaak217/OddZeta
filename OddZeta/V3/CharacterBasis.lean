module

import Batteries.Tactic.Lint
public import OddZeta.IntegralExtension
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Ring

/-! # Integral coordinates for additive regulators · v3.0.0

Finite generation over the integers supplies the source coordinates.
Torsion is killed only when passage to the regulator permits it.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Finset

variable {B X : Type} [AddCommGroup B]

/-- An additive archimedean regulator automatically annihilates torsion. -/
theorem regulator_torsion (L : B →+ (X → ℂ)) :
    Submodule.torsion ℤ B ≤ L.toIntLinearMap.ker := by
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  rw [Submonoid.smul_def] at ha
  have h := congrArg L.toIntLinearMap ha
  rw [map_smul, map_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (nonZeroDivisors.coe_ne_zero a)

/-- A finite integral source gives a uniform list of integer coordinates for
all embeddings. Extra coordinates can be set to zero to combine different weights. -/
theorem finite_coordinates [Module.Finite ℤ B] (L : B →+ (X → ℂ)) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d →
      ∃ (q : Fin d → B →+ ℤ) (r : Fin d → X → ℂ),
        ∀ b x, ∑ k, (q k b : ℂ) * r k x = L b x := by
  classical
  let T := Submodule.torsion ℤ B
  let E := T.liftQ L.toIntLinearMap (regulator_torsion L)
  let n := Module.finrank ℤ (B ⧸ T)
  let e := Module.finBasis ℤ (B ⧸ T)
  let q : Fin n → B →+ ℤ := fun i => ((e.coord i).comp T.mkQ).toAddMonoidHom
  let r : Fin n → X → ℂ := fun i => E (e i)
  have hs (b : B) (x : X) : ∑ i, (q i b : ℂ) * r i x = L b x := by
    let P : (B ⧸ T) →ₗ[ℤ] ℂ := (LinearMap.proj x).comp E
    have he := congrArg P (e.sum_repr (T.mkQ b))
    simp only [map_sum, map_smul, zsmul_eq_mul] at he
    exact he
  refine ⟨n, fun d hd => ?_⟩
  let Q : Fin d → B →+ ℤ := fun j => if h : j.val < n then q ⟨j.val, h⟩ else 0
  let R : Fin d → X → ℂ := fun j => if h : j.val < n then r ⟨j.val, h⟩ else 0
  refine ⟨Q, R, fun b x => ?_⟩
  rw [← hs]
  symm
  apply Fintype.sum_of_injective (Fin.castLE hd) (Fin.castLE_injective hd)
  · intro j hj
    have h : ¬j.val < n := fun h => hj ⟨⟨j.val, h⟩, rfl⟩
    simp only [Q, dite_eq_right h, AddMonoidHom.zero_apply, Int.cast_zero, zero_mul]
  · intro i
    simp only [Q, R, Fin.val_castLE, i.isLt, dite_eq_left]

end OddZeta.V3.Character

#lint+ docBlameThm

