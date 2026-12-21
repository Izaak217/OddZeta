module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianEven
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independence of the primitive logarithmic classes at a common level · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open Character.Kummer

variable {N : ℕ} [NeZero N] {V : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}

/-- The common-level character, regarded as a monoid homomorphism on units. -/
def character (χ : Regular N) : (ZMod N)ˣ →* ℂ where
  toFun b := χ.val.val b
  map_one' := map_one χ.val.val
  map_mul' b c := map_mul χ.val.val b.val c.val

/-- The embedding rows separate all the regular nonprincipal characters. -/
theorem independent_character :
    LinearIndependent ℂ (fun χ : Regular N ↦ fun b ↦ character χ b) := by
  apply (linearIndependent_monoidHom (ZMod N)ˣ ℂ).comp character
  intro χ ψ he
  exact Subtype.ext (Subtype.ext (MulChar.ext (fun b ↦ DFunLike.congr_fun he b)))

/-- The additive logarithmic norm at each common embedding extends
linearly on the whole bracket space. -/
theorem reading_exists (U : Universal v) (b : (ZMod N)ˣ) :
    ∃ L : V →ₗ[ℂ] ℂ, ∀ x : AlgNumbers, x ≠ 0 →
      L (v x) = (Real.log ‖(embedding b x : ℂ)‖ : ℂ) := by
  apply U (fun x ↦ (Real.log ‖(embedding b x : ℂ)‖ : ℂ))
  intro x y hx hy
  have hx' : (embedding b x : ℂ) ≠ 0 :=
    fun h ↦ (map_ne_zero _).mpr hx (Subtype.ext h)
  have hy' : (embedding b y : ℂ) ≠ 0 :=
    fun h ↦ (map_ne_zero _).mpr hy (Subtype.ext h)
  rw [map_mul]
  change (Real.log ‖(embedding b x : ℂ) * embedding b y‖ : ℂ) = _
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx') (norm_ne_zero_iff.mpr hy'),Complex.ofReal_add]

/-- The exact eigenvalues retain their primitive Gauss factors. -/
theorem read_index (U : Universal v) (b : (ZMod N)ˣ) (χ : Regular N) :
    (reading_exists U b).choose (unit v (index χ)) =
      character χ b * (index χ).val.value := by
  have he : character χ b = (index χ).val.χ (ZMod.unitsMap (index_dvd χ) b) := by
    change χ.val.val b = _
    rw [← index_recovers χ,DirichletCharacter.changeLevel_eq_cast_of_dvd]
    rfl
  rw [he]
  apply unit_read _ _ ((reading_exists U b).choose.restrictScalars AlgNumbers)
  intro a
  rw [LinearMap.restrictScalars_apply,(reading_exists U b).choose_spec _ (modulus_ne _ a),
    embedding_modulus (index_dvd χ)]
  let t := a * ZMod.unitsMap (index_dvd χ) b
  exact congrArg (fun z : ℝ ↦ (Real.log z : ℂ)) (Complex.norm_of_nonneg (modulus_pos (index χ) t).le)

/-- Dirichlet nonvanishing and Artin independence certify the full
algebraic rank, before any conjectural period implication is used. -/
theorem independent_unit (U : Universal v) :
    LinearIndependent AlgNumbers (fun χ : Regular N ↦ unit v (index χ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc χ
  let d : Regular N → ℂ := fun ψ ↦ (c ψ : ℂ) * (index ψ).val.value
  have he : ∑ ψ, d ψ • (fun b ↦ character ψ b) = 0 := by
    funext b
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    have ht := congrArg ((reading_exists U b).choose.restrictScalars AlgNumbers) hc
    rw [map_sum,map_zero] at ht
    refine Eq.trans ?_ ht
    refine sum_congr rfl fun ψ _ ↦ ?_
    rw [map_smul,LinearMap.restrictScalars_apply,read_index U b ψ,Algebra.smul_def]
    change (c ψ : ℂ) * (index ψ).val.value * character ψ b =
      (c ψ : ℂ) * (character ψ b * (index ψ).val.value)
    ring
  have hz := (Fintype.linearIndependent_iff.mp independent_character d he) χ
  exact Subtype.ext ((mul_eq_zero.mp hz).resolve_right (index χ).val.value_ne)

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
