module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchKummer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating conjugate directions by their odd and even projections · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open Symbols

variable {P V : Type} [AddCommGroup V] [Module ℂ V]

/-- The two steps in each conjugate pair are exchanged by the linear action
of conjugation. Only their differences need to be independent across pairs. -/
structure Pairs (P V : Type) [AddCommGroup V] [Module ℂ V] where
  /-- Linear extension of the conjugation action on brackets. -/
  σ : V →ₗ[ℂ] V
  /-- The two step directions. -/
  step : P → Bool → V
  /-- Conjugation exchanges the two directions. -/
  swap : ∀ p b, σ (step p b) = step p (!b)
  /-- Distinct odd directions are independent. -/
  independent : LinearIndependent ℂ (fun p => step p false - step p true)
  /-- The even direction of each pair is nonzero. -/
  positive : ∀ p, step p false + step p true ≠ 0

namespace Pairs

variable (D : Pairs P V)

/-- The signed value of a normalized odd functional on the chosen pair. -/
def sign (b : Bool) : ℂ := if b then -1 else 1

/-- Both signs are nonzero. -/
theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by cases b <;> simp [sign]

/-- Prescribe an arbitrary coordinate on the independent odd directions. -/
theorem coordinate_exists (p : P) :
    ∃ f : Module.Dual ℂ V, ∀ q, f (D.step q false - D.step q true) =
      if q = p then 1 else 0 := by
  obtain ⟨f, hf⟩ := firstMotion_surjective D.independent (fun _ => 0) (Pi.single p 1)
  exact ⟨f, fun q => by simpa only [firstMotion, zero_add, Pi.single_apply] using congrFun hf q⟩

/-- A functional on the odd projection, with scalar 2 absorbed in the choice. -/
def oddTest (p : P) : Module.Dual ℂ V :=
  (D.coordinate_exists p).choose - (D.coordinate_exists p).choose.comp D.σ

/-- Odd functionals vanish on every fixed vector, in particular all radial steps. -/
theorem odd_fixed (p : P) {z : V} (hz : D.σ z = z) : D.oddTest p z = 0 := by
  rw [oddTest, LinearMap.sub_apply, LinearMap.comp_apply, hz, sub_self]

/-- The odd test selects just one pair, taking opposite values there. -/
theorem odd_step (p q : P) (b : Bool) :
    D.oddTest p (D.step q b) = if q = p then sign b else 0 := by
  have he := (D.coordinate_exists p).choose_spec q
  rw [oddTest, LinearMap.sub_apply, LinearMap.comp_apply, D.swap]
  rw [map_sub] at he
  cases b
  · exact he
  · simp only [Bool.not_true, sign, ite_true]
    rw [← neg_sub, he]
    split_ifs <;> simp

/-- Normalize a functional on the sum of the two conjugate steps. -/
theorem sum_coordinate (p : P) :
    ∃ f : Module.Dual ℂ V, f (D.step p false + D.step p true) = 1 :=
  Module.Projective.exists_dual_eq_one ℂ (D.positive p)

/-- A normalized functional on the even projection. -/
def evenTest (p : P) : Module.Dual ℂ V :=
  (D.sum_coordinate p).choose + (D.sum_coordinate p).choose.comp D.σ

/-- The even test kills steps in the negative eigenspace, including circle arguments. -/
theorem even_anti (p : P) {z : V} (hz : D.σ z = -z) : D.evenTest p z = 0 := by
  rw [evenTest, LinearMap.add_apply, LinearMap.comp_apply, hz, map_neg, add_neg_cancel]

/-- Both members of the selected pair have even test equal to one. -/
theorem even_step (p : P) (b : Bool) : D.evenTest p (D.step p b) = 1 := by
  rw [evenTest, LinearMap.add_apply, LinearMap.comp_apply, D.swap, ← map_add]
  cases b
  · exact (D.sum_coordinate p).choose_spec
  · rw [add_comm (D.step p true) (D.step p (!true))]
    exact (D.sum_coordinate p).choose_spec

/-- The second slot of the alternating test separates the two conjugates. -/
def sideTest (p : P) (b : Bool) : Module.Dual ℂ V :=
  (2 : ℂ)⁻¹ • (D.evenTest p + sign b • D.oddTest p)

/-- Exact separation without selecting a basis for the whole ambient space. -/
theorem side_step (p : P) (b c : Bool) :
    D.sideTest p b (D.step p c) = if c = b then 1 else 0 := by
  simp only [sideTest, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    D.even_step, D.odd_step]
  cases b <;> cases c <;> norm_num [sign]

/-- The two steps in a given pair are independent, whether or not their norms
are shared by other pairs. -/
theorem step_independent (p : P) : LinearIndependent ℂ (D.step p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have he := congrArg (D.sideTest p b) hc
  simpa only [map_sum, map_smul, D.side_step, smul_eq_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true, map_zero] using he

end Pairs


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
