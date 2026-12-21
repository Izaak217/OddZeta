module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingRestriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Changing the phase denominator in a relation of brackets · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {e M Q T : ℕ} [NeZero e] [NeZero Q] [NeZero T]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [NeZero T] in
/-- The full phase level given by the actual support is positive. -/
theorem support_level_pos (e : ℕ) [NeZero e] (w : ZMod Q → ℂ) :
    0 < e * supportLCM e w := Nat.mul_pos (NeZero.pos _) (supportLCM_pos e w)

/-- At the least level of its support, an eigenrelation has the same value
on every profile of the actual phase. This includes the complementary brackets. -/
theorem reindex (hQ : Q = e * M) (χ : AddChar (ZMod e) ℂ)
    (w : ZMod Q → ℂ) (hw : w ≠ 0) (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (hT : T = e * supportLCM e w) (x : ℂ → V) (ρ : V →ₗ[ℂ] V)
    (hx : ∀ b : ZMod Q, ρ (x (stdAddChar b)) = x (stdAddChar (b + (M : ZMod Q)))) :
    ∃ w' : ZMod T → ℂ, w' ≠ 0 ∧ orders e w' = orders e w ∧
      supportLCM e w' = supportLCM e w ∧
      (∀ j, w' (j + (supportLCM e w : ZMod T)) = (χ 1)⁻¹ * w' j) ∧
      (∀ j : ZMod T, ρ (x (stdAddChar j)) = x (stdAddChar (j + (supportLCM e w : ZMod T)))) ∧
      (∑ j, w' j • x (stdAddChar j)) = ∑ b, w b • x (stdAddChar b) := by
  have h : T ∣ Q := by
    have hd := Nat.mul_dvd_mul_left e (supportLCM_dvd hQ w)
    rwa [← hT, ← hQ] at hd
  have he := orders_restrict h hT w dvd_rfl
  refine ⟨_, restriction_nonzero h hT w dvd_rfl hw, he, by rw [supportLCM, supportLCM, he],
    restriction_weight h hQ hT χ w hc, ?_, ?_⟩
  · intro j
    have ha := restriction_action h hQ hT (fun b => x (stdAddChar b)) ρ hx j
    simpa only [Function.comp_apply, phase_inclusion] using ha
  · simpa only [Function.comp_apply, phase_inclusion] using
      sum_restrict h hT w dvd_rfl (fun b => x (stdAddChar b))


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
