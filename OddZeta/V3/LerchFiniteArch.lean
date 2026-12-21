module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchFiniteTail
public import OddZeta.V3.LerchDampingSupportLimit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quadratic bound for the reduced shift denominator · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Lerch.Damping


open Finset
open scoped Classical

variable {e M Q : ℕ} [NeZero e] [NeZero Q] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A relation modulo a rotation-fixed subspace forces a quadratic bound in the
lcm of the phase orders. The estimate is uniform over all the support sizes. -/
theorem support_quadratic {D : ℕ}
    (hQ : Q = e * M) (χ : AddChar (ZMod e) ℂ)
    (hi : Function.Injective χ) (w : ZMod Q → ℂ) (hw : w ≠ 0)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (x : ZMod Q → V) (U : Submodule ℂ V) (hU : (∑ b, w b • x b) ∈ U)
    (ρ : V →ₗ[ℂ] V) (hρ : ∀ y ∈ U, ρ y = y) (hx : ∀ b, ρ (x b) = x (b + M))
    (ho : ∀ u : (ZMod Q)ˣ, ∃ t : ℂ, LogOrbit e x u t ∧ disk t ≠ 0 ∧
      (M : ℝ) ≤ ‖1-((disk t)^e)^M‖ * (2:ℝ)^(D*M)) :
    e ≤ 4*(D+3)*M^2 := by
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => NeZero.ne Q (by rw [hQ,h,mul_zero])
  have hh : 2*M ≤ 4*(D+3)*M^2 := by
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul_right M (by nlinarith)
  by_cases he : 2*M ≤ e
  · have he1 : 1 < e := by omega
    obtain ⟨g,u,hg,hdiv,hn,hm,hs⟩ := support_limit hQ he1 χ hi w hw hc x U hU ρ hρ hx
    have hgm := Nat.le_of_dvd hM hdiv
    obtain ⟨t,hL,ht,hZ⟩ := ho u
    have h0 (k : ℕ) : ((k + e*M : ℕ) : ZMod Q) = k := by
      rw [← hQ, Nat.cast_add,ZMod.natCast_self,add_zero]
    have hb := filter_denominator hg hM (by omega : 2*g ≤ e) (norm_disk_le t)
      ht hZ (fun a => W w (u.val*a)) (fun a => W w (-(u.val*a)))
      (fun k => by rw [h0]) (fun k => by rw [h0]) hn (fun k => hm _) (fun k => hm _)
      (hs t (by omega) hL)
    refine hb.trans ?_
    rw [sq, ← mul_assoc]
    apply Nat.mul_le_mul _ hgm
    nlinarith
  · exact (le_of_not_ge he).trans hh

end OddZeta.V3.Lerch.Damping

#lint+ docBlameThm
