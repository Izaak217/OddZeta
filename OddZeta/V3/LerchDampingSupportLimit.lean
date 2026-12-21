module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingOrbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A nonzero eigenarray forces a simultaneous two-sided logarithm limit · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open Filter
open scoped Topology

variable {e M Q : ℕ} [NeZero e] [NeZero Q] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A nonzero eigenrelation modulo fixed classes supplies a maximal frequency
whose two-sided series converges to zero whenever g < e. The embedding and the
comparison between g and e may be selected after the frequency is known. -/
theorem support_limit (hQ : Q = e * M) (he : 1 < e) (χ : AddChar (ZMod e) ℂ)
    (hi : Function.Injective χ) (w : ZMod Q → ℂ) (hw : w ≠ 0)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (x : ZMod Q → V) (U : Submodule ℂ V) (hU : (∑ b, w b • x b) ∈ U)
    (ρ : V →ₗ[ℂ] V) (hρ : ∀ y ∈ U, ρ y = y) (hx : ∀ b, ρ (x b) = x (b + M)) :
    ∃ g : ℕ, ∃ u : (ZMod Q)ˣ, 0 < g ∧ g ∣ M ∧ W w (u.val * g) ≠ 0 ∧
      (∀ v, ‖W w v‖ ≤ ‖W w (u.val * g)‖) ∧ ∀ t : ℂ, g < e → LogOrbit e x u t →
      Tendsto (fun n : ℕ =>
        (∑ k ∈ range n, term (disk t) (fun a => W w (u.val * a)) (e * k + g)) +
          ∑ k ∈ range n, term (star (disk t)) (fun a => W w (-(u.val * a))) (e * (k + 1) - g))
        atTop (𝓝 0) := by
  obtain ⟨g, u, hg, hd, hn, hm⟩ := maximal_frequency hQ χ hi w hw hc
  have hz := fixed_zero he χ hi w hc x U hU ρ hρ hx
  exact ⟨g, u, hg, hd, hn, hm, fun _ hge hL => rotated_limit hg hge w x hz u hL⟩


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
