module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingProjection
public import OddZeta.V3.LerchDampingArch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absolute logarithms of arbitrary conjugates and their rotations · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open Filter ZMod
open scoped Topology

variable {e g Q : ℕ} [NeZero e] [NeZero Q] {t : ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The absolute logarithm functionals at all rotations of the same embedding.
The sign is minus the usual logarithm. No vanishing on a unit space is assumed. -/
def LogOrbit (e : ℕ) [NeZero e] (x : ZMod Q → V) (u : (ZMod Q)ˣ) (t : ℂ) : Prop :=
  (∀ (b : ZMod Q) (j : ZMod e), t * stdAddChar (b * u.val) * stdAddChar j ≠ 1) ∧
  ∀ j : ZMod e, ∃ L : V →ₗ[ℂ] ℂ, ∀ b, L (x b) =
    Ordinary.logValue (t * stdAddChar (b * u.val) * stdAddChar j)

/-- Normalize an arbitrary embedded root, including outside the unit disk.
The common constant survives evaluation and vanishes only at the projection. -/
theorem rotated_limit (hg : 0 < g) (hge : g < e) (w : ZMod Q → ℂ) (x : ZMod Q → V)
    (hz : (∑ b, w b • x b) = 0) (u : (ZMod Q)ˣ) (hL : LogOrbit e x u t) :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ range n, term (disk t) (fun a => W w (u.val * a)) (e * k + g)) +
        ∑ k ∈ range n, term (star (disk t)) (fun a => W w (-(u.val * a))) (e * (k + 1) - g))
      atTop (𝓝 0) := by
  have ht (b : ZMod Q) (j : ZMod e) :=
    disk_log (t := t) (η := stdAddChar (b * u.val) * stdAddChar j)
      (by rw [norm_mul, phase_norm, phase_norm, mul_one])
      (by rw [← mul_assoc]; exact hL.1 b j)
  simp only [← mul_assoc] at ht
  refine projected_limit hg hge (norm_disk_le t) w u (fun b j => (ht b j).1)
    ⟨if ‖t‖ ≤ 1 then 0 else -(Real.log ‖t‖ : ℂ), ?_⟩
  intro j
  obtain ⟨L, h⟩ := hL.2 j
  have he := congrArg L hz
  simp only [map_sum, _root_.map_smul, smul_eq_mul, map_zero, h] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun b _ => ?_
  rw [(ht b j).2]


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
