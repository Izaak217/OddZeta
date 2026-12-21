module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic projection at one cyclotomic embedding · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology

variable {e M Q g : ℕ} [NeZero e] [NeZero Q]

/-- A phase rotation by j can be absorbed before an arbitrary automorphism
of the full circle. -/
theorem absorb (hQ : Q = e * M) (u : (ZMod Q)ˣ) (j : ZMod e) :
    ∃ a : ZMod e, ∀ b : ZMod Q, stdAddChar (orbitPoint M b a * u.val) =
      stdAddChar (b * u.val) * stdAddChar j := by
  let d : ZMod Q := orbitPoint M 0 j * (u⁻¹).val
  have hd : d * u.val = orbitPoint M 0 j := by
    unfold d
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hl : label e d = label e (0 : ZMod Q) := by
    have h0 : (e : ZMod Q) * d = 0 := by
      apply u.isUnit.mul_left_inj.mp
      rw [zero_mul, mul_assoc, hd, orbitPoint, zero_add, ← mul_assoc, ← Nat.cast_mul, ← hQ,
        ZMod.natCast_self, zero_mul]
    rw [label, label, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, h0,
      AddChar.map_zero_eq_one, one_pow]
  obtain ⟨a, ha⟩ := (same_label hQ _ _).mp hl
  refine ⟨a, fun b => ?_⟩
  have hb : orbitPoint M b a = b + d := by rw [← ha, orbitPoint, orbitPoint, zero_add]
  rw [hb, add_mul, hd, AddChar.map_add_eq_mul, orbit_phase hQ, AddChar.map_zero_eq_one, one_mul]

/-- Once a weighted logarithmic relation is known at one embedding,
the eigenarray gives every required rotation by reindexing. -/
theorem rotate_log (hQ : Q = e * M) (χ : AddChar (ZMod e) ℂ)
    (w : ZMod Q → ℂ) (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (u : (ZMod Q)ˣ) (t : ℂ) (h : (∑ b, w b *
      Ordinary.logValue (t * stdAddChar (b * u.val))) = 0) (j : ZMod e) :
    (∑ b, w b * Ordinary.logValue (t * stdAddChar (b * u.val) * stdAddChar j)) = 0 := by
  obtain ⟨a, ha⟩ := absorb hQ u j
  rw [← Equiv.sum_comp (Equiv.addRight ((M : ZMod Q) * a.val))] at h
  have hn : χ⁻¹ a ≠ 0 := (AddChar.val_isUnit χ⁻¹ a).ne_zero
  refine (mul_eq_zero.mp ?_).resolve_left hn
  rw [mul_sum, ← h]
  refine sum_congr rfl fun b _ => ?_
  change _ = w (orbitPoint M b a) * Ordinary.logValue (t * stdAddChar (orbitPoint M b a * u.val))
  rw [ha, orbit_weight χ w hc, mul_assoc t]
  ring

/-- The two-sided absolute-logarithm equation at a projected frequency.
This needs a single valuation of the logarithm at the chosen unit. -/
theorem log_limit (hQ : Q = e * M) (χ : AddChar (ZMod e) ℂ)
    (w : ZMod Q → ℂ) (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (u : (ZMod Q)ˣ) (t : ℂ) (ht : ‖t‖ < 1) (h : (∑ b, w b *
      Ordinary.logValue (t * stdAddChar (b * u.val))) = 0)
    (hg : 0 < g) (hge : g < e) :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ range n, term t (fun a => W w (u.val * a)) (e * k + g)) +
        ∑ k ∈ range n, term (star t) (fun a => W w (-(u.val * a))) (e * (k + 1) - g))
      atTop (𝓝 0) := by
  refine projected_limit hg hge ht.le w u ?_ ⟨0, fun j => ?_⟩
  · intro b j he
    have hu := congrArg norm he
    rw [norm_mul, norm_mul, phase_norm, phase_norm, norm_one, mul_one, mul_one] at hu
    exact ht.ne hu
  · simpa only [add_zero] using rotate_log hQ χ w hc u t h j


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
