module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveProgression
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regrouping the logarithm sums after eliminating the odd residues · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology

variable {L e g : ℕ} [NeZero L] {V : ZMod L → ℂ} {u : (ZMod L)ˣ} {t : ℂ}

/-- Separate consecutive pairs of a partial sum. -/
theorem consecutive (w : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range (2 * n), w k = ∑ k ∈ range n, (w (2 * k) + w (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

/-- When a solution vanishes at odd residues, the leading divisor is
even and the period is odd, the surviving pairs have double step. -/
theorem Progression.double (h : Progression V u t e g)
    (hL : 2 ∣ L) (he : Odd e) (hg : 2 ∣ g) (hge : g < e)
    (hv : ∀ r : ZMod L, r.val % 2 = 1 → V r = 0) : Progression V u t (2 * e) g := by
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id
  have hh := h.comp ht
  have hz (a : (ZMod L)ˣ) (k : ℕ) (hk : ¬2 ∣ k) : V (a.val * (k : ZMod L)) = 0 := by
    apply hv
    have ht := unit_dvd a k hL
    omega
  obtain ⟨b,hb⟩ := he
  have hp (k : ℕ) : term t (fun a => V (u.val * a)) (e * (2 * k + 1) + g) = 0 := by
    have heq : e * (2 * k + 1) = 2 * (e * k + b) + 1 := by rw [hb]; ring
    rw [term, hz u _ (by omega), mul_zero]
  have hn (k : ℕ) : term (star t) (fun a => V ((-u).val * a)) (e * (2 * k + 1) - g) = 0 := by
    have heq : e * (2 * k + 1) = 2 * (e * k + b) + 1 := by rw [hb]; ring
    have hle := hge.le.trans (Nat.le_mul_of_pos_right e (Nat.succ_pos (2 * k)))
    rw [term, hz (-u) _ (by omega), mul_zero]
  unfold Progression
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, consecutive, hp, hn, add_zero, zero_add,
    show ∀ k : ℕ, e * (2 * k) = 2 * e * k by intro k; ring,
    show ∀ k : ℕ, e * (2 * k + 1 + 1) = 2 * e * (k + 1) by intro k; ring]

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
