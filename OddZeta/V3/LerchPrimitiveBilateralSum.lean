module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveBilateral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absolute convergence on a two-sided progression · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology

variable {Q e g : ℕ} [NeZero Q]

/-- The negative indices on the progression are exactly
`-(e(k+1)-g)`, with no duplicated central term. -/
theorem progression_neg (hge : g < e) (k : ℕ) :
    (e : ℤ) * (-(k + 1 : ℤ)) + g = -((e * (k + 1) - g : ℕ) : ℤ) := by
  have hh : g ≤ e * (k + 1) := hge.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rw [Nat.cast_sub hh,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

/-- The finite two-sided projected equation yields the ordinary absolutely
convergent sum on the whole integer progression. -/
theorem bilateral_hasSum {r γ : ℂ} (hr : star r = r) (hγ : ‖γ‖ = 1)
    (ht : ‖r * γ‖ < 1) (w : ZMod Q → ℂ) (u : ZMod Q) (hge : g < e)
    (hl : Tendsto (fun n : ℕ =>
      (∑ k ∈ range n, term (r * γ) (fun a => W w (u * a)) (e * k + g)) +
        ∑ k ∈ range n, term (star (r * γ)) (fun a => W w (-(u * a))) (e * (k + 1) - g))
      atTop (𝓝 0)) :
    HasSum (fun k : ℤ ↦ bilateral r γ w u (e * k + g)) 0 := by
  let f : ℕ → ℂ := fun k ↦ term (r * γ) (fun a => W w (u * a)) (e * k + g)
  let h : ℕ → ℂ := fun k ↦ term (star (r * γ)) (fun a => W w (-(u * a))) (e * (k + 1) - g)
  have he : 0 < e := Nat.zero_lt_of_lt hge
  have hf : Summable f :=
    (terms_summable ht w (fun a ↦ u * a)).comp_injective
      (show Function.Injective (fun k ↦ e * k + g) from
        fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left he (Nat.add_right_cancel h))
  have hi : StrictMono (fun k ↦ e * (k + 1) - g) := by
    apply strictMono_nat_of_lt_succ
    intro k
    simp only [Nat.mul_succ]
    omega
  have hh : Summable h :=
    (terms_summable (show ‖star (r * γ)‖ < 1 from (norm_star _).trans_lt ht)
      w (fun a ↦ -(u * a))).comp_injective hi.injective
  have hs : (∑' k, f k) + (∑' k, h k) = 0 := tendsto_nhds_unique
    (hf.hasSum.tendsto_sum_nat.add hh.hasSum.tendsto_sum_nat) hl
  rw [← hs]
  apply HasSum.of_nat_of_neg_add_one
  · refine hf.hasSum.congr_fun fun k ↦ ?_
    dsimp only [f]
    rw [← bilateral_nat, Nat.cast_add,Nat.cast_mul]
  · refine hh.hasSum.congr_fun fun k ↦ ?_
    dsimp only [h]
    rw [progression_neg hge, bilateral_neg hr hγ]

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
