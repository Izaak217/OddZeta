module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientUniformUpper
public import OddZeta.V3.QuotientPrescribed
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientUniform · v3.0.0

Uniform versions of the shift-grid and rational-point recovery theorems.
A single degree-bounded rational multiplier works at the exact count R+1.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {s : ℕ}

/-- All shift grids at prime reciprocal powers, with their precise coprimality
condition on the step. The multiplier is chosen before b and h. -/
theorem uniform_shifts {S : Finset ℕ} {r d N : ℕ → ℕ}
    (hs : 4 ≤ s) (hne : S.Nonempty) (hp : ∀ i ∈ S, Nat.Prime i)
    (hn : ∀ i ∈ S, 0 < N i) (hr : ∀ i ∈ S, 0 < r i)
    (hd : ∀ i ∈ S, 0 < d i) (hk : ∀ i ∈ S, d i ≤ s) (K : ℚ[X]) :
    let D := circle ℚ s * grid S r d (primePoint ℚ N)
    ∃ B : ℚ[X], B.natDegree < D.natDegree ∧ ∀ b h : ℕ, h.Coprime (2 * ∏ i ∈ S, r i) →
      ∃ Y : ℕ → ℂ, Actual D K B s b h Y ∧
        Targets (generated Y (s + (∑ i ∈ S, r i * d i) + 2)) S r d (primePoint ℚ N) s := by
  intro D
  have hdisk (i : ℕ) (hi : i ∈ S) : ‖(primePoint ℚ N i : ℂ)‖ < 1 := by
    simpa [primePoint] using prime_disk (hp i hi) (hn i hi)
  obtain ⟨B,hB,hrec⟩ := uniform_upper hs hr (prime_ne_zero hp N)
    (sum_pos (fun i hi => Nat.mul_pos (hr i hi) (hd i hi)) hne)
    (prime_separated hp hn hr (by decide : 0 < 1)) hk hdisk K
  refine ⟨B,hB,?_⟩
  intro b h hh
  obtain ⟨ho,hcop⟩ := (admissible_step S r h).mp hh
  exact hrec b h ho (prime_separated hp hn hr ho.pos) hcop

/-- All finite sets of positive rational points in the unit interval.
The generated subfield contains the usual unscaled polylogarithms. -/
theorem uniform_points {I : Finset ℚ} {d : ℚ → ℕ}
    (hs : 4 ≤ s) (hne : I.Nonempty) (hx : ∀ x ∈ I, 0 < x)
    (hx' : ∀ x ∈ I, x < 1) (hd : ∀ x ∈ I, 0 < d x) (hk : ∀ x ∈ I, d x ≤ s)
    (K : ℚ[X]) :
    let D := circle ℚ s * grid I (fun _ => 1) d id
    ∃ B : ℚ[X], B.natDegree < D.natDegree ∧ ∀ b h : ℕ, Odd h →
      ∃ Y : ℕ → ℂ, Actual D K B s b h Y ∧
        CircleTargets (generated Y (s + (∑ x ∈ I, d x) + 2)) s ∧
        ∀ x ∈ I, ∀ j < d x, Lerch.li (x : ℂ) (s-j) ∈ generated Y (s + (∑ x ∈ I, d x) + 2) := by
  intro D
  have hdisk (x : ℚ) (hi : x ∈ I) : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_ratCast, abs_of_pos (by exact_mod_cast hx x hi : (0 : ℝ) < x)]
    exact_mod_cast hx' x hi
  obtain ⟨B,hB,hrec⟩ := uniform_upper (S := I) (x := id) (r := fun _ => 1) hs
    (fun _ _ => by decide) (fun i hi => (hx i hi).ne')
    (sum_pos (fun i hi => Nat.mul_pos (by decide : 0 < 1) (hd i hi)) hne)
    (points_separated hx (by decide : 0 < 1)) hk hdisk K
  refine ⟨B,hB,?_⟩
  intro b h hh
  obtain ⟨Y,hY,ht⟩ := hrec b h hh (points_separated hx hh.pos)
    (fun _ _ => Nat.coprime_one_right _)
  refine ⟨Y, hY, ?_⟩
  simpa only [one_mul] using ht.points


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
