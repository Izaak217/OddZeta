module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientTailoredUpper
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientPrescribed · v3.0.0

Specialization of the prescribed window theorem to the two classes
of grids in the statements.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow



variable {s h : ℕ}

/-- The prescribed shift-grid result with the exact arithmetic step condition. -/
theorem prescribed_shifts {S : Finset ℕ} {r d N : ℕ → ℕ}
    (hs : 1 < s) (hne : S.Nonempty) (hp : ∀ i ∈ S, Nat.Prime i)
    (hn : ∀ i ∈ S, 0 < N i) (hr : ∀ i ∈ S, 0 < r i)
    (hd : ∀ i ∈ S, 0 < d i) (hk : ∀ i ∈ S, d i ≤ s)
    (hh : h.Coprime (2 * ∏ i ∈ S, r i)) (b : ℕ) (K : ℚ[X]) :
    let D := circle ℚ s * grid S r d (primePoint ℚ N)
    ∃ (B : ℚ[X]) (Y : ℕ → ℂ), B.natDegree < D.natDegree ∧ Actual D K B s b h Y ∧
      Targets (generated Y (s + (∑ i ∈ S, r i * d i) + 1)) S r d (primePoint ℚ N) s := by
  obtain ⟨ho, hcop⟩ := (admissible_step S r h).mp hh
  apply tailored_upper hr (prime_ne_zero hp N)
    (sum_pos (fun i hi => Nat.mul_pos (hr i hi) (hd i hi)) hne) ho
    (prime_separated hp hn hr ho.pos) (prime_separated hp hn hr (by decide : 0 < 1))
    hcop hk _ hs
  intro i hi
  simpa [primePoint] using prime_disk (hp i hi) (hn i hi)

/-- Positive distinct rational points remain separated at every positive step. -/
theorem points_separated {I : Finset ℚ} (hx : ∀ x ∈ I, 0 < x) (hh : 0 < h) :
    Separated I (fun _ => 1) id h := by
  intro i hi j hj hne he
  simp only [id_eq, pow_one] at he
  exact hne ((pow_left_inj₀ (hx j hj).le (hx i hi).le hh.ne').mp he).symm

/-- Ordinary polylogarithms are the scaled length-one Lerch targets. -/
theorem Targets.points {I : Finset ℚ} {d : ℚ → ℕ} {E : Subfield ℂ}
    (ht : Targets E I (fun _ => 1) d id s) :
    CircleTargets E s ∧ ∀ x ∈ I, ∀ j < d x, Lerch.li (x : ℂ) (s-j) ∈ E := by
  refine ⟨ht.1, ?_⟩
  intro x hx j hj
  rw [Lerch.li_eq_mul_phi]
  apply E.mul_mem (SubfieldClass.ratCast_mem E _)
  simpa only [id_eq, Nat.cast_zero, zero_add, Nat.cast_one, div_one] using
    ht.2 x hx 0 (by decide : (0 : ℕ) < 1) j hj

/-- The prescribed window for any finite set of distinct rational interior
points, with the usual polylogarithms as outputs. -/
theorem prescribed_points {I : Finset ℚ} {d : ℚ → ℕ}
    (hs : 1 < s) (hne : I.Nonempty) (hx : ∀ x ∈ I, 0 < x)
    (hx' : ∀ x ∈ I, x < 1) (hd : ∀ x ∈ I, 0 < d x) (hk : ∀ x ∈ I, d x ≤ s)
    (hh : Odd h) (b : ℕ) (K : ℚ[X]) :
    let D := circle ℚ s * grid I (fun _ => 1) d id
    ∃ (B : ℚ[X]) (Y : ℕ → ℂ), B.natDegree < D.natDegree ∧ Actual D K B s b h Y ∧
      CircleTargets (generated Y (s + (∑ x ∈ I, d x) + 1)) s ∧
      ∀ x ∈ I, ∀ j < d x, Lerch.li (x : ℂ) (s-j) ∈ generated Y (s + (∑ x ∈ I, d x) + 1) := by
  intro D
  have hdisk (x : ℚ) (hi : x ∈ I) : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_ratCast, abs_of_pos (by exact_mod_cast hx x hi : (0 : ℝ) < x)]
    exact_mod_cast hx' x hi
  obtain ⟨B, Y, hB, hY, ht⟩ := tailored_upper (S := I) (x := id) (r := fun _ => 1)
    (fun _ _ => by decide) (fun i hi => (hx i hi).ne')
    (sum_pos (fun i hi => Nat.mul_pos (by decide : 0 < 1) (hd i hi)) hne) hh
    (points_separated hx hh.pos) (points_separated hx (by decide : 0 < 1))
    (fun _ _ => Nat.coprime_one_right _) hk hdisk hs K b
  refine ⟨B, Y, hB, hY, ?_⟩
  simpa only [one_mul] using ht.points


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
