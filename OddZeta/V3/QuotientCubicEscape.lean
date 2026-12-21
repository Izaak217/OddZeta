module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientFiniteness
public import OddZeta.V3.QuotientBridge
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCubicEscape · v3.0.0

The origin bound and the passage from the original multiplier
to a fixed source also work at order three. Here we use precisely
the inequalities needed at each step.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction.Cubic

open Polynomial Finset

open Filter

open Topology

variable {N h : ℕ → ℕ} {s : ℕ} {b : ℂ} {χ : Bool → ℂ} {D : Source ℂ}

/-- Along any fixed pair of phases, a sequence of selecting rows cannot
satisfy N → ∞ and h/N → 0. No lower bound on h apart from positivity is used. -/
theorem origin_bound {ι : Type*} [Fintype ι] {x : ι → ℚ} (r : ι → ℕ)
    (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1)
    (hs : 3 ≤ s) (hh : ∀ n, 0 < h n) (hb : b ^ 2 = -1)
    (hχ : ∀ n t, point D.a t ^ N n = χ t) (hstep : ∀ n t, point D.a t ^ h n = point b t)
    (he : ∀ n, Selects D s (N n) (h n) (product r (fun i => (x i : ℂ) ^ h n)))
    (hN : Tendsto N atTop atTop)
    (hy : Tendsto (fun n => (h n : ℂ) / N n) atTop (𝓝 0)) : False := by
  let P : ℕ → ℂ[X] := fun n => product r (fun i => (x i : ℂ) ^ h n)
  obtain ⟨Q, hq⟩ := Classical.axiomOfChoice (fun n => he n)
  have hlow : ∀ n, circle ℂ (s - 1) ∣ X ^ N n * (P n * Q n).comp (X ^ h n) - D.A := by
    intro n
    obtain ⟨c, hc⟩ := (hq n).2
    have hd : circle ℂ (s - 1) ∣ circle ℂ s := pow_dvd_pow _ (Nat.sub_le _ _)
    have hz := dvd_add (hd.trans hc) (dvd_mul_of_dvd_right
      (dvd_mul_right (circle ℂ (s - 1)) D.B) (C c))
    rw [← sub_sub, sub_add_cancel] at hz
    exact hz
  let R := fun n => ((h n : ℂ) / N n) ^ (s - 1) • Q n
  have hr : ∀ n, (R n).natDegree < 2 * (s - 1) :=
    fun n => ((natDegree_smul_le _ _).trans (hq n).1).trans_lt (by omega)
  have hw : WeakZero (fun n => ((h n : ℂ) / N n) ^ (s - 1) • (P n * Q n)) := by
    have hj := lower_limit D.sq hN hy hχ hstep (W := fun n => P n * Q n) hlow
    simp only [← mul_smul_comm] at hj
    have ht := weak_transfer hb (s - 1) r hx hx' hh hr hj
    simp only [P, mul_smul_comm, R] at ht ⊢
    exact ht
  apply correction_contradiction hN (W := fun n => P n * Q n) hw hχ hstep
  intro n
  rw [Nat.sub_add_cancel (by omega)]
  exact (hq n).2

variable {F : Type*} [Field F] [CharZero F] {a : F}

/-- The fixed source is chosen before any row span, origin, step or multiplier
in the free top column. A failure of the unit condition makes extraction
impossible for every pair. -/
theorem source (ha : a ^ 2 = -1) (hs : 3 ≤ s) (U : F[X]) :
    ∃ D : Source F, ∀ n b h : ℕ, ∀ w : Fin (n+1) → F, ∀ c : F,
      (∀ P : F[X], ∑ j, w j * residual (circle F s) (U * P) (b + j.val * h) =
        moment 2 0 (s - 1) (-1) P + c * moment 2 1 0 (-1) P) →
      ∀ G Q : F[X], Q.natDegree ≤ s → row w = G * Q → Selects D s (b+1) h G := by
  have hs' : 0 < s := by omega
  have hm : s = s - 1 + 1 := by omega
  obtain ⟨A, hA, hd⟩ := beta_representative F (s - 1)
  rw [← hm] at hA
  obtain ⟨T, ht⟩ := exists_inverse_X (circle_zero (F := F) s)
  by_cases hu : ∀ t, (U.comp T).eval (point a t) ≠ 0
  · obtain ⟨R, hr⟩ := inverse_at_nodes ha hu s
    refine ⟨sourceOf ha hs' hd ht hr, ?_⟩
    intro n b h w c he G Q hq hw
    have hz := extraction_congruence hm hA ht he
    rw [hw] at hz
    exact ⟨Q, hq, c, solve_inverted ht hr hz⟩
  · let D : Source F := ⟨a, ha, X, 1, 1, one_ne_zero, by simp, by simp⟩
    refine ⟨D, ?_⟩
    intro n b h w c he _ _ _ _
    have hz := extraction_congruence hm hA ht he
    exact (hu (fun t => forced_unit (point_sq ha t) (by omega) hd ht hs' hz)).elim



end OddZeta.V3.Quotient.Obstruction.Cubic

#lint+ docBlameThm
