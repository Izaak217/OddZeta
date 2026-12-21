module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientOrigin
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientEscape · v3.0.0

Uniform quotients §5.1. The normalized top difference is the same
at both nodes for every selecting polynomial. Its two proposed limits
are opposite and nonzero. This rules out N/h tending to infinity.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

open Filter Topology

variable {N h : ℕ → ℕ} {s m : ℕ} {b : ℂ} {χ : Bool → ℂ} {D : Source ℂ}

/-- The normalized last-layer correction, read at one node. -/
def correction (D : Source ℂ) (b : ℂ) (χ : Bool → ℂ) (t : Bool) (m N h : ℕ) (W : ℂ[X]) : ℂ :=
  (χ t * jet (point b t) m (((h : ℂ) / N) ^ m • W) -
    (N : ℂ)⁻¹ ^ m * shiftedJet (point D.a t) N m D.A) / D.B.eval (point D.a t)

/-- Exact cancellation of the node dependence, including the top harmonic contribution. -/
theorem correction_eq {N h : ℕ} (t : Bool) (hχ : point D.a t ^ N = χ t)
    (hh : point D.a t ^ h = point b t) {W : ℂ[X]} {c : ℂ}
    (he : circle ℂ (m + 1) ∣
      X ^ N * W.comp (X ^ h) - (D.A + C c * (circle ℂ m * D.B))) :
    correction D b χ t m N h W =
      (N : ℂ)⁻¹ ^ m * c * ((-2 : ℂ) ^ m * (m.factorial : ℂ)) := by
  have ha := point_sq D.sq t
  have hne := pow_ne_zero N (point_ne D.sq t)
  rw [correction, ← hh, ← hχ, normalized_jet le_rfl hne, Nat.sub_self, pow_zero, mul_one,
    mul_inv_cancel_left₀ hne, shiftedJet_congr ha he (Nat.lt_succ_self _), C_mul', map_add,
    map_smul, smul_eq_mul, shiftedJet_last ha, div_eq_iff (D.unit t)]
  ring

/-- Under the assumed escape the same correction must converge to opposite
nonzero values at the two nodes. -/
theorem correction_limit (hN : Tendsto N atTop atTop) {W : ℕ → ℂ[X]}
    (hw : WeakZero (fun n => ((h n : ℂ) / N n) ^ m • W n)) (t : Bool) (b : ℂ)
    (χ : Bool → ℂ) (D : Source ℂ) :
    Tendsto (fun n => correction D b χ t m (N n) (h n) (W n)) atTop
      (𝓝 (-((-1 : ℂ) ^ m * D.scale) * point D.a t)) := by
  have ht := (((hw (jet (point b t) m)).const_mul (χ t)).sub
    (shifted_limit hN (point D.a t) m D.A)).div_const (D.B.eval (point D.a t))
  have he : (χ t * 0 - (-1 : ℂ) ^ m * D.A.eval (point D.a t)) / D.B.eval (point D.a t) =
      -((-1 : ℂ) ^ m * D.scale) * point D.a t := by
    rw [D.profile, div_eq_iff (D.unit t)]
    ring
  rw [he] at ht
  exact ht

/-- The equality of the two top corrections excludes the escape. -/
theorem correction_contradiction (hN : Tendsto N atTop atTop) {W : ℕ → ℂ[X]}
    (hw : WeakZero (fun n => ((h n : ℂ) / N n) ^ m • W n))
    (hχ : ∀ n t, point D.a t ^ N n = χ t)
    (hh : ∀ n t, point D.a t ^ h n = point b t)
    (he : ∀ n, ∃ c : ℂ, circle ℂ (m + 1) ∣
      X ^ N n * (W n).comp (X ^ h n) - (D.A + C c * (circle ℂ m * D.B))) : False := by
  have h₁ := correction_limit hN hw true b χ D
  have h₂ := correction_limit hN hw false b χ D
  have heq : ∀ n, correction D b χ true m (N n) (h n) (W n) =
      correction D b χ false m (N n) (h n) (W n) := by
    intro n
    obtain ⟨c, hc⟩ := he n
    rw [correction_eq _ (hχ n _) (hh n _) hc, correction_eq _ (hχ n _) (hh n _) hc]
  have hz := tendsto_nhds_unique (h₁.congr' (Eventually.of_forall heq)) h₂
  have hn := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) D.nonzero)
  exact roots_ne D.sq (mul_left_cancel₀ hn hz)

/-- Along any fixed pair of phases, a sequence of selecting rows cannot
satisfy N → ∞ and h/N → 0. No lower bound on h apart from positivity is used. -/
theorem no_escape {ι : Type*} [Fintype ι] {x : ι → ℚ} (r : ι → ℕ)
    (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1)
    (hs : 4 ≤ s) (hh : ∀ n, 0 < h n) (hb : b ^ 2 = -1)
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

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
