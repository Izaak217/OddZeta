module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingFilter
public import OddZeta.V3.LerchDampingTails
public import OddZeta.V3.LerchDampingFrequency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projection of a numerical relation under all rotations · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open Filter ZMod
open scoped Topology ComplexConjugate

variable {e g Q : ℕ} [NeZero e] [NeZero Q] {t z : ℂ}

/-- Two finite progression sums, with positive and reflected phases. -/
def pair (e g : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  (∑ k ∈ range n, z ^ (e * k + g) / ((e * k + g : ℕ) : ℂ)) +
    ∑ k ∈ range n, (star z) ^ (e * (k + 1) - g) / ((e * (k + 1) - g : ℕ) : ℂ)

/-- Finite rotation followed by an ordered limit. -/
theorem pair_limit (hg : 0 < g) (hge : g < e) (hz : ‖z‖ ≤ 1)
    (hn : ∀ j : ZMod e, z * stdAddChar j ≠ 1) :
    Tendsto (fun n => (e : ℂ) * pair e g z n) atTop
      (𝓝 (2 * ∑ j : ZMod e, (stdAddChar j ^ g)⁻¹ * Ordinary.logValue (z * stdAddChar j))) := by
  have ht : Tendsto (fun n : ℕ => e * n) atTop atTop := by
    exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (NeZero.pos e)) tendsto_id
  simp only [pair, ← filter_partial_pair hg hge, mul_sum]
  apply tendsto_finsetSum
  intro j _
  have hz' : ‖z * stdAddChar j‖ ≤ 1 := by rw [norm_mul, phase_norm, mul_one]; exact hz
  rw [mul_left_comm]
  exact ((real_log_limit hz' (hn j)).comp ht).const_mul _

/-- Summing against a positive phase progression produces the Fourier transform W. -/
theorem weighted_term (w : ZMod Q → ℂ) (u : ZMod Q) (t : ℂ) (k : ℕ) :
    (∑ b, w b * ((t * stdAddChar (b * u)) ^ k / (k : ℂ))) =
      term t (fun a => W w (u * a)) k := by
  rw [term, W, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm (k : ZMod Q), mul_assoc b]
  ring

/-- Conjugation acts on the phases. The weights remain fixed. -/
theorem weighted_reflected (w : ZMod Q → ℂ) (u : ZMod Q) (t : ℂ) (k : ℕ) :
    (∑ b, w b * (star (t * stdAddChar (b * u)) ^ k / (k : ℂ))) =
      term (star t) (fun a => W w (-(u * a))) k := by
  have ht (b : ZMod Q) : star (t * stdAddChar (b * u)) =
      star t * stdAddChar (b * -u) := by
    rw [star_mul', mul_neg, AddChar.map_neg_eq_inv]
    have hu : stdAddChar (b * u) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
    congr 1
    rw [Complex.star_def, ← one_div, eq_div_iff hu, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, phase_norm, one_pow, Complex.ofReal_one]
  simp_rw [ht]
  simpa only [neg_mul] using weighted_term w (-u) (star t) k

/-- Combine both progressions at finite truncation before taking limits. -/
theorem weighted_pair (w : ZMod Q → ℂ) (u : ZMod Q) (t : ℂ) (e g n : ℕ) :
    (∑ b, w b * pair e g (t * stdAddChar (b * u)) n) =
      (∑ k ∈ range n, term t (fun a => W w (u * a)) (e * k + g)) +
        ∑ k ∈ range n, term (star t) (fun a => W w (-(u * a))) (e * (k + 1) - g) := by
  simp only [pair, mul_add (_ : ℂ), mul_sum, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun k _ => weighted_term w u t _
  · rw [sum_comm]
    exact sum_congr rfl fun k _ => weighted_reflected w u t _

/-- A common additive constant in the logarithm disappears at this frequency. -/
theorem zero_average (hg : 0 < g) (hge : g < e) (w : ZMod Q → ℂ) (f : ZMod Q → ZMod e → ℂ)
    (hs : ∃ c : ℂ, ∀ j : ZMod e, (∑ b, w b * (f b j + c)) = 0) :
    (∑ b, w b * (2 * ∑ j : ZMod e, (stdAddChar j ^ g)⁻¹ * f b j)) = 0 := by
  obtain ⟨c, hc⟩ := hs
  have hu (j : ZMod e) : (∑ b, w b * f b j) = -(∑ b, w b) * c := by
    specialize hc j
    simp only [mul_add, sum_add_distrib, ← sum_mul] at hc
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left hc
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ j : ZMod e, (stdAddChar j ^ g)⁻¹ * (2 * ∑ b, w b * f b j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      ring
    _ = 0 := by simp_rw [hu, ← sum_mul, annihilate_constants hg hge, zero_mul]

/-- Project the real logarithms at a nonzero frequency, retaining the same
weights on both progressions. This is ordinary convergence of simultaneous
partial sums, valid on the unit circle as well as in the open disk. -/
theorem projected_limit (hg : 0 < g) (hge : g < e) (ht : ‖t‖ ≤ 1)
    (w : ZMod Q → ℂ) (u : (ZMod Q)ˣ)
    (hn : ∀ (b : ZMod Q) (j : ZMod e), t * stdAddChar (b * u.val) * stdAddChar j ≠ 1)
    (hs : ∃ c : ℂ, ∀ j : ZMod e, (∑ b, w b *
      (Ordinary.logValue (t * stdAddChar (b * u.val) * stdAddChar j) + c)) = 0) :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ range n, term t (fun a => W w (u.val * a)) (e * k + g)) +
        ∑ k ∈ range n, term (star t) (fun a => W w (-(u.val * a))) (e * (k + 1) - g))
      atTop (𝓝 0) := by
  have hnorm (b : ZMod Q) : ‖t * stdAddChar (b * u.val)‖ ≤ 1 := by
    rw [norm_mul, phase_norm, mul_one]
    exact ht
  have h := tendsto_finsetSum univ (fun b _ =>
    (pair_limit hg hge (hnorm b) (hn b)).const_mul (w b))
  rw [zero_average hg hge w
    (fun b j => Ordinary.logValue (t * stdAddChar (b * u.val) * stdAddChar j)) hs] at h
  have he := h.const_mul (e : ℂ)⁻¹
  rw [mul_zero] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← weighted_pair, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_left_comm, inv_mul_cancel_left₀ (NeZero.ne (e : ℂ))]


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
