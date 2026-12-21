module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientSweep
public import OddZeta.V3.QuotientOffset
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientKernel · v3.0.0

The square consists of the noncritical directions and the two highest
critical powers. Any rational kernel would yield a bad normalized block.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset

variable {s n h b : ℕ} {hs : 0 < s} {q μ : ℚ} {P : ℕ → ℚ[X]}

/-- Projection onto the lower critical powers π, ..., π^(s−2). -/
def low (s : ℕ) : (Coord s → ℚ) →ₗ[ℚ] (Coord s → ℚ) :=
  LinearMap.pi fun i =>
    if 2 ≤ i.2.val ∧ (s-1-i.2.val)%2 = i.1.val then project ℚ i else 0

/-- Each row includes the surviving harmonic term. -/
def signal (hs : 0 < s) (q μ : ℚ) (P : ℕ → ℚ[X]) (n b h j : ℕ) :
    (Coord s → ℚ) →ₗ[ℚ] ℚ :=
  μ • project ℚ (last hs) + sweep hs q P n b h j

/-- The s+2 observations together with all lower critical powers. -/
def augmented (hs : 0 < s) (q μ : ℚ) (P : ℕ → ℚ[X]) (n b h : ℕ) :
    (Coord s → ℚ) →ₗ[ℚ] (Coord s ⊕ Fin (s+2) → ℚ) :=
  LinearMap.pi fun i => match i with
    | .inl k => (project ℚ k).comp (low s)
    | .inr j => signal hs q μ P n b h j.val

/-- A vector vanishing on the known powers has only the free coordinates
after rescaling. -/
theorem scaled_free {v : Coord s → ℚ} (hv : low s v = 0) (b h : ℕ) (t : ℝ) :
    Free (t • scaled b h v) := by
  intro j p hp ht
  have h₁ : 2 ≤ p.rev.val := by rw [Fin.val_rev]; omega
  have h₂ : (s-1-p.rev.val)%2 = j.val := by rw [Fin.val_rev]; omega
  have hz : v (j,p.rev) = 0 := by
    simpa only [low, LinearMap.pi_apply, h₁, h₂, and_self, ite_true, project,
      LinearMap.proj_apply, Pi.zero_apply] using congrFun hv (j,p.rev)
  simp only [Pi.smul_apply, scaled, hz, Rat.cast_zero, mul_zero, smul_zero]

/-- In the scaled coordinates the harmonic slot is smaller by the entire
power of the normalizing scale. -/
theorem top_bound (hs : 0 < s) (b : ℕ) (hh : 0 < h) (v : Coord s → ℚ) :
    ‖(v (last hs) : ℝ)‖ ≤ ‖scaled b h v‖ * scale b h ^ (s-1) := by
  let p : Fin s := ⟨0,hs⟩
  have he : scaled b h v (1,p.rev) =
      (-(((b+h : ℕ) : ℝ))) ^ (s-1) * (v (last hs) : ℝ) := by
    simp only [scaled, Fin.rev_rev, p, Fin.val_rev, Nat.choose_zero_right,
      Nat.cast_one, one_mul, last]
  have ha := norm_le_pi_norm (scaled b h v) (1,p.rev)
  have hb : (0 : ℝ) < (((b+h : ℕ) : ℝ)) := by positivity
  rw [he, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hb.le, mul_comm] at ha
  rw [scale, inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hb _)).mpr ha

/-- In a zero row the projected block equals the small harmonic correction
in absolute value. -/
theorem row_error {v : Coord s → ℚ} (hv : v ≠ 0) (hh : 0 < h)
    {j e : ℕ} {A B : ℕ → ℝ}
    (hr : signal hs q μ P n b h j v = 0)
    (he : (sweep hs q P n b h j v : ℝ) =
      (-1)^e * block n A B (scaled b h v) (spacing b h) j) :
    ‖block n A B (‖scaled b h v‖⁻¹ • scaled b h v) (spacing b h) j‖ ≤
      ‖(μ : ℝ)‖ * scale b h ^ (s-1) := by
  change μ * v (last hs) + sweep hs q P n b h j v = 0 at hr
  have ha : (sweep hs q P n b h j v : ℝ) = -((μ : ℝ) * (v (last hs) : ℝ)) := by
    exact_mod_cast (eq_neg_of_add_eq_zero_right hr)
  have hb := congrArg norm (he.symm.trans ha)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_neg, norm_mul] at hb
  have hp := norm_pos_iff.mpr (scaled_ne b hh hv)
  rw [block_smul, norm_mul, Real.norm_of_nonneg (inv_pos.mpr hp).le, hb, inv_mul_le_iff₀ hp]
  rw [mul_left_comm ‖scaled b h v‖]
  exact mul_le_mul_of_nonneg_left (top_bound hs b hh v) (norm_nonneg _)

/-- A nontrivial rational kernel on the augmented data would produce a
normalized bad window in the real compactness argument. -/
theorem bad_of_kernel (hh : Odd h) {v : Coord s → ℚ} (hv : v ≠ 0)
    (he : augmented hs q μ P n b h v = 0) :
    Bad s n (tapA P q b h) (tapB P q b h) (spacing b h) (scale b h) (μ : ℝ) := by
  have hl : low s v = 0 := funext fun i => congrFun he (.inl i)
  have hr (j : ℕ) (hj : j < s+2) : signal hs q μ P n b h j v = 0 :=
    congrFun he (.inr ⟨j,hj⟩)
  refine ⟨‖scaled b h v‖⁻¹ • scaled b h v, norm_smul_inv_norm (scaled_ne b hh.pos hv),
    scaled_free hl _ _ _, ?_, ?_⟩
  · intro j hj
    unfold evens at hj
    exact row_error hv hh.pos (hr (2*j) (by omega)) (sweep_even hs q P n b hh.pos v j)
  intro j hj
  unfold odds at hj
  exact row_error hv hh.pos (hr (2*j+1) (by omega)) (sweep_odd hs q P n b hh v j)

/-- Injectivity gives a rational decoder on every good window. -/
theorem decode (hs : 0 < s) (hh : Odd h)
    (hb : ¬ Bad s n (tapA P q b h) (tapB P q b h) (spacing b h) (scale b h) (μ : ℝ)) :
    ∃ L : (Coord s ⊕ Fin (s+2) → ℚ) →ₗ[ℚ] (Coord s → ℚ),
      ∀ v, L (augmented hs q μ P n b h v) = v := by
  have hi : LinearMap.ker (augmented hs q μ P n b h) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra hz
    exact hb (bad_of_kernel hh hz hv)
  obtain ⟨L, hl⟩ := (augmented hs q μ P n b h).exists_leftInverse_of_injective hi
  exact ⟨L, fun v => DFunLike.congr_fun hl v⟩


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
