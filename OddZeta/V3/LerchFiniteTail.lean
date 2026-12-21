module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchFiniteAbel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projected denominators via Abel summation · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Lerch.Damping


open Finset
open scoped Classical

open Filter Topology

variable {M e g L : ℕ} {t : ℂ}

/-- Tail of the root-of-unity filter on either arithmetic progression. -/
theorem finite_tail (f : ℕ → ℕ) (hwid : ∀ j, e * (j+1) ≤ 2 * f j)
    (hmin : ∀ j, g ≤ f j) (hf : Monotone f)
    (hper : ∀ j, f (j+M) = f j + e*M)
    (hM : 0 < M) (he : 0 < e) (hg : 0 < g) (ht : ‖t‖ ≤ 1)
    (hL : (M : ℝ) ≤ ‖1-(t^e)^M‖ * (2:ℝ)^L)
    (w : ℕ → ℂ) (hW : ∀ k, w (k + e*M) = w k)
    {A : ℝ} (hA : ∀ k, ‖w k‖ ≤ A) (n : ℕ) :
    ‖∑ j ∈ range n, term t w (f j)‖ ≤ (L+3:ℝ) * (2/e) * (‖t‖^g * A) := by
  let y : ℕ → ℝ := fun j => (f j : ℝ)⁻¹
  let a : ℕ → ℂ := fun j => t ^ f j * w (f j)
  have fp (j) : (0:ℝ) < f j := by exact_mod_cast (hg.trans_le (hmin j))
  have eq (j) : term t w (f j) = y j • a j := by
    simp only [term, y, a, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      div_eq_inv_mul, mul_assoc]
  simp_rw [eq]
  refine uniform_sum (a:=a) ?_ ?_ hL hM ?_ (fun i => inv_nonneg.mpr (fp i).le) ?_ n
  · intro i
    simp only [a,norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg t) ht (hmin i))
      (hA _) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  · intro j
    simp only [a,hper j,hW,pow_add,pow_mul]
    ring
  · intro i j hij
    exact (inv_anti₀ (fp i) (show (f i : ℝ) ≤ f j by exact_mod_cast hf hij))
  · intro j
    have h := hwid j
    rw [← div_eq_inv_mul, div_le_div_iff₀ (fp j) (by positivity), mul_comm _ (e:ℝ)]
    exact_mod_cast h

/-- A vanished Fourier projection bounds the denominator by the first frequency
times the logarithmic separation of one power of the base. -/
theorem filter_denominator (hg : 0 < g) (hM : 0 < M) (he : 2*g ≤ e)
    (ht : ‖t‖ ≤ 1) (hn : t ≠ 0)
    (hL : (M : ℝ) ≤ ‖1-(t^e)^M‖ * (2:ℝ)^L)
    (w v : ℕ → ℂ) (hW : ∀ k, w (k + e*M) = w k) (hV : ∀ k, v (k + e*M) = v k)
    (hw : w g ≠ 0) (hm : ∀ k, ‖w k‖ ≤ ‖w g‖) (hv : ∀ k, ‖v k‖ ≤ ‖w g‖)
    (hs : Tendsto (fun n : ℕ =>
       (∑ k ∈ range n, term t w (e*k+g)) +
        ∑ k ∈ range n, term (star t) v (e*(k+1)-g)) atTop (𝓝 0)) :
    e ≤ 4*(L+3)*g := by
  have he' : 0 < e := by omega
  have hstep (j : ℕ) : e*(j+1) ≥ e := by rw [Nat.mul_add, Nat.mul_one]; omega
  have h1 := finite_tail (fun j => e*(j+1)+g) (by intro; omega) (by intro; omega)
    (fun i j hij => Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ hij)) _)
    (by intro j; ring) hM he' hg ht hL w hW hm
  have h2 := finite_tail (fun j => e*(j+1)-g)
    (by intro j; have := hstep j; omega) (by intro j; have := hstep j; omega)
    (fun i j hij => Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ hij)) _)
    (by
      intro j
      rw [show e*(j+M+1) = e*(j+1)+e*M by ring]
      have := hstep j
      omega)
    hM he' hg (t:=star t) (by rwa [norm_star])
    (by rw [← star_pow, ← star_pow, show (1:ℂ) - star ((t^e)^M) = star (1-(t^e)^M) by rw [star_sub,star_one], norm_star]; exact hL) v hV hv
  simp only [norm_star] at h2
  have hl := ((hs.sub_const (term t w g)).norm).comp (tendsto_add_atTop_nat 1)
  have hnorm : ‖(0:ℂ) - term t w g‖ ≤
      2*((L+3:ℝ)*(2/e)*(‖t‖^g * ‖w g‖)) := by
    apply le_of_tendsto hl
    filter_upwards with n
    simp only [Function.comp_apply]
    rw [sum_range_succ' (f:=fun k => term t w (e*k+g)), Nat.mul_zero, Nat.zero_add,
      add_right_comm _ (term t w g), add_sub_cancel_right, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (h1 n) (h2 (n+1)))
  rw [zero_sub, norm_neg, norm_term] at hnorm
  have hp : 0 < ‖t‖^g * ‖w g‖ :=
    mul_pos (pow_pos (norm_pos_iff.mpr hn) _) (norm_pos_iff.mpr hw)
  have h' : (e:ℝ) ≤ 4*(L+3:ℝ)*g := by
    field_simp at hnorm
    linarith only [hnorm]
  exact_mod_cast h'

end OddZeta.V3.Lerch.Damping

#lint+ docBlameThm
