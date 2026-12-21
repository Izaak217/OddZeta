module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingFilterValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absolute convergence and the same root filter on the unit circle · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {N h k : ℕ} [NeZero N] {z t η β μ : ℂ}

/-- The ordered list used by li is absolutely summable on the circle at
each weight greater than one. -/
theorem li_circle (hz : ‖z‖ = 1) (hk : 1 < k) :
    HasSum (fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1) ^ k) (li z k) := by
  have hs := (summable_nat_add_iff 1).mpr (Character.Distribution.full_series hz hk).summable
  simpa only [Nat.cast_add_one, li] using hs.hasSum

omit [NeZero N] in
/-- Outside the selected positive progression, the rotation average is zero.
Indexing from n+1 avoids accidentally keeping the frequency zero at h = N. -/
theorem off_progression (hh : 0 < h) (hhN : h ≤ N) (n : ℕ)
    (ho : n ∉ Set.range (fun i : ℕ => N * i + (h - 1))) :
    ((n + 1 : ℕ) : ZMod N) ≠ (h : ZMod N) := by
  intro he
  have hn : (n : ZMod N) = ((h - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub hh, ← he, Nat.cast_add, add_sub_cancel_right]
  have hm := congrArg ZMod.val hn
  rw [val_natCast, val_natCast, Nat.mod_eq_of_lt (by omega : h - 1 < N)] at hm
  exact ho ⟨n / N, by dsimp only; rw [← hm, add_comm, Nat.mod_add_div]⟩

/-- The full finite filter gives the sum of the Lerch series directly,
including absolute summability at each rational shift in the closed disk boundary. -/
theorem phi_circle_hasSum (hz : ‖z‖ = 1) (hh : 0 < h) (hhN : h ≤ N) (hk : 1 < k) :
    HasSum (fun i : ℕ => (z ^ N) ^ i / ((i : ℂ) + ((h : ℝ) / N : ℝ)) ^ k)
      ((N : ℂ) ^ (k - 1) * (z ^ h)⁻¹ *
        ∑ j : ZMod N, (stdAddChar j ^ h)⁻¹ * li (z * stdAddChar j) k) := by
  let a := (N : ℂ) ^ (k - 1) * (z ^ h)⁻¹
  let F := fun n : ℕ => a * ∑ j : ZMod N, (stdAddChar j ^ h)⁻¹ *
    ((z * stdAddChar j) ^ (n + 1) / ((n : ℂ) + 1) ^ k)
  have hnorm (j : ZMod N) : ‖z * stdAddChar j‖ = 1 := by
    rw [norm_mul, hz, phase_norm, mul_one]
  have hs : HasSum F (a * ∑ j : ZMod N, (stdAddChar j ^ h)⁻¹ * li (z * stdAddChar j) k) :=
    (hasSum_sum (s := univ) fun j _ =>
      (li_circle (hnorm j) hk).mul_left ((stdAddChar j ^ h)⁻¹)).mul_left a
  have hf (n : ℕ) : F n = a * ((if ((n + 1 : ℕ) : ZMod N) = h then (N : ℂ) else 0) *
      (z ^ (n + 1) / ((n : ℂ) + 1) ^ k)) := by
    rw [← phase_filter N h (n + 1), sum_mul]
    unfold F
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  have hi : Function.Injective (fun i : ℕ => N * i + (h - 1)) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos N) (Nat.add_right_cancel h)
  have ho (n : ℕ) (hn : n ∉ Set.range (fun i : ℕ => N * i + (h - 1))) : F n = 0 := by
    rw [hf, ite_eq_right (off_progression hh hhN n hn), zero_mul, mul_zero]
  apply ((hi.hasSum_iff ho).mpr hs).congr_fun
  intro i
  have he : N * i + (h - 1) + 1 = N * i + h := by omega
  have hc : ((N * i + h : ℕ) : ZMod N) = h := by simp
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  rw [Function.comp_apply, hf, he, ite_eq_left hc, ← Nat.cast_add_one, he, Nat.cast_add,
    Nat.cast_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, pow_add,
    pow_mul]
  unfold a
  rw [← mul_assoc, mul_right_comm ((N : ℂ) ^ (k - 1)) _ (N : ℂ), ← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [show (i : ℂ) + (h : ℂ) / N = ((N : ℂ) * i + h) / N by field_simp, div_pow]
  field_simp

/-- The exact value in the closed unit disk, obtained by the same formula
as in the interior. -/
theorem phi_closed (hz : ‖z‖ ≤ 1) (hz0 : z ≠ 0)
    (hh : 0 < h) (hhN : h ≤ N) (hk : 1 < k) :
    phi (z ^ N) k ((h : ℝ) / N) = (N : ℂ) ^ (k - 1) * (z ^ h)⁻¹ *
      ∑ i : ZMod N, (stdAddChar i ^ h)⁻¹ * li (z * stdAddChar i) k := by
  rcases hz.eq_or_lt with he | he
  · exact (phi_circle_hasSum he hh hhN hk).tsum_eq
  · exact phi_eq_li_sum N he hz0 hh hhN (by omega)

/-- Numerical phase filter at every algebraic base of modulus at least one,
including the unit circle at weight two. -/
theorem filtered_closed (hβ : 1 ≤ ‖β‖) (ht : t ^ N = β⁻¹)
    (hη : η ^ N = μ) (hu : ‖η‖ = 1) (hh : 0 < h) (hhN : h ≤ N) (hk : 1 < k) :
    phaseValue β k ((h : ℝ) / N) μ =
      ∑ j : ZMod N, filterCoeff h k t η j * li (t * (η * stdAddChar j)) k := by
  rcases hβ.eq_or_lt with he | he
  · have hn : ‖t‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne N)).mp
      rw [← norm_pow, ht, norm_inv, ← he, inv_one, one_pow]
    have hnorm : ‖t * η‖ = 1 := by rw [norm_mul, hn, hu, one_mul]
    have hr := phi_closed hnorm.le (norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)) hh hhN hk
    rw [mul_pow, ht, hη] at hr
    rw [phaseValue_eq, hr, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [filterCoeff, mul_assoc t, mul_pow, mul_pow, mul_inv, mul_inv]
    ring
  · exact filtered_value he ht hη hu hh hhN (by omega)


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
