module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveReduced
public import OddZeta.V3.LerchPrimitiveRegroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Divisibility and norm caps after doubling the logarithm step · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {M e j k g : ℕ} [NeZero (2 * M)] {q : Nat.Primes} {t z : ℂ}
    {V : ZMod (2 * M) → ℂ} {Y : ℝ}

/-- The doubled step has geometric ratio at most one half. -/
theorem double_ratio (q : Nat.Primes) (ht : t ^ (2 * e) = (q.val : ℂ)⁻¹) :
    ‖t‖ ^ (2 * e) ≤ (500 / 1000 : ℝ) := by
  have hq : 2 ≤ (q.val : ℝ) := by exact_mod_cast q.property.two_le
  rw [← norm_pow, ht, norm_inv, Complex.norm_natCast, ← one_div,
    div_le_iff₀ (by linarith : 0 < (q.val : ℝ))]
  linarith

/-- An even reflected target is two modulo four in exactly the
opposite parity of pairs for the high and low leading indices. -/
theorem double_target (he : Odd e) (hg : 2 ∣ g) (hge : g < e) (hj : 0 < j)
    (hk : k = 2 * e * j + g ∨ k = 2 * e * j - g)
    (hM : 2 ∣ M) (u : (ZMod (2 * M))ˣ) :
    2 ∣ (u.val * (k : ZMod (2*M))).val ∧
    ((g % 4 = 2 ∧ j % 2 ≠ 1 ∨ g % 4 = 0 ∧ j % 2 = 1) →
      (u.val * (k : ZMod (2*M))).val % 4 = 2) := by
  obtain ⟨a,ha⟩ := he
  have ht : 2 * e * j = 4 * (a * j) + 2 * j := by rw [ha]; ring
  have hle := Nat.le_mul_of_pos_right (2 * e) hj
  have h2 := unit_dvd u k (dvd_mul_right 2 M)
  have h4 := unit_dvd u k (by omega : 4 ∣ 2 * M)
  omega

namespace Reduced

variable (R : Reduced M V z)

include R

/-- The centered even profile only contributes at odd pairs when the
leading index is two. -/
theorem low_cap (hM : 2 ∣ M) (he : Odd e) (hge : 2 < e)
    (hm : ∀ v : ZMod (2*M), 2 ∣ v.val → ‖V v - z‖ ≤ Y) (u : (ZMod (2*M))ˣ)
    (hj : 0 < j) (hk : k = 2 * e * j + 2 ∨ k = 2 * e * j - 2) :
    ‖V (u.val * (k : ZMod (2*M))) - z‖ ≤ Y * evenLowCap j := by
  obtain ⟨hd,ht⟩ := double_target he (dvd_refl 2) hge hj hk hM u
  rw [evenLowCap]
  split
  · rw [mul_one]
    exact hm _ hd
  · rename_i h
    rw [R.low _ (ht (Or.inl ⟨by decide,h⟩)),sub_self,norm_zero,mul_zero]

/-- At a high leading index the odd pairs have only the previously
controlled constant coefficient. -/
theorem high_cap (hM : 2 ∣ M) (he : Odd e) (hg : 4 ∣ g) (hge : g < e)
    (hm : ∀ v : ZMod (2*M), 2 ∣ v.val → ‖V v - z‖ ≤ Y)
    (hz : ‖z‖ ≤ Y * (28/100)) (u : (ZMod (2*M))ˣ)
    (hj : 0 < j) (hk : k = 2 * e * j + g ∨ k = 2 * e * j - g) :
    ‖V (u.val * (k : ZMod (2*M)))‖ ≤ Y * evenHighCap j := by
  obtain ⟨hd,ht⟩ := double_target he (by omega : 2 ∣ g) hge hj hk hM u
  rw [evenHighCap]
  split
  · rename_i h
    rw [R.low _ (ht (Or.inr ⟨by omega,h⟩))]
    exact hz
  · have hu := hm _ hd
    have ht' := norm_add_le (V (u.val * (k : ZMod (2*M))) - z) z
    rw [sub_add_cancel] at ht'
    linarith

end Reduced

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
