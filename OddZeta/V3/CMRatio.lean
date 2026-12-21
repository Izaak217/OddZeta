module

import Batteries.Tactic.Lint
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The Frobenius eigenvalue ratios at five and seven · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM


variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
/-- A root of unity plus its reciprocal is integral over the integers. -/
theorem integral_sum {u : Kˣ} (h : IsOfFinOrder u) :
    IsIntegral ℤ ((u : K) + (u : K)⁻¹) := by
  obtain ⟨n,hn,he⟩ := h.exists_pow_eq_one
  have hp : (u : K)^n = 1 := by rw [← Units.val_pow_eq_pow_val,he,Units.val_one]
  apply IsIntegral.add
  · exact IsIntegral.of_pow hn (by rw [hp]; exact isIntegral_one)
  · exact IsIntegral.of_pow hn (by rw [inv_pow,hp,inv_one]; exact isIntegral_one)

/-- The quotient of Frobenius roots is of infinite order when the
squared rational trace divided by the norm is not an integer. -/
theorem ratio {a b : Kˣ} {q : ℚ} (hn : ∀ z : ℤ, (z : ℚ) ≠ q)
    (hq : ((a : K) + b)^2 = (q : K) * (a : K) * (b : K)) :
    Function.Injective (fun n : ℤ => (a/b)^n) := by
  rw [injective_zpow_iff_not_isOfFinOrder]
  intro hf
  have he : ((↑(a/b) : K) + (↑(a/b) : K)⁻¹) + 2 = (q : K) := by
    simp only [Units.val_div_eq_div_val,inv_div]
    have na := a.ne_zero
    have nb := b.ne_zero
    field_simp
    linear_combination hq
  have hi : IsIntegral ℤ (q : K) := by
    rw [← he]
    exact (integral_sum hf).add (by rw [← one_add_one_eq_two]; exact IsIntegral.add isIntegral_one isIntegral_one)
  have hj : IsIntegral ℤ q := isIntegral_ratCast_iff.mp hi
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hj
  exact hn z hz

/-- The two ordinary pairs at 5 and 7, using their actual trace squares. -/
theorem ordinary {a b : Kˣ}
    (h : ((a : K) + b = -2 ∧ (a : K) * b = 5) ∨
         ((a : K) + b = -4 ∧ (a : K) * b = 7)) :
    Function.Injective (fun n : ℤ => (a/b)^n) := by
  rcases h with ⟨ht,hn⟩|⟨ht,hn⟩
  · apply ratio (q := 4/5)
    · intro z he
      have hz : z * 5 = 4 := by exact_mod_cast (eq_div_iff (by norm_num : (5:ℚ) ≠ 0)).mp he
      omega
    · rw [ht,mul_assoc,hn]
      norm_num
  · apply ratio (q := 16/7)
    · intro z he
      have hz : z * 7 = 16 := by exact_mod_cast (eq_div_iff (by norm_num : (7:ℚ) ≠ 0)).mp he
      omega
    · rw [ht,mul_assoc,hn]
      norm_num

end OddZeta.V3.CM

#lint+ docBlameThm
