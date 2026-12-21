module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveWeighted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positivity of the common phase in the even-step expansion · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open scoped ComplexConjugate

variable {E g : ℕ} {t : ℂ} {p : ℝ}

/-- Once the step power is positive real, every reflected term carries
the phase of the leading term. -/
theorem reflected_phase (hge : g < E) (ht : t ^ E = (p : ℂ)) (k : ℕ) :
    (star t) ^ (E * (k + 1) - g) * ((‖t‖ ^ 2 : ℝ) : ℂ) ^ g =
      (p : ℂ) ^ (k + 1) * t ^ g := by
  have hs : (star t) ^ E = (p : ℂ) := by rw [← star_pow, ht]; exact Complex.conj_ofReal p
  have hn : ((‖t‖ ^ 2 : ℝ) : ℂ) = star t * t := by
    rw [mul_comm]
    exact (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq t).symm).trans
      (Complex.mul_conj t).symm
  have hle := hge.le.trans (Nat.le_mul_of_pos_right E (Nat.succ_pos k))
  rw [hn, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, pow_mul, hs]

/-- On a constant coefficient, no cancellation occurs in any paired
partial sum containing the leading term. -/
theorem constant_arms (hg : 0 < g) (hge : g < E) (ht : t ^ E = (p : ℂ)) (hp : 0 ≤ p)
    (ht' : t ≠ 0) (z : ℂ) (n : ℕ) (hn : 0 < n) :
    ‖term t (fun _ => z) g‖ ≤
      ‖(∑ k ∈ range n, term t (fun _ => z) (E * k + g)) +
        ∑ k ∈ range n, term (star t) (fun _ => z) (E * (k + 1) - g)‖ := by
  let a := fun k : ℕ => (g : ℝ) * p ^ k / ((E * k + g : ℕ) : ℝ)
  let b := fun k : ℕ => (g : ℝ) * p ^ (k + 1) /
    (((E * (k + 1) - g : ℕ) : ℝ) * (‖t‖ ^ 2) ^ g)
  let Z := term t (fun _ => z) g
  have hg' : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have ha (k : ℕ) : term t (fun _ => z) (E * k + g) = (a k : ℂ) * Z := by
    change t ^ (E * k + g) / ((E * k + g : ℕ) : ℂ) * z = _
    rw [pow_add, pow_mul, ht]
    unfold Z term a
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
    field_simp
  have hb (k : ℕ) :
      term (star t) (fun _ => z) (E * (k + 1) - g) = (b k : ℂ) * Z := by
    unfold Z term b
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
    have hne : ((‖t‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hk : (star t) ^ (E * (k + 1) - g) = (p : ℂ) ^ (k + 1) * t ^ g /
        ((‖t‖ ^ 2 : ℝ) : ℂ) ^ g :=
      (eq_div_iff (pow_ne_zero _ hne)).mpr (reflected_phase hge ht k)
    rw [hk]
    field_simp
  have h₀ : a 0 = 1 := by
    unfold a
    rw [mul_zero,zero_add,pow_zero,mul_one,div_self (Nat.cast_ne_zero.mpr hg.ne')]
  have h₁ : 1 ≤ ∑ k ∈ range n, a k := by
    rw [← h₀]
    exact single_le_sum (fun k _ => by unfold a; positivity) (mem_range.mpr hn)
  have h₂ : 0 ≤ ∑ k ∈ range n, b k := sum_nonneg fun k _ => by unfold b; positivity
  have h₃ := le_add_of_le_of_nonneg h₁ h₂
  simp_rw [ha, hb]
  rw [← sum_mul, ← sum_mul, ← add_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    ← Complex.ofReal_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_trans zero_le_one h₃)]
  exact le_mul_of_one_le_left (norm_nonneg _) h₃

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
