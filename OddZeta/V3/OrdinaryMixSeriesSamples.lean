module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSeriesOracle
public import OddZeta.V3.OrdinaryMixFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixSeriesSamples · v3.0.0

Purely rational programs for all the series coefficients in the
ordinary examples, with explicit two-sided error bounds.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Oracle

open Examples

/-- Rational terms of ζ(7). -/
def zetaTerm (n : ℕ) : ℚ := 1/((n:ℚ)+1)^7

/-- Rational terms of Catalan's constant. -/
def betaTerm (n : ℕ) : ℚ := (-1:ℚ)^n/((n:ℚ)*2+1)^2

/-- Rational terms at the one-third shift. -/
def phiTerm (n : ℕ) : ℚ := (1/2:ℚ)^n/((n:ℚ)+1/3)^7

/-- Rational terms of the trilogarithm at one third. -/
def liTerm (n : ℕ) : ℚ := (1/3:ℚ)^(n+1)/((n:ℚ)+1)^3

/-- Rational terms of the double sum, with the inner sum ending at n. -/
def doubleTerm (n : ℕ) : ℚ :=
  liTerm n * ∑ i ∈ range n, 1/((i:ℚ)+1)^2

/-- An elementary bound for shifted series with bounded numerators. -/
theorem term {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 2 ≤ k)
    {x t : ℝ} (hx : |x| ≤ 1) (ht : (n:ℝ) ≤ t) :
    |x/t^k| ≤ 1/(n:ℝ)^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
  have ht' := hn'.trans ht
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ t^k)]
  exact div_le_div₀ zero_le_one hx (by positivity)
    ((pow_le_pow_left₀ (Nat.cast_nonneg n) ht 2).trans (pow_le_pow_right₀ ht' hk))

/-- The finite inner harmonic sum is bounded by n. -/
theorem harmonic_bound (n : ℕ) : (∑ i ∈ range n, 1/((i:ℝ)+1)^2) ≤ (n:ℝ) := by
  calc
    _ ≤ ∑ _ ∈ range n, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [div_le_iff₀ (by positivity),one_mul]
      exact one_le_pow₀ (by simp)
    _ = (n:ℝ) := by simp

/-- Absolute convergence of the double sum with an explicit majorant. -/
theorem double_tail : Tail doubleTerm := by
  intro n hn
  simp only [doubleTerm,liTerm,Rat.cast_mul,Rat.cast_div,Rat.cast_sum,Rat.cast_pow,
    Rat.cast_one,Rat.cast_ofNat,Rat.cast_add,Rat.cast_natCast]
  rw [abs_of_nonneg (by positivity)]
  have hm := harmonic_bound n
  have hp : (1/3:ℝ)^(n+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    _ ≤ 1/((n:ℝ)+1)^3 * ((n:ℝ)+1) := by
      exact mul_le_mul (by gcongr) (hm.trans (le_add_of_nonneg_right zero_le_one))
        (by positivity) (by positivity)
    _ = 1/((n:ℝ)+1)^2 := by field_simp
    _ ≤ 1/(n:ℝ)^2 := by gcongr; simp

/-- The zeta program meets every positive requested precision. -/
theorem zeta_valid : Brackets (zetaReal 7) (series zetaTerm) := by
  have h : Tail zetaTerm := by
    intro n hn
    simp only [zetaTerm,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_add,Rat.cast_natCast]
    exact term hn (by decide) (by norm_num) (by simp)
  simpa only [zetaReal,zetaTerm,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    Rat.cast_add,Rat.cast_natCast] using h.brackets

/-- The Catalan program meets every positive requested precision. -/
theorem beta_valid : Brackets Character.catalan (series betaTerm) := by
  have h : Tail betaTerm := by
    intro n hn
    push_cast [betaTerm]
    exact term hn (by decide) (by simp [abs_pow]) (by linarith)
  simpa only [Character.catalan,Character.beta,betaTerm,Rat.cast_div,Rat.cast_neg,
    Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_add,Rat.cast_mul,
    Rat.cast_natCast] using h.brackets

/-- The interior Lerch program meets every positive requested precision. -/
theorem phi_valid : Brackets phiSeven (series phiTerm) := by
  have h : Tail phiTerm := by
    intro n hn
    push_cast [phiTerm]
    apply term hn (by decide) _ (by linarith)
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have he : (∑' n : ℕ, (phiTerm n:ℝ)) = phiSeven := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum,phiSeven]
    have hr := phi_real (1/2) (1/3) 7
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hr
    rw [hr,Lerch.phi]
    apply tsum_congr
    intro n
    push_cast [phiTerm]
    rfl
  rw [← he]
  exact h.brackets

/-- The trilogarithm program meets every positive requested precision. -/
theorem li_valid : Brackets liThree (series liTerm) := by
  have h : Tail liTerm := by
    intro n hn
    push_cast [liTerm]
    apply term hn (by decide) _ (by simp)
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have he : (∑' n : ℕ, (liTerm n:ℝ)) = liThree := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum,li_value]
    change _ = 1/3 * Lerch.dirichlet (1 : DirichletCharacter ℂ 1) 3 3 ((1:ℚ):ℝ)
    rw [Lerch.dirichlet_one,Rat.cast_one,Nat.cast_ofNat,← one_div,← Lerch.li_eq_mul_phi,
      Lerch.li]
    apply tsum_congr
    intro n
    push_cast [liTerm]
    rfl
  rw [← he]
  exact h.brackets

/-- The double sum program meets every positive requested precision. -/
theorem double_valid : Brackets double (series doubleTerm) := by
  have he : (∑' n : ℕ, (doubleTerm n:ℝ)) = double := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum,double_eq,Depth.B]
    apply tsum_congr
    intro n
    push_cast [doubleTerm,liTerm]
    rfl
  rw [← he]
  exact double_tail.brackets

end Oracle

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
