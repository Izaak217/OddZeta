module

import Batteries.Tactic.Lint
public import OddZeta.PrimitiveCutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PrimitiveUniform · v0.3.1

Uniform estimates over the truncated divisor sum. In particular all scales
reach the asymptotic range of the local count at once.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Primitive

open Filter Finset Curve Approx
open scoped Topology

variable {d G : ℕ} {S : Finset Nat.Primes} {V X η ε K : ℝ}

/-- A uniform bound on the local density. -/
theorem density_le (S : Finset Nat.Primes) : partDensity S ≤ 1 := by
  rw [partDensity_eq]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.totient_le _)) (by positivity)

/-- The common-divisor cutoff is o(X) simultaneously for all the boxes. -/
theorem min_scale (hd : 0 < d) (he : η ≤ 1/4) (Y : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ V : ℝ, 0 < V → V ≤ X →
      ∀ g ∈ Icc 1 ⌈V ^ (↑(d+1) : ℝ)⁻¹ * X^η⌉₊, Y ≤ X / (g:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).eventually
      (eventually_ge_atTop (2*Y))] with X hx hy
  have hX := one_pos.trans_le hx
  have he' : (↑(d+1) : ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.succ_le_succ hd)
  intro V hv hm g hg
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr (mem_Icc.mp hg).1
  have hl : V ^ (↑(d+1) : ℝ)⁻¹ * X^η ≤ X^((3:ℝ)/4) := by
    have h1 := (Real.rpow_le_rpow hv.le hm (by positivity : 0 ≤ (↑(d+1):ℝ)⁻¹)).trans
      (Real.rpow_le_rpow_of_exponent_le hx he')
    rw [show (3:ℝ)/4 = 1/2+1/4 by norm_num, Real.rpow_add hX]
    exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hx he) (by positivity) (by positivity)
  have hu : (g:ℝ) ≤ 2 * X^((3:ℝ)/4) := by
    have hb := ((Nat.cast_le (α := ℝ)).mpr (mem_Icc.mp hg).2).trans
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith [Real.one_le_rpow hx (show (0:ℝ) ≤ 3/4 by norm_num)]
  rw [le_div_iff₀ hg']
  calc
    Y * (g:ℝ) ≤ (X ^ ((1:ℝ)/4)/2) * (2 * X ^ ((3:ℝ)/4)) :=
      mul_le_mul (by linarith) hu hg'.le (by positivity)
    _ = X := by
      rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ two_ne_zero,
        ← Real.rpow_add hX, show (1:ℝ)/4+3/4 = 1 by norm_num, Real.rpow_one]

/-- Explicit accounting for the total box errors and the tail of the Euler product. -/
theorem sum_estimate {ω E : ℝ} {A : ℕ → ℝ}
    (hd : 0 < d) (hG : 0 < G) (hw : 0 ≤ ω) (hw' : ω ≤ 1) (hv : 0 < V)
    (hV : V ^ (↑(d+1) : ℝ)⁻¹ ≤ G)
    (he : ∀ g ∈ Icc 1 G, |A g - ω * (V / (g:ℝ)^(d+1))| ≤ E) :
    |(∑ g ∈ Icc 1 G, Curve.Plane.weight (primeBase S) g * A g) - ω * factor d S * V| ≤
      (G:ℝ) * E + V ^ (↑(d+1) : ℝ)⁻¹ := by
  let B := primeBase S
  let M := ∑ g ∈ Icc 1 G, coeff d B g
  have ht : |(∑ g ∈ Icc 1 G, Curve.Plane.weight B g * A g) - ω * M * V| ≤ (G:ℝ)*E := by
    unfold M
    rw [mul_sum, sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _g ∈ Icc 1 G, E := by
        refine sum_le_sum fun g hg => ?_
        rw [show Curve.Plane.weight B g * A g - ω * coeff d B g * V =
          Curve.Plane.weight B g * (A g - ω * (V / (g:ℝ)^(d+1))) by unfold coeff; ring, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Curve.Plane.weight_bound _ _)).trans (he g hg)
      _ = _ := by simp [Nat.card_Icc]
  have hm : |M - factor d S| ≤ 1 / (G:ℝ)^d := by
    rw [abs_sub_comm, euler hd]
    exact series_tail hd B hG
  refine (abs_sub_le _ (ω*M*V) _).trans (add_le_add ht ?_)
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_pos hv]
  have h' := (mul_le_of_le_one_left (abs_nonneg _) hw').trans hm
  refine (mul_le_mul_of_nonneg_right h' hv.le).trans ?_
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  calc
    _ = V ^ (↑(d+1) : ℝ)⁻¹ * (V ^ (↑(d+1) : ℝ)⁻¹)^d := by
      rw [← pow_succ', Real.rpow_inv_natCast_pow hv.le (Nat.succ_ne_zero _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hV d) (by positivity)

/-- Absorb the cost of all scales into the error in Theorem 8.2. -/
theorem absorb_error {t : ℝ} (hx : 1 ≤ X) (ht : 0 < t) (hK : 0 < K)
    (hη : 0 < η) (he : η + η ≤ ε) :
    (↑⌈t * X^η⌉₊ : ℝ) * (K * X^η) + t ≤ (K+1) * X^ε * (1+t) := by
  have hX := one_pos.trans_le hx
  have hm := Real.one_le_rpow hx hη.le
  have hu : (↑⌈t * X^η⌉₊ : ℝ) ≤ X^η * (1+t) :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hh : 1 ≤ X^ε := Real.one_le_rpow hx (by linarith)
  have h₁ : (↑⌈t * X^η⌉₊ : ℝ) * (K * X^η) ≤ K * X^ε * (1+t) := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ K * X^η)).trans ?_
    rw [show X^η * (1+t) * (K * X^η) = K * (X^η * X^η) * (1+t) by ring, ← Real.rpow_add hX]
    gcongr
  linarith only [h₁, show t ≤ X^ε * (1+t) from
    (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by positivity) hh)]

end OddZeta.Asym.Primitive
end

#lint+ docBlameThm
