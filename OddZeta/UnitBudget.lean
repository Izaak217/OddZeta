module

import Batteries.Tactic.Lint
public import OddZeta.UnitLoss
public import OddZeta.UnitSieve
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.UnitBudget · v0.3.1

Uniform subpower bounds in the finite-type estimate. The estimate is
simultaneous over all prime sets whose product is polynomially bounded.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve.Units

open Finset Filter
open scoped Topology

open Curve Asym
variable {A ε : ℝ}

/-- Any fixed power of the number of divisor choices is negligible. -/
theorem subpower (r : ℕ) (hA : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ S : Finset Nat.Primes, (primeBase S:ℝ) ≤ X^A →
      ((primeBase S).divisors.card:ℝ)^r ≤ X^ε := by
  let η := ε / 2 / (A+1) / (r+1:ℝ)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hB⟩ := divisor_bound hp
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).eventually (eventually_ge_atTop (K^r))]
    with X hx hX
  have h0 := one_pos.trans_le hx
  intro S hs
  have hη : A * η * r ≤ ε/2 := by
    calc
      _ ≤ (A+1) * η * (r+1:ℝ) := by gcongr <;> linarith
      _ = ε/2 := by unfold η; field_simp
  have hm := (hB S).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hs hp.le) hK.le)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hm r).trans ?_
  rw [mul_pow, ← Real.rpow_mul h0.le,← Real.rpow_mul_natCast h0.le]
  exact (mul_le_mul hX (Real.rpow_le_rpow_of_exponent_le hx hη) (by positivity)
    (by positivity)).trans_eq (by rw [← Real.rpow_add h0, add_halves])

/-- The determinant factor budget is logarithmic even on the squared scale. -/
theorem log_budget (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 1 + (budget (X^2):ℝ) ≤ X^ε := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M := 8/Real.log 2 + 4
  have ht := (isLittleO_log_rpow_rpow_atTop 1 he).const_mul_left M
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), ht.def one_pos] with X hx hlog hh
  have hn := zero_le_one.trans hlog
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*(2 * Real.log X)/Real.log 2)
  simp only [Real.rpow_one,Real.norm_eq_abs,one_mul,abs_of_nonneg
    (Real.rpow_nonneg (zero_le_one.trans hx) ε)] at hh
  refine le_trans ?_ ((le_abs_self _).trans hh)
  rw [budget,Real.log_pow]
  push_cast
  unfold M
  rw [add_mul,div_mul_eq_mul_div,show 8*Real.log X = 4*(2*Real.log X) by ring]
  linarith only [hu,hlog]

/-- Uniform coefficient and error bounds for a growing prime set. -/
theorem budget_bounds {ι : Type} [Fintype ι] [DecidableEq ι] {G : Finset (ι × ι)}
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (r : ℕ) (hA : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset Nat.Primes, (primeBase S:ℝ) ≤ (X:ℝ)^A →
      graphFactor G S * partDensity S^r ≤ 1 ∧
      1 ≤ (X:ℝ)^ε * (graphFactor G S * partDensity S^r) ∧
      ((primeBase S).divisors.card : ℝ)^r * (1+(budget ((X:ℝ)^2):ℝ)) ≤ (X:ℝ)^ε := by
  have hp := (graphFactor_bounds hG ∅).1
  have he' : 0 < ε/2 := by positivity
  have hℕ := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hℕ.eventually (subpower r hA he'), hℕ.eventually (log_budget he'),
    (tendsto_rpow_atTop he' |>.comp hℕ).eventually (eventually_ge_atTop (1 / graphFactor G ∅)),
    hℕ.eventually (eventually_gt_atTop 0)] with X hb hl hq hx
  have hx' : (0:ℝ) < X := hx
  have hpow : (X:ℝ)^(ε/2) * (X:ℝ)^(ε/2) = (X:ℝ)^ε := by
    rw [← Real.rpow_add hx', add_halves]
  intro S hs
  have hg := graphFactor_bounds hG S
  have hw := partDensity_pos S
  have hu := hb S hs
  refine ⟨(mul_le_of_le_one_right hg.1.le
    (pow_le_one₀ hw.le (Primitive.density_le S))).trans hg.2,?_,
    (mul_le_mul hu hl (by positivity) (by positivity)).trans_eq hpow⟩
  have h₁ : 1 ≤ (X:ℝ)^(ε/2) * graphFactor G S :=
    ((div_le_iff₀ hp).mp hq).trans (mul_le_mul_of_nonneg_left
      (uniform_graph hG S) (Real.rpow_nonneg hx'.le _))
  have h₂ : 1 ≤ (X:ℝ)^(ε/2) * partDensity S^r := by
    have ht := one_le_pow₀ (inverse_le S) (n := r)
    rw [mul_pow] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hu (pow_nonneg hw.le _))
  exact (one_le_mul_of_one_le_of_one_le h₁ h₂).trans_eq (by rw [mul_mul_mul_comm,hpow])

end OddZeta.GraphSieve.Units
end

#lint+ docBlameThm
