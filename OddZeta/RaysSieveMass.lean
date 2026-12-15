module

import Batteries.Tactic.Lint
public import OddZeta.RaysRestricted
public import OddZeta.GraphSieveAnalytic
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysSieveMass · v0.3.1

Absorb subpower losses and the unsifted volume error in one length estimate.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


/-- The finite sieve and the uniform lattice estimate combine with only
three factors of the common subpower bound. -/
theorem finite_mass {N T V U R M B Z b k c ω : ℝ} {L : ℕ}
    (hL : 0 < L) (hV : 0 ≤ V) (hB : 0 ≤ B) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hk : 0 ≤ k) (hc : 0 ≤ c) (hw : 0 ≤ ω) (hw' : ω ≤ 1)
    (hZ : 1 ≤ Z) (hU : 0 ≤ U) (hU' : U ≤ Z) (hR : R ≤ Z) (hcost : c ≤ k*Z)
    (hv : |T-V| ≤ b*V/L)
    (he : |N-ω*T| * L ≤ ((1+2*c)*(B*V))*U*R*M + c*(B*V)) :
    |N-ω*V| * L ≤ ((1+2*k)*B*M+k*B+b)*V*Z^3 := by
  have hz := zero_lt_one.trans_le hZ
  have h₀ : 1+2*c ≤ (1+2*k)*Z := by linarith only [hZ,hcost]
  have h₁ : ((1+2*c)*(B*V))*U*R*M ≤ (1+2*k)*B*M*V*Z^3 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR
      (show 0 ≤ (1+2*c)*(B*V)*U by positivity)) hM).trans ?_
    calc
      _ ≤ ((1+2*k)*Z*(B*V))*Z*Z*M := by gcongr
      _ = _ := by ring
  have h₂ : c*(B*V) ≤ k*B*V*Z^3 := by
    calc
      _ ≤ k*Z*(B*V) := mul_le_mul_of_nonneg_right hcost (by positivity)
      _ = k*B*V*Z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hZ (by decide)) (by positivity)
  have h₃ : |ω*T-ω*V| * L ≤ b*V*Z^3 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hw')
      (Nat.cast_nonneg L)).trans ?_
    exact ((le_div_iff₀ (by positivity : (0:ℝ) < L)).mp hv).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hZ))
  refine (mul_le_mul_of_nonneg_right (abs_sub_le N (ω*T) (ω*V))
    (Nat.cast_nonneg L)).trans ?_
  linarith only [he,h₁,h₂,h₃]

/-- Conversion of three separate subpower bounds to one prescribed power. -/
theorem triple_power {X ε δ : ℝ} (hx : 1 ≤ X) (hδ : 3*δ ≤ ε) :
    (X^δ)^3 ≤ X^ε := by
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)

/-- Bound the combinatorial cost of the unit restriction. -/
theorem Units.cost_bound {S : Finset Nat.Primes} {r k K : ℕ} {Z : ℝ}
    (h : ((primeBase S).divisors.card:ℝ)^r * (1+(K:ℝ)) ≤ Z) :
    cost r k S ≤ (k*3:ℝ)*Z := by
  have he : ((primeBase S).divisors.card:ℝ)^r ≤ Z :=
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans h
  rw [cost]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg k)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

end OddZeta.GraphSieve
end

#lint+ docBlameThm
