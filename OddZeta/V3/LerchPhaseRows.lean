module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchSynthesis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A common analytic and arithmetic row at every rational shift · v3.0.0

The exceptional ordinary tower is read at its single argument 1/2. Its ordinary
alternating symbol vanishes even though its marked cubic supplies higher movements.
All other indices use the full radical circle of the specified even level.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped Classical
open Symbols

namespace Index

variable (i : Index)
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The higher part of the half-argument tower. Its cubic predecessor is excluded. -/
def Special : Prop := i.p = 2 ∧ 4 ≤ i.k ∧ i.a = 1 ∧ i.f = 1

/-- The phase indices in (5), including all the roots of each additive phase. -/
abbrev Phases := ZMod i.f × ZMod i.level

/-- The radical argument attached to one such index. -/
def radical (b : i.Phases) : ℂ := radial i.p i.level * phaseRoot b.1 b.2

/-- All radical arguments are nonzero algebraic numbers inside the open disk. -/
theorem radical_data (b : i.Phases) :
    i.radical b ∈ AlgNumbers ∧ i.radical b ≠ 0 ∧ ‖i.radical b‖ < 1 := by
  refine ⟨mul_mem (radial_mem _ _) (phaseRoot_mem _ _), ?_,
    radial_phase_norm_lt_one i.hp.one_lt _ _⟩
  exact mul_ne_zero (radial_ne_zero i.hp.one_lt _)
    (norm_ne_zero_iff.mp (by rw [phaseRoot_norm]; exact one_ne_zero))

/-- The full algebraic scalar of a phase in (5), with the inverse sign convention. -/
def scalar (b : i.Phases) : AlgNumbers :=
  ⟨(i.level : ℂ) ^ (i.k - 1) * (radial i.p i.level ^ i.h)⁻¹ *
    (coefficients i.f i.χ b.1 * (phaseRoot b.1 b.2 ^ i.h)⁻¹), by
    exact mul_mem
      (mul_mem (pow_mem (natCast_mem _ _) _) (inv_mem (pow_mem (radial_mem _ _) _)))
      (mul_mem (coefficients_mem le_rfl (character_mem i.χ) _)
        (inv_mem (pow_mem (phaseRoot_mem _ _) _)))⟩

/-- The same row can be evaluated on actual values, first classes or higher symbols. -/
def sample (f : ℂ → V) : V :=
  if i.Special then (2 : ℂ) • f (2 : ℂ)⁻¹
  else ∑ b : i.Phases, (i.scalar b : ℂ) • f (i.radical b)

/-- Numerical identification of this row, including the single-argument normalization
of the exceptional tower. -/
theorem sample_li : i.sample (fun x => li x i.k) = i.value := by
  rw [sample]
  split
  · rename_i h
    rw [i.value_at_one h.2.2.2, h.1, h.2.2.1, Rat.cast_one, dirichlet_one,
      Nat.cast_ofNat, li_eq_mul_phi, smul_eq_mul,
      mul_inv_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · rw [i.value_eq_li_sum, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_eq_mul, ← mul_assoc]
    rfl

/-- At low orders this is literally the two-sign evaluation in the endpoint matrices. -/
theorem sample_low {n : ℕ} (hi : i.Low n) (hn : n ≤ 2) (f : ℂ → V) :
    i.sample f = endpointSymbol f i.p n i.h i.χ := by
  have h : ¬i.Special := fun hs => by have := hs.2.1; have := hi.2; omega
  rw [sample, ite_eq_right h, Fintype.sum_prod_type]
  simp only [scalar, radical, (i.endpoint_data hi.1).1, hi.2, radial_two,
    Nat.cast_ofNat, inv_pow, inv_inv, endpointSymbol, Finset.smul_sum, mul_smul]
  let row (Q : ℕ) [NeZero Q] :=
    ∑ j : ZMod i.f, ∑ r : ZMod Q,
      (2 : ℂ) ^ (n - 1) • (Real.sqrt i.p : ℂ) ^ i.h • coefficients i.f i.χ j •
        (phaseRoot j r ^ i.h)⁻¹ • f ((Real.sqrt i.p : ℂ)⁻¹ * phaseRoot j r)
  have he (Q : ℕ) [NeZero Q] (hQ : Q = 2) : row Q = row 2 := by subst Q; rfl
  exact he i.level (i.endpoint_data hi.1).1

/-- Linear maps commute with the simultaneous phase row. -/
theorem map_sample (f : ℂ → V) (L : V →ₗ[ℂ] W) :
    L (i.sample f) = i.sample (L ∘ f) := by
  simp only [sample, apply_ite L, map_sum, map_smul, Function.comp_apply]

/-- The common logarithmic step, including the shorter presentation of the
exceptional tower at 1/2. -/
def step (v : ℂ → V) : V :=
  if i.Special then -v 2 else -((i.level : ℂ)⁻¹ • v (i.p : ℂ))

/-- All phases of a fixed radical level have step minus the prime class divided
by that level. No branch of a complex logarithm is chosen in this calculation. -/
theorem radical_step {v : ℂ → V} (hv : IsBracket v) (b : i.Phases) :
    v (i.radical b) = -((i.level : ℂ)⁻¹ • v (i.p : ℂ)) := by
  obtain ⟨ha, hn, _⟩ := i.radical_data b
  have hp : (i.p : ℂ) ≠ 0 := by exact_mod_cast i.hp.ne_zero
  have he : i.radical b ^ i.level * (i.p : ℂ) = ZMod.stdAddChar b.1 := by
    rw [radical, mul_pow, radial_pow, phaseRoot_pow, mul_comm _ (i.p : ℂ),
      mul_inv_cancel_left₀ hp]
  have hy := hv (pow_mem ha i.level) (natCast_mem _ _) (pow_ne_zero i.level hn) hp
  have hφ : v (ZMod.stdAddChar b.1) = 0 := by
    have h0 : ZMod.stdAddChar b.1 ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
    have h := hv.pow (phase_mem b.1) h0 i.f
    rw [phase_pow_period, hv.one] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (NeZero.ne _)
  rw [he, hφ, hv.pow ha hn] at hy
  rw [← smul_neg, eq_inv_smul_iff₀ (NeZero.ne (i.level : ℂ))]
  exact eq_neg_of_add_eq_zero_left hy.symm

/-- The observed first class before passing to the weight-one quotient. -/
def firstClass (v : ℂ → V) : V := i.sample (fun x => -v (1 - x))

/-- Linear dependence of a higher symbol on its complementary class. -/
def firstTest {r : ℕ} (B : V) (t : Test V ℂ r) : V →ₗ[ℂ] ℂ where
  toFun A := symbol A B t
  map_add' x y := by simp only [symbol, map_add]; ring
  map_smul' c x := by simp only [symbol, map_smul, smul_eq_mul, RingHom.id_apply]; ring

/-- The alternating test coincides with applying the analytic row to all the
individual symbols of the corresponding weight. -/
theorem sample_symbol {v : ℂ → V} (hv : IsBracket v) {r : ℕ} (t : Test V ℂ r) :
    i.sample (fun x => symbol (-v (1 - x)) (v x) t) =
      symbol (i.firstClass v) (i.step v) t := by
  change _ = firstTest (i.step v) t (i.sample (fun x => -v (1 - x)))
  rw [i.map_sample]
  by_cases h : i.Special
  · have h2 : v (2 : ℂ)⁻¹ = -v 2 := by
      have h0 : (2 : ℂ) ≠ 0 := by norm_num
      have he := hv (inv_mem (by norm_num)) (by norm_num) (inv_ne_zero h0) h0
      rw [inv_mul_cancel₀ h0, hv.one] at he
      exact eq_neg_of_add_eq_zero_left he.symm
    simp only [sample, step, h, ite_true, h2, Function.comp_apply]
    rfl
  · simp only [sample, step, h, ite_false, Function.comp_apply, i.radical_step hv]
    rfl

/-- At the exceptional half argument the true alternating symbol vanishes.
This is why the additional marked direction is necessary from order four onward. -/
theorem special_symbol (v : ℂ → V) (h : i.Special) {r : ℕ} (t : Test V ℂ r) :
    i.sample (fun x => symbol (-v (1 - x)) (v x) t) = 0 := by
  rw [sample, ite_eq_left h, show 1 - (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num]
  simp only [symbol, map_neg, smul_eq_mul]
  ring

end Index

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
