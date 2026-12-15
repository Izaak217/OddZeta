module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveGeometry
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveScale · v0.3.1

A polynomial parameter length dominates both the possible large-prime
factors and the prescribed exceptional list. Contraction by a fixed
multiple of that length leaves polynomial volume.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Filter
open scoped Topology

/-- Two copies of the coordinate space, for the original and supplemental steps. -/
abbrev Directions (ι : Type) := Option ι ⊕ Option ι

/-- Polynomial side length of the parameter cube. -/
def side (a X : ℝ) : ℕ := ⌊X^a⌋₊

/-- A factor budget for determinants of coordinates of size X squared. -/
def budget (X : ℝ) : ℕ := ⌈4 * Real.log X / Real.log 2⌉₊ + 2

/-- Every determinant bounded by twice X to the fourth has the required
prime-factor budget. -/
theorem budget_bound {X : ℕ} (hx : 0 < X) : 2*(X^2)^2 < 2^budget X := by
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (div_le_iff₀ h₂).mp (Nat.le_ceil (4 * Real.log X / Real.log 2))
  suffices 2*((X:ℝ)^2)^2 < (2:ℝ)^budget X by exact_mod_cast this
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    budget,Nat.cast_add]
  push_cast
  linarith

/-- A small fixed reciprocal-square mass for the excluded primes. -/
theorem prepare_tail (g r : ℕ) :
    ∃ η : ℝ, ∃ U : Finset Nat.Primes, (g:ℝ)*η*3^r ≤ 1/4 ∧
      ∀ P : Finset Nat.Primes, Disjoint P U → (∑ p ∈ P, 1/(p.val:ℝ)^2) ≤ η := by
  let η := 1 / (4*((g:ℝ)+1)*3^r)
  obtain ⟨U,hU⟩ := small_tail (by unfold η; positivity : 0 < η)
  refine ⟨η,U,?_,hU⟩
  unfold η
  field_simp
  linarith

/-- The finite sieve and an exceptional list of logarithmic fourth-power
size fit into any fixed positive polynomial side length. -/
theorem side_budget (g r : ℕ) (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, 0 < side a X ∧ ∀ Z : Finset ℤ, (Z.card:ℝ) ≤ C * (Real.log X)^4 →
      4*(g*r^2*(budget X + 1) + Z.card)*2^r ≤ side a X := by
  let W : ℝ := 4/Real.log 2
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : 0 < W := by unfold W; positivity
  let F := 4*((g:ℝ)*r^2*(W+4)+C)*2^r
  have hlim := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ) ha).const_mul_left F
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), hlim.def one_pos] with X hx hl h
  have hx' := zero_lt_one.trans_le hx
  have hl' := zero_lt_one.trans_le hl
  simp only [Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx'.le a),one_mul] at h
  have ht := (le_abs_self _).trans h
  have h₁ : 1 ≤ Real.log X ^ 4 := one_le_pow₀ hl
  have h₂' : Real.log X ≤ Real.log X ^ 4 := le_self_pow₀ hl (by decide)
  have h₃ : (budget X:ℝ) + 1 ≤ (W+4) * Real.log X ^ 4 := by
    have hb := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * Real.log X / Real.log 2)
    rw [budget,Nat.cast_add]
    push_cast
    have he : 4 * Real.log X / Real.log 2 = W * Real.log X := by unfold W; ring
    rw [he] at hb ⊢
    linarith [mul_le_mul_of_nonneg_left h₂' hw.le]
  refine ⟨Nat.floor_pos.mpr (Real.one_le_rpow hx ha.le),?_⟩
  intro Z hz
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ 4*((g:ℝ)*r^2*((W+4)*(Real.log X)^4)+C*(Real.log X)^4)*2^r := by gcongr
    _ = F*(Real.log X)^4 := by unfold F; ring
    _ ≤ _ := ht

/-- Contraction and remaining volume estimates at the smaller scale. -/
theorem scale_limit {κ c : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1)
    (hc : 1 ≤ c) {r : ℕ} (hr : 0 < r) :
    let a := κ/4/r
    let H := fun X => c * (side a X:ℝ)
    Tendsto (fun X => X / H X) atTop atTop ∧
      ∀ᶠ X : ℝ in atTop, 1 ≤ H X ∧ (H X)^r ≤ c^r * X^(κ/4) := by
  let a := κ/4/r
  have hc' := zero_lt_one.trans_le hc
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < r := by positivity
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one hr₀).mpr (by linarith)
  have hl (X : ℝ) (hx : 1 ≤ X) : 1 ≤ (side a X:ℝ) := by
    exact_mod_cast (Nat.floor_pos.mpr (Real.one_le_rpow hx ha.le))
  constructor
  · apply tendsto_atTop_mono' _ _ ((tendsto_rpow_atTop (sub_pos.mpr ha')).atTop_div_const hc')
    filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
    have hx' := zero_lt_one.trans_le hx
    have hl' := (hl X hx)
    have hL := zero_lt_one.trans_le hl'
    rw [Real.rpow_sub hx',Real.rpow_one,div_div]
    apply div_le_div_of_nonneg_left hx'.le (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ X^a)) hc'.le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
    have hx' := zero_lt_one.trans_le hx
    refine ⟨one_le_mul_of_one_le_of_one_le hc (hl X hx),?_⟩
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (X^a)^r := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
      _ = X^(κ/4) := by
        rw [← Real.rpow_mul_natCast hx'.le,show a*(r:ℝ) = κ/4 by
          unfold a; exact div_mul_cancel₀ _ hr₀.ne']

end OddZeta.GraphSieve
end

#lint+ docBlameThm
