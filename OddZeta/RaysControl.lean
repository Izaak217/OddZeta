module

import Batteries.Tactic.Lint
public import OddZeta.RaysGeometry
public import OddZeta.GraphSieveAnalytic
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysControl · v0.3.1

A single finite-type inequality controls the actual perturbations, the
length bound and endpoint roundoff, uniformly in all the local moduli.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


open Witness

variable {ι : Type} [Fintype ι] {α β : ι → ℝ} {u : ℕ → ι → ℝ}
  {a c t : ℝ} {X W L D : ℕ} {P : ι → ℕ} {r : Option ι → ℝ}

/-- The quantitative hypothesis entails the full rational independence
needed to exclude zero rounded coordinates. -/
theorem FiniteType.independent (hf : FiniteType α a) :
    LinearIndependent ℚ (fun l : Option ι => l.elim 1 α) := by
  classical
  obtain ⟨c,_,hf⟩ := hf
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  apply Fintype.linearIndependent_iff.mpr
  intro b he i
  by_cases hz : b = 0
  · rw [hz]; rfl
  let H := 1 + ∑ j, |(b j:ℝ)|
  have hh : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hb j : |(b j:ℝ)| ≤ H :=
    (single_le_sum (f:=fun j => |(b j:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  have ht := hf b hz H hh hb
  simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,zsmul_eq_mul,mul_one] at he
  rw [he,abs_zero,mul_zero] at ht
  exact (not_le.mpr one_pos ht).elim

/-- A common inverse-linear bound for all sufficiently late rows. -/
theorem affine_uniform (hu : ∀ i, Err 1 (fun n => u n i - (α i*n + β i))) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → ∀ i,
      |u n i - (α i*n + β i)| ≤ B/X := by
  classical
  choose C hp he using fun i => Asymptotics.IsBigO.exists_pos (hu i)
  let B := 1 + ∑ i, C i
  have hb : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg fun i _ => (hp i).le)
  have hm i : C i ≤ B :=
    (single_le_sum (f:=C) (fun j _ => (hp j).le) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr fun i => (he i).bound)
  refine ⟨B,hb,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with X hx hx'
  intro n hn i
  have h := hN n (hx.trans hn) i
  simp only [Real.norm_eq_abs,pow_one,eps,
    abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)),mul_one_div] at h
  exact h.trans (div_le_div₀ (zero_le_one.trans hb) (hm i) (by positivity) (by exact_mod_cast hn))

omit [Fintype ι] in
/-- The covering budget bounds the geometric length and absorbs the
inverse-linear phase error. -/
theorem covering_budget (ha : 1 ≤ a) (hc : 1 ≤ c) (hW : 0 < W) (hL : 0 < L)
    (ht : 0 < t) (ht' : t ≤ 1) (he : c*((W:ℝ)*L)^(a+1) ≤ X*t^a) :
    L ≤ X ∧ c*L ≤ X*t := by
  have hw : (1:ℝ) ≤ W := by exact_mod_cast hW
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (L:ℝ) ≤ ((W:ℝ)*L)^(a+1) :=
    (le_mul_of_one_le_left (by positivity) hw).trans
      (Real.self_le_rpow_of_one_le (one_le_mul_of_one_le_of_one_le hw hl) (by linarith))
  have h₂ : t^a ≤ t := Real.rpow_le_self_of_le_one ht.le ht' ha
  have h₃ := (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hc)).trans
    (he.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)))
  exact ⟨Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg _) hc).trans
    (h₃.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ht'))),h₃⟩

variable [DecidableEq ι]

/-- A single zero row in a narrow strip suffices to absorb a constant
endpoint discrepancy in the final real-variable estimate. -/
theorem Covers.volume_floor (hc : Covers α D P L r) (hL : 0 < L)
    (hr : ∀ l, 0 < r l) (hd : ∀ l : Option ι, 0 < l.elim D P) :
    1 ≤ 2*packCost ι * boxVolume D P r / L := by
  let w := narrow r none (1/L)
  have hw l : 0 < w l := by
    unfold w narrow
    have := hr l
    split <;> positivity
  have hw' l : w l ≤ r l := by
    unfold w narrow
    split
    · rw [one_div,inv_mul_eq_div]
      exact div_le_self (hr l).le (by exact_mod_cast hL)
    · rw [one_mul]
  have ht := hc.packing hL hr hd w 0 hw hw' {0}
    (by simp [dividesRow]) (by
      intro z hz l
      obtain rfl := mem_singleton.mp hz
      have hp := hw l
      cases l <;> simp only [linear,Pi.zero_apply,Option.elim_none,Option.elim_some,
        Int.cast_zero,mul_zero,sub_zero,abs_zero] <;> linarith)
  rw [card_singleton,Nat.cast_one] at ht
  unfold w at ht
  rw [boxVolume_narrow,one_div,inv_mul_eq_div] at ht
  exact ht.trans_eq (by ring)

end OddZeta.GraphSieve
end

#lint+ docBlameThm
