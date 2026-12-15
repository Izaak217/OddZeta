module

import Batteries.Tactic.Lint
public import OddZeta.RaysMeasure
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysMonomial · v0.3.1

Integer polynomials representing fixed rational multiples of distinct powers.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


namespace MonomialFamily

open Polynomial

variable {ι : Type} [Fintype ι] {k : ι → ℕ} {m b : ι → ℤ} {q : ι → ℚ}

/-- Clear a fixed finite family of rational multipliers at once. -/
theorem clear_multipliers (hq : ∀ i, q i ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∃ m : ι → ℤ, (∀ i, m i ≠ 0) ∧
      ∀ i, (m i:ℝ) = (D:ℝ)*(q i:ℝ) := by
  classical
  let D := ∏ i, (q i).den
  have hp : 0 < D := prod_pos fun i _ => (q i).den_pos
  have hd (i) : (q i).den ∣ D := dvd_prod_of_mem (fun j => (q j).den) (mem_univ i)
  choose t ht using hd
  let m := fun i => (q i).num * (t i:ℤ)
  have he i : (m i:ℝ) = (D:ℝ)*(q i:ℝ) := by
    have h := Nat.cast_ne_zero (R:=ℝ) |>.mpr (q i).den_ne_zero
    unfold m
    rw [ht i,Rat.cast_def]
    push_cast
    field_simp
  refine ⟨D,hp,m,fun i => ?_,he⟩
  have hn := mul_ne_zero (Nat.cast_ne_zero (R:=ℝ) |>.mpr hp.ne') (Rat.cast_ne_zero.mpr (hq i))
  exact fun h => hn ((he i).symm.trans (by rw [h,Int.cast_zero]))

/-- The polynomial encoding one vector of integer coefficients. -/
def form (k : ι → ℕ) (m b : ι → ℤ) : Polynomial ℤ :=
  ∑ i, C (m i*b i)*X^(k i)

/-- The degree is bounded by a constant determined by the original powers. -/
theorem form_degree (m b : ι → ℤ) (k : ι → ℕ) :
    (form k m b).natDegree ≤ univ.sup k := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans
    (Finset.le_sup (f:=k) hi)

/-- Distinct powers preserve nonvanishing for every nonzero vector. -/
theorem form_ne (hk : Function.Injective k) (hm : ∀ i, m i ≠ 0) (hb : b ≠ 0) :
    form k m b ≠ 0 := by
  classical
  intro hz
  apply hb
  funext i
  have he : (form k m b).coeff (k i) = m i * b i := by
    rw [form,finsetSum_coeff,sum_eq_single_of_mem i (mem_univ i)]
    · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
    · intro j _ hji
      rw [coeff_C_mul_X_pow,ite_eq_right (hk.ne (Ne.symm hji))]
  rw [hz,coeff_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (hm i)

/-- The fixed multipliers cost a constant factor in coefficient height. -/
theorem form_height {H : ℝ} (hH : 0 ≤ H) (hb : ∀ i, |(b i:ℝ)| ≤ H)
    (m : ι → ℤ) (k : ι → ℕ) (n : ℕ) :
    |((form k m b).coeff n:ℝ)| ≤ (1+∑ i, |(m i:ℝ)|)*H := by
  rw [form,finsetSum_coeff,Int.cast_sum,add_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (le_add_of_nonneg_of_le
    (mul_nonneg zero_le_one hH) (sum_le_sum ?_))
  intro i _
  rw [coeff_C_mul_X_pow]
  split
  · rw [Int.cast_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
  · rw [Int.cast_zero,abs_zero]
    positivity

/-- Exact value of the polynomial at the chosen argument. -/
theorem form_eval {D : ℕ} (hm : ∀ i, (m i:ℝ) = D*(q i:ℝ))
    (k : ι → ℕ) (b : ι → ℤ) (x : ℝ) :
    (form k m b).eval₂ (Int.castRingHom ℝ) x =
      (D:ℝ)*∑ i, (b i:ℝ) * ((q i:ℝ)*x^(k i)) := by
  simp only [form,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,
    Int.coe_castRingHom,Int.cast_mul,hm,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

end MonomialFamily

end OddZeta.GraphSieve
end

#lint+ docBlameThm
