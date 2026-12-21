module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientModes
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientExtract · v3.0.0

Shift windows §4.1, triangular coefficient extraction. A base may come
from several modes, including repeated copies of the same pole.
At the highest possible shift all summands have sign +1. Lower shifts
have already been separated. This also covers arbitrary positive
rational points without a multiplicative independence condition.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

variable {ι : Type*} [Fintype ι] {s m j : ℕ} {x : ι → ℚ} {r : ι → ℕ} {k : ι}

/-- Sum of the exponents of the orbit variables. -/
def order (p : ι → Mode m) : ℕ := ∑ i, (p i).2.val

/-- Only modes of at most the requested total weight and with the target
orbit length occur at the specified base. -/
def Triangular (m : ℕ) (x : ι → ℚ) (r : ι → ℕ) (k : ι) : Prop :=
  ∀ j, ∀ p : ι → Mode m, base x p = x k ^ j →
    (∑ i, weight (p i)) ≤ j ∧ (∀ i, 0 < weight (p i) → r i = r k)

/-- The number of shifts never exceeds the total weight. -/
theorem order_le (p : ι → Mode m) : order p ≤ ∑ i, weight (p i) :=
  sum_le_sum fun _ _ => Nat.le_add_left _ _

/-- The actual exponent in a triangular mode is the order times the target length. -/
theorem shift_eq (ht : Triangular m x r k) {p : ι → Mode m}
    (he : base x p = x k ^ j) : shift r p = r k * order p := by
  rw [shift, order, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : (p i).2.val = 0
  · rw [hi, mul_zero, mul_zero]
  rw [(ht j p he).2 i (by unfold weight; omega)]

/-- The top-order terms have all binomial indices zero, so no signs cancel. -/
theorem top_factor (ht : Triangular m x r k) {p : ι → Mode m}
    (he : base x p = x k ^ j) (hj : order p = j) : factor F r p = X ^ (r k * j) := by
  have hw := (ht j p he).1
  have hsum : ∑ i, 4 * (p i).1.val = 0 := by
    simp only [weight, sum_add_distrib] at hw
    unfold order at hj
    omega
  rw [factor, shift_eq ht he, hj]
  have hz : ∏ i, sign F[X] (p i) = 1 := by
    apply prod_eq_one
    intro i hi
    have hle := single_le_sum (f := fun i => 4 * (p i).1.val) (fun _ _ => Nat.zero_le _) hi
    have he' : (p i).1.val = 0 := by omega
    simp [sign, he']
  rw [hz, one_mul]

/-- Every factor is a scalar multiple of its specified power of X. -/
theorem scalar_factor (r : ι → ℕ) (p : ι → Mode m) (U : F[X]) :
    factor F r p * U = (∏ i, sign F (p i)) • ((X : F[X]) ^ shift r p * U) := by
  rw [smul_eq_C_mul, map_prod, factor, mul_assoc]
  simp [sign]

variable [DecidableEq ι]

/-- A mode supported on a single copy realizes the designated highest order. -/
theorem top_exists (x : ι → ℚ) (k : ι) (hj : j < 4 * m) :
    ∃ p : ι → Mode m, base x p = x k ^ j ∧ order p = j := by
  let p : ι → Mode m := fun i => ⟨0, ⟨if i = k then j else 0, by
    simp only [Fin.val_zero, Nat.sub_zero]
    split <;> omega⟩⟩
  refine ⟨p, ?_, ?_⟩
  · rw [base, prod_eq_single_of_mem k (mem_univ _)]
    · simp [p, weight]
    · intro i _ hi
      simp [p, weight, hi]
  · rw [order, sum_eq_single_of_mem k (mem_univ _)]
    · simp [p]
    · intro i _ hi
      simp [p, hi]

variable [CharZero F]

/-- Triangular inversion extracts each individual short power from the
grouped identities. Only the finite range j < 4m is needed. -/
theorem extract (ht : Triangular m x r k) {U : F[X]} {M : Submodule F F[X]}
    (he : ∀ a ∈ (univ : Finset (ι → Mode m)).image (base x),
      ∑ p : ι → Mode m with base x p = a, factor F r p * U ∈ M) :
    ∀ j < 4 * m, X ^ (r k * j) * U ∈ M := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    obtain ⟨p₀, hp, ho⟩ := top_exists x k hj
    let S : Finset (ι → Mode m) := univ.filter (fun p => base x p = x k ^ j)
    let T := S.filter (fun p => order p = j)
    have hne : T.Nonempty := ⟨p₀, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, ho⟩⟩
    have hsum : ∑ p ∈ S, factor F r p * U ∈ M :=
      he _ (mem_image.mpr ⟨p₀, mem_univ _, hp⟩)
    have hsub : T ⊆ S := filter_subset _ _
    have hlow : ∑ p ∈ S \ T, factor F r p * U ∈ M := by
      apply Submodule.sum_mem
      intro p hmem
      obtain ⟨hS, hT⟩ := mem_sdiff.mp hmem
      have hb := (mem_filter.mp hS).2
      have hlt := lt_of_le_of_ne ((order_le p).trans (ht _ p hb).1)
        (fun h => hT (mem_filter.mpr ⟨hS, h⟩))
      rw [scalar_factor, shift_eq ht hb]
      exact M.smul_mem _ (ih (order p) hlt (hlt.trans hj))
    rw [← sum_sdiff hsub] at hsum
    have htop := M.sub_mem hsum hlow
    rw [add_sub_cancel_left] at htop
    have ht' : ∑ p ∈ T, factor F r p * U = ∑ _p ∈ T, X ^ (r k * j) * U := by
      apply sum_congr rfl
      intro p hmem
      obtain ⟨hS, hT⟩ := mem_filter.mp hmem
      rw [top_factor ht (mem_filter.mp hS).2 hT]
    rw [ht', sum_const, ← Nat.cast_smul_eq_nsmul F] at htop
    have hcard : (T.card : F) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hv := M.smul_mem (T.card : F)⁻¹ htop
    rwa [inv_smul_smul₀ hcard] at hv

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
