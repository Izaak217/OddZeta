module

import Batteries.Tactic.Lint
public import OddZeta.Counting
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysFiniteType · v0.3.1

Finite-type separation and a uniform reciprocal-square bound.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


variable {ι : Type} [Fintype ι] {α : ι → ℝ} {a : ℝ}

/-- The finite-type hypothesis on one and the slopes, using the maximum
norm formulation with a separate upper bound H. -/
def FiniteType (α : ι → ℝ) (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ b : Option ι → ℤ, b ≠ 0 → ∀ H : ℝ, 1 ≤ H →
    (∀ i, |(b i:ℝ)| ≤ H) →
    1 ≤ c * H^a * |(b none:ℝ) + ∑ i, (b (some i):ℝ) * α i|

/-- Separation needed for a product of fourth-power kernels in the
individual bands of radius 2H. -/
def Separated (α : ι → ℝ) (H : ℕ) (R : ℝ) : Prop :=
  ∀ k : ι → ℤ, k ≠ 0 → (∀ i, |(k i:ℝ)| ≤ 4*H) → 1 ≤ R * distZ (freq k α)

/-- Taking the nearest integer for the constant coefficient yields the
uniform separation of the circle frequencies. -/
theorem FiniteType.separated (h : FiniteType α a) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 0 < H → Separated α H (C * (H:ℝ)^a) := by
  obtain ⟨c,hc,h⟩ := h
  let M := 4 + 4*∑ i, |α i|
  have hM : 4 ≤ M := le_add_of_nonneg_right (by positivity)
  have hM' : 0 < M := by linarith
  refine ⟨c*M^a,by positivity,?_⟩
  intro H hH k hk hb
  let m := round (freq k α)
  let b : Option ι → ℤ := fun i => i.elim (-m) k
  have h₁ : (1:ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have h₂ : 4*H ≤ M*(H:ℝ) := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)
  have hn : b ≠ 0 := fun e => hk (funext fun i => congrFun e (some i))
  have hu : |freq k α| ≤ 4*(H:ℝ)*∑ i, |α i| := by
    rw [freq,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)
  have hv : |(m:ℝ)| ≤ M*H := by
    have ht := abs_sub_le (m:ℝ) (freq k α) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at ht
    have hd : |freq k α - m| ≤ 1/2 := abs_sub_round _
    unfold M
    linarith
  have hh := h b hn (M*H) (by linarith) (by
    rintro (_ | i)
    · simpa [b] using hv
    · exact (hb i).trans h₂)
  rw [mul_rpow hM'.le (Nat.cast_nonneg _),← mul_assoc] at hh
  simpa only [b, Option.elim_none, Option.elim_some, Int.cast_neg, neg_add_eq_sub,
    m,distZ,freq] using hh

/-- The elementary reciprocal-square sum by telescoping. -/
theorem square_sum (N : ℕ) : ∑ j ∈ Icc 1 N, ((j:ℝ)⁻¹)^2 ≤ 2 - 2/((N:ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    have hi : (Icc 1 (n+1) : Finset ℕ) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [hi,sum_insert (by simp)]
    push_cast
    have h : (((n:ℝ)+1)⁻¹)^2 ≤ 2/(n+1) - 2/(n+1+1) := by
      field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith

variable {γ : Type}

/-- On one side of zero the scaled-distance bins are distinct. -/
theorem square_half (G : Finset γ) (φ : γ → ℝ) {R : ℝ} (hR : 0 < R)
    (hz : ∀ i ∈ G, 1 ≤ R*distZ (φ i))
    (hs : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → 1 ≤ R*distZ (φ i - φ j))
    (hc : ∀ i ∈ G, ∀ j ∈ G, (0 ≤ φ i - (round (φ i):ℤ)) ↔ (0 ≤ φ j - (round (φ j):ℤ))) :
    ∑ i ∈ G, ((distZ (φ i))⁻¹)^2 ≤ R^2*2 := by
  let b := fun i => ⌊R*distZ (φ i)⌋₊
  have hb (i : γ) (hi : i ∈ G) : b i ∈ Icc 1 ⌊R⌋₊ := by
    refine mem_Icc.mpr ⟨Nat.le_floor (by simpa using hz i hi), Nat.floor_mono ?_⟩
    exact mul_le_of_le_one_right hR.le ((distZ_bounds _).2.trans (by norm_num))
  calc
    _ ≤ ∑ j ∈ Icc 1 ⌊R⌋₊, R^2 * ((j:ℝ)⁻¹)^2 := by
      apply sum_le_sum_of_injOn b
      · intro i hi j hj he
        by_contra neq
        exact bins_distinct hR.le (hc i hi j hj) (hs i hi j hj neq) he
      · rintro _ hk
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
        exact hb i hi
      · intro i hi
        have hp : 0 < distZ (φ i) := pos_of_mul_pos_right
          (zero_lt_one.trans_le (hz i hi)) hR.le
        have hk : 0 < (b i : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (hb i hi)).1
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity) _ 2
        rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ hp,div_mul_eq_mul_div,one_le_div hk]
        exact Nat.floor_le (by positivity : 0 ≤ R*distZ (φ i))
      · intro _ _ _
        positivity
    _ = R^2 * ∑ j ∈ Icc 1 ⌊R⌋₊, ((j:ℝ)⁻¹)^2 := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((square_sum _).trans (sub_le_self _ (by positivity))) (sq_nonneg _)

/-- Summing both sides costs a fixed factor with no logarithmic loss. -/
theorem square_bound (G : Finset γ) (φ : γ → ℝ) {R : ℝ} (hR : 0 < R)
    (hz : ∀ i ∈ G, 1 ≤ R*distZ (φ i))
    (hs : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → 1 ≤ R*distZ (φ i - φ j)) :
    ∑ i ∈ G, ((distZ (φ i))⁻¹)^2 ≤ 4*R^2 := by
  let p := fun i => 0 ≤ φ i - (round (φ i):ℤ)
  rw [← sum_filter_add_sum_filter_not G p,show 4*R^2 = R^2*2+R^2*2 by ring]
  refine add_le_add (square_half _ _ hR
    (fun i hi => hz i (mem_filter.mp hi).1)
    (fun i hi j hj => hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) ?_)
    (square_half _ _ hR
    (fun i hi => hz i (mem_filter.mp hi).1)
    (fun i hi j hj => hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) ?_)
  · exact fun i hi j hj => iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · exact fun i hi j hj => iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2

end OddZeta.GraphSieve
end

#lint+ docBlameThm
