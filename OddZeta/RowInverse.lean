module

import Batteries.Tactic.Lint
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.RowInverse · v0.3.0

A two-coordinate inverse for positive tails. The index of a row and the
index of its first summand may both vary. All index sets use zero-based
numbering. The statements take convergence and strict order hypotheses
as arguments, so they also apply to other kernels.
-/

@[expose] public section

namespace OddZeta.RowInverse

/-- The first coordinate is a tail mass. The second is the tail sum
of the mass times a strictly ordered slope. -/
structure Tails where
  /-- Mass at one summand. -/
  w : ℕ → ℕ → ℝ
  /-- Slope at one summand. -/
  g : ℕ → ℕ → ℝ
  /-- Tail masses. -/
  A : ℕ → ℕ → ℝ
  /-- Weighted tail sums. -/
  C : ℕ → ℕ → ℝ
  /-- Each summand has positive mass. -/
  pos : ∀ n i, 0 < w n i
  /-- Mass decreases with the order at each fixed summand. -/
  mass : ∀ i, StrictAnti fun n => w n i
  /-- Slope increases with the order. -/
  rise : ∀ i, StrictMono fun n => g n i
  /-- Slope decreases along a row. -/
  fall : ∀ n, StrictAnti (g n)
  /-- Absolute convergence of the mass series and its value. -/
  sumA : ∀ n j, HasSum (fun i => if j ≤ i then w n i else 0) (A n j)
  /-- Absolute convergence of the weighted series and its value. -/
  sumC : ∀ n j, HasSum (fun i => if j ≤ i then w n i * g n i else 0) (C n j)

namespace Tails

variable (T : Tails)

/-- Tail mass strictly decreases along a row. -/
theorem start (n : ℕ) : StrictAnti (T.A n) := by
  intro j t hjt
  apply hasSum_lt (i := j) _ _ (T.sumA n t) (T.sumA n j)
  · intro i
    by_cases hi : t ≤ i
    · simp only [ite_eq_left hi, ite_eq_left (hjt.le.trans hi), le_refl]
    · simp only [ite_eq_right hi]
      split
      · exact (T.pos n i).le
      · exact le_rfl
  · simpa only [ite_eq_right (not_le.mpr hjt), ite_eq_left (le_refl j)] using T.pos n j

/-- Tail mass strictly decreases in the order. -/
theorem order (j : ℕ) : StrictAnti fun n => T.A n j := by
  intro n k hnk
  apply hasSum_lt (i := j) _ _ (T.sumA k j) (T.sumA n j)
  · intro i
    dsimp only
    split
    · exact (T.mass i hnk).le
    · exact le_rfl
  · simpa only [ite_eq_left (le_refl j)] using T.mass j hnk

private theorem shifted (n j : ℕ) (x : ℝ) :
    HasSum (fun i => if j ≤ i then T.w n i * (T.g n i - x) else 0)
      (T.C n j - x * T.A n j) := by
  convert (T.sumC n j).sub ((T.sumA n j).mul_left x) using 1
  ext i
  split <;> ring

/-- Taking the slope at the first summand makes deletion of that summand free. -/
theorem adjacent (n j : ℕ) :
    T.C n (j + 1) - T.g n j * T.A n (j + 1) =
      T.C n j - T.g n j * T.A n j := by
  have he := T.shifted n (j + 1) (T.g n j)
  have hf : (fun i => if j + 1 ≤ i then T.w n i * (T.g n i - T.g n j) else 0) =
      (fun i => if j ≤ i then T.w n i * (T.g n i - T.g n j) else 0) := by
    ext i
    by_cases hij : i = j
    · subst i
      simp
    · by_cases hj : j ≤ i
      · rw [ite_eq_left (show j + 1 ≤ i by omega), ite_eq_left hj]
      · rw [ite_eq_right (by omega : ¬j + 1 ≤ i), ite_eq_right hj]
  rw [hf] at he
  exact he.unique (T.shifted n j (T.g n j))

/-- The supporting slope of any earlier row strictly separates it from
every tail of every later row, even when the starting indices cross. -/
theorem support {n k : ℕ} (hnk : n < k) (j t : ℕ) :
    T.C n j - T.g n j * T.A n j < T.C k t - T.g n j * T.A k t := by
  have common (i : ℕ) (h : j ≤ i) :
      T.w n i * (T.g n i - T.g n j) < T.w k i * (T.g k i - T.g n j) := by
    calc
      _ ≤ T.w k i * (T.g n i - T.g n j) :=
        mul_le_mul_of_nonpos_right (T.mass i hnk).le (sub_nonpos.mpr ((T.fall n).antitone h))
      _ < _ := mul_lt_mul_of_pos_left (sub_lt_sub_right (T.rise i hnk) _) (T.pos k i)
  apply hasSum_lt (i := max j t) _ _ (T.shifted n j (T.g n j)) (T.shifted k t (T.g n j))
  · intro i
    dsimp only
    split_ifs with hj ht ht
    · exact (common i hj).le
    · exact mul_nonpos_of_nonneg_of_nonpos (T.pos n i).le
        (sub_nonpos.mpr ((T.fall n).antitone hj))
    · exact (mul_pos (T.pos k i) (sub_pos.mpr
        (lt_trans (T.fall n (lt_of_not_ge hj)) (T.rise i hnk)))).le
    · exact le_rfl
  · rw [ite_eq_left (le_max_left j t), ite_eq_left (le_max_right j t)]
    exact common _ (le_max_left j t)

/-- The pair of exact values determines both indices. -/
theorem injective : Function.Injective
    (fun p : ℕ × ℕ => (T.A p.1 p.2, T.C p.1 p.2)) := by
  rintro ⟨n, j⟩ ⟨k, t⟩ h
  obtain ⟨ha, hc⟩ := Prod.mk.inj h
  dsimp only at ha hc
  have hnk : n = k := by
    rcases lt_trichotomy n k with hlt | he | hgt
    · have := T.support hlt j t
      rw [ha, hc] at this
      exact (lt_irrefl _ this).elim
    · exact he
    · have := T.support hgt t j
      rw [ha, hc] at this
      exact (lt_irrefl _ this).elim
  subst k
  rw [(T.start n).injective ha]

/-- The signed test at a bracket returns the relative order. It also
handles equality at either endpoint of the bracket. -/
theorem decision {n k j t : ℕ} (ha : T.A n (j + 1) ≤ T.A k t)
    (hb : T.A k t ≤ T.A n j) :
    let d := T.C k t - T.C n j - T.g n j * (T.A k t - T.A n j)
    (n < k → 0 < d) ∧ (k < n → d < 0) ∧ (k = n → d = 0) := by
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · linarith only [T.support h j t]
  · have ht : j < t := by
      by_contra! hjt
      exact (not_lt.mpr hb) (lt_of_le_of_lt ((T.start n).antitone hjt) (T.order t h))
    have hg : T.g k t < T.g n j := lt_trans (T.rise t h) (T.fall n ht)
    have hm := mul_le_mul_of_nonneg_right hg.le (sub_nonneg.mpr ha)
    linarith only [hm, T.support h t (j + 1), T.adjacent n j]
  · subst k
    have h1 : t ≤ j + 1 := le_of_not_gt (fun h => (not_lt.mpr ha) (T.start n h))
    have h2 : j ≤ t := le_of_not_gt (fun h => (not_lt.mpr hb) (T.start n h))
    rcases (show t = j ∨ t = j + 1 by omega) with h | h
    · rw [h]
      ring
    · rw [h]
      linarith only [T.adjacent n j]

end Tails

end OddZeta.RowInverse

#lint+ docBlameThm
