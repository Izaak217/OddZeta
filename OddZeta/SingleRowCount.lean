module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.SingleRowCount · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- The weight of a finite prime set, with each prime counted once. -/
noncomputable def mass (S : Finset ℕ) : ℝ := ∑ p ∈ S, log p

/-- Logarithmic weight is nonnegative even if the indexing set includes zero. -/
theorem mass_nonneg (S : Finset ℕ) : 0 ≤ mass S :=
  sum_nonneg fun p _ => Real.log_natCast_nonneg p

/-- Passing to more primes can only increase the logarithmic weight. -/
theorem mass_mono {S T : Finset ℕ} (h : S ⊆ T) : mass S ≤ mass T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Real.log_natCast_nonneg _

/-- A row viewed as its incidence vector on an ambient set of primes. -/
noncomputable def inc (S : Finset ℕ) (p : ℕ) : ℝ := if p ∈ S then 1 else 0

/-- The weighted sum of the incidence vector recovers the row weight. -/
theorem mass_eq {S P : Finset ℕ} (h : S ⊆ P) :
    mass S = ∑ p ∈ P, log p * inc S p := by
  have hf : P.filter (· ∈ S) = S := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun hp => h hp))
  simp only [inc, mul_ite, mul_one, mul_zero, ← sum_filter, hf, mass]

/-- Weighted Cauchy–Schwarz on prime multiplicities with an exact double count. -/
theorem mass_square (I P : Finset ℕ) (M : ℕ → Finset ℕ)
    (hM : ∀ n ∈ I, M n ⊆ P) :
    (∑ n ∈ I, mass (M n)) ^ 2 ≤
      mass P * ∑ n ∈ I, ∑ m ∈ I, mass (M n ∩ M m) := by
  let t := fun p => ∑ n ∈ I, inc (M n) p
  have hsum : (∑ n ∈ I, mass (M n)) = ∑ p ∈ P, log p * t p := by
    simp only [t, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun n hn => mass_eq (hM n hn)
  have hsum2 : (∑ n ∈ I, ∑ m ∈ I, mass (M n ∩ M m)) =
      ∑ p ∈ P, log p * (t p)^2 := by
    simp only [t, sq, sum_mul_sum]
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [mass_eq ((show M n ∩ M m ⊆ M n from inter_subset_left).trans (hM n hn))]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p ∈ M n <;> simp [inc,h]
  rw [hsum, hsum2]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul P
    (fun p _ => Real.log_natCast_nonneg p)
    (fun p _ => mul_nonneg (Real.log_natCast_nonneg p) (sq_nonneg _))
    (fun p _ => by exact le_of_eq (by ring))

/-- Separate the diagonal row weight from the off-diagonal overlaps. -/
theorem overlap_sum (I : Finset ℕ) (M : ℕ → Finset ℕ) {E : ℝ}
    (hE : 0 ≤ E) (hp : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → mass (M n ∩ M m) ≤ E) :
    (∑ n ∈ I, ∑ m ∈ I, mass (M n ∩ M m)) ≤
      (∑ n ∈ I, mass (M n)) + (I.card : ℝ)^2 * E := by
  calc
    _ ≤ ∑ n ∈ I, ∑ m ∈ I, ((if m = n then mass (M n) else 0) + E) := by
      refine sum_le_sum fun n hn => sum_le_sum fun m hm => ?_
      by_cases h : m = n
      · subst m
        simpa using hE
      · simpa [h] using hp n hn m hm (Ne.symm h)
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul]
      rw [sum_congr (s₂ := I) (g := fun n => mass (M n)) rfl
        (fun n hn => ite_eq_left hn)]
      ring

/-- Once the pair term is absorbable, the total loss is at most twice the
ambient weight bound. The last step converts it to a bound on the row count. -/
theorem block_count (I P : Finset ℕ) (M : ℕ → Finset ℕ) {U L E : ℝ}
    (hU : mass P ≤ U) (hE : 0 ≤ E) (habs : 2 * U * E ≤ L^2)
    (hM : ∀ n ∈ I, M n ⊆ P) (hL : ∀ n ∈ I, L ≤ mass (M n))
    (hp : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → mass (M n ∩ M m) ≤ E) :
    (I.card : ℝ) * L ≤ 2 * U := by
  let W := ∑ n ∈ I, mass (M n)
  have hW : 0 ≤ W := sum_nonneg fun n _ => mass_nonneg _
  have hU0 := (mass_nonneg P).trans hU
  have hlow : (I.card : ℝ) * L ≤ W := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hL
  by_cases h : (I.card : ℝ) * L ≤ 0
  · exact h.trans (by positivity)
  have hmain : W^2 ≤ U * (W + (I.card : ℝ)^2 * E) :=
    (mass_square I P M hM).trans
      (mul_le_mul hU (overlap_sum I M hE hp)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg _) hU0)
  have hsmall : (I.card : ℝ)^2 * (2 * U * E) ≤ W^2 := by
    refine (mul_le_mul_of_nonneg_left habs (sq_nonneg (I.card : ℝ))).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (not_le.mp h).le hlow _
  refine hlow.trans (le_of_mul_le_mul_left ?_ ((not_le.mp h).trans_le hlow))
  nlinarith only [hmain, hsmall]

/-- Real block sizes remove a lower bound on the integer part of the block size.
Only pairs at distance strictly less than the block size enter the estimate. -/
theorem dyadic_count {X : ℕ} {I : Finset ℕ} (hI : I ⊆ Ico X (2*X))
    (P : Finset ℕ) (M : ℕ → Finset ℕ) {U L E H : ℝ}
    (hU : mass P ≤ U) (hE : 0 ≤ E) (habs : 2 * U * E ≤ L^2)
    (hH : 0 < H) (hM : ∀ n ∈ I, M n ⊆ P) (hL : ∀ n ∈ I, L ≤ mass (M n))
    (hp : ∀ n ∈ I, ∀ m ∈ I, n < m → (m : ℝ) - n < H → mass (M n ∩ M m) ≤ E) :
    (I.card : ℝ) * L ≤ (X / H + 1) * (2 * U) := by
  let f := fun n : ℕ => ⌊((n : ℝ) - X) / H⌋₊
  let T := range (⌊(X : ℝ) / H⌋₊ + 1)
  have hf : ∀ n ∈ I, f n ∈ T := by
    intro n hn
    have hm : (n : ℝ) < 2 * X := by exact_mod_cast (mem_Ico.mp (hI hn)).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith) hH.le)))
  have same : ∀ n ∈ I, ∀ m : ℕ, f n = f m → (m : ℝ) - n < H := by
    intro n hn m he
    have hn' : (X : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp (hI hn)).1
    have hlo : (f n : ℝ) ≤ ((n : ℝ) - X) / H :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr hn') hH.le)
    have hhi : ((m : ℝ) - X) / H < (f m : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← he] at hhi
    linarith only [(div_lt_iff₀ hH).mp hhi, (le_div_iff₀ hH).mp hlo]
  have hb : ∀ j ∈ T, ∑ _n ∈ I.filter (fun n => f n = j), L ≤ 2 * U := by
    intro j _
    simp only [sum_const, nsmul_eq_mul]
    refine block_count _ P M hU hE habs
      (fun n hn => hM n (mem_filter.mp hn).1)
      (fun n hn => hL n (mem_filter.mp hn).1) ?_
    intro n hn m hm hne
    obtain ⟨hn, hnj⟩ := mem_filter.mp hn
    obtain ⟨hm, hmj⟩ := mem_filter.mp hm
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hp n hn m hm hlt (same n hn m (hnj.trans hmj.symm))
    · rw [inter_comm]
      exact hp m hm n hn hlt (same m hm n (hmj.trans hnj.symm))
  have h := sum_le_sum hb
  rw [sum_fiberwise_of_maps_to hf] at h
  simp only [sum_const, nsmul_eq_mul, T, card_range, Nat.cast_add, Nat.cast_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.floor_le (by positivity)) _) (by
      have := (mass_nonneg P).trans hU
      positivity))

/-- Entropy term in the short-difference estimate. -/
noncomputable def entropy (X h : ℝ) : ℝ := h * (1 + log (X / h))

/-- Monotonicity up to the ambient length, by the tangent bound for the logarithm. -/
theorem entropy_mono {X u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ X) :
    entropy X u ≤ entropy X v := by
  have hv0 := hu.trans_le huv
  have hx := hv0.trans_le hv
  have hlog : log (X / u) = log (X / v) + log (v / u) := by
    rw [log_div hx.ne' hu.ne', log_div hx.ne' hv0.ne', log_div hv0.ne' hu.ne']
    ring
  have hlin := (le_div_iff₀ hu).mp
    (show log (v / u) + 1 ≤ v / u by linarith [log_le_sub_one_of_pos (div_pos hv0 hu)])
  have hmono := mul_le_mul_of_nonneg_right huv
    (log_nonneg ((one_le_div hv0).mpr hv))
  rw [entropy, entropy, hlog]
  linarith only [hlin, hmono]

/-- Width of a counting block when the loss scale is X/R. -/
noncomputable def width (X K R : ℝ) : ℝ := X / (K * R ^ 2 * (1 + log R))

/-- Each block fits inside the dyadic interval length. -/
theorem width_bounds {X K R : ℝ} (hX : 0 < X) (hK : 1 ≤ K) (hR : 1 ≤ R) :
    0 < width X K R ∧ width X K R ≤ X := by
  have hlog := log_nonneg hR
  have hdiv : 1 ≤ K * R^2 * (1 + log R) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hR)) (by linarith)
  exact ⟨div_pos hX (by linarith), div_le_self hX.le hdiv⟩

/-- The logarithmic factor in the choice of width cancels the one in entropy. -/
theorem width_entropy {X K R : ℝ} (hX : 0 < X) (hK : 1 ≤ K) (hR : 1 ≤ R) :
    entropy X (width X K R) ≤ X * (3 + log K) / (K * R^2) := by
  have hK0 : 0 < K := by linarith
  have hR0 : 0 < R := by linarith
  have hlr := log_nonneg hR
  have hj : 0 < 1 + log R := by positivity
  have hlog : 1 + log (X / width X K R) ≤ (3 + log K) * (1 + log R) := by
    rw [width, div_div_eq_mul_div, mul_div_cancel_left₀ _ hX.ne',
      log_mul (by positivity) hj.ne', log_mul hK0.ne' (by positivity), log_pow]
    push_cast
    nlinarith only [log_le_sub_one_of_pos hj, mul_nonneg (log_nonneg hK) hlr]
  refine (mul_le_mul_of_nonneg_left hlog (width_bounds hX hK hR).1.le).trans_eq ?_
  rw [width]
  field_simp

/-- An explicit fixed choice of the width parameter. -/
noncomputable def shrink (A C D : ℝ) : ℝ := (1 + 12 * A * C * D^2)^2

/-- This choice absorbs the coefficient of the quadratic overlap term. -/
theorem shrink_bounds {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (D : ℝ) :
    1 ≤ shrink A C D ∧ 4 * A * C * D^2 * (3 + log (shrink A C D)) ≤ shrink A C D := by
  let t := 4 * A * C * D^2
  have ht : 0 ≤ t := by unfold t; positivity
  have he : shrink A C D = (1 + 3*t)^2 := by unfold shrink t; ring
  rw [he, log_pow]
  change 1 ≤ _ ∧ t * _ ≤ _
  have hb := log_le_sub_one_of_pos (show 0 < 1 + 3*t by positivity)
  push_cast
  exact ⟨one_le_pow₀ (by linarith), by nlinarith only [mul_le_mul_of_nonneg_left hb ht, ht, sq_nonneg t]⟩

/-- Absorb both the short-interval term and the delay-dependent remainder. -/
theorem absorb {X K A C D R : ℝ}
    (hX : 0 < X) (hK : 0 < K) (hA : 0 < A) (hC : 0 < C) (hD : 0 < D) (hR : 0 < R)
    (hcoeff : 4 * A * C * D^2 * (3 + log K) ≤ K)
    (hrem : 4 * A * C * D^2 * R^2 * log X^2 ≤ X) :
    2 * (A * X) * (C * (X * (3 + log K) / (K * R^2) + log X^2)) ≤ (X / (D * R))^2 := by
  have h1 : 4 * A * C * D^2 * R^2 * (X * (3 + log K) / (K * R^2)) ≤ X := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ X * R^2 by positivity) using 1 <;> ring
  calc
    _ = X / (2 * D^2 * R^2) *
        (4*A*C*D^2*R^2 * (X * (3 + log K) / (K * R^2)) + 4*A*C*D^2*R^2 * log X^2) := by
          field_simp
          ring
    _ ≤ X / (2 * D^2 * R^2) * (X + X) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 hrem) (by positivity)
    _ = _ := by field_simp; ring

/-- The cubic tail with its single logarithmic factor, assuming the local
weight and pairwise short-difference bounds. Here R is X divided by the loss
threshold. Neither a cardinality bound nor a distribution theorem is assumed. -/
theorem count_tail {X : ℕ} {I : Finset ℕ} (hI : I ⊆ Ico X (2*X))
    (P : Finset ℕ) (M : ℕ → Finset ℕ) {A C D R : ℝ}
    (hX : 0 < (X : ℝ)) (hA : 0 < A) (hC : 0 < C) (hD : 0 < D) (hR : 1 ≤ R)
    (hrem : 4 * A * C * D^2 * R^2 * log X^2 ≤ X)
    (hU : mass P ≤ A * X) (hM : ∀ n ∈ I, M n ⊆ P)
    (hL : ∀ n ∈ I, X / (D * R) ≤ mass (M n))
    (hp : ∀ n ∈ I, ∀ m ∈ I, n < m →
      mass (M n ∩ M m) ≤ C * (entropy X ((m : ℝ) - n) + log X^2)) :
    (I.card : ℝ) ≤ (4 * A * D * shrink A C D) * R^3 * (1 + log R) := by
  let K := shrink A C D
  obtain ⟨hK, hcoeff⟩ := shrink_bounds hA hC D
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hR0 : 0 < R := by linarith
  have hlr := log_nonneg hR
  obtain ⟨hpos, hle⟩ := width_bounds hX hK hR
  have hklog : 0 ≤ log K := log_nonneg hK
  have h := dyadic_count hI P M hU (habs := absorb hX hK0 hA hC hD hR0 hcoeff hrem) (by positivity) hpos hM hL
    (fun n hn m hm hlt hh => (hp n hn m hm hlt).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left
        ((entropy_mono (sub_pos.mpr (by exact_mod_cast hlt)) hh.le hle).trans
          (width_entropy hX hK hR)) _) hC.le))
  have hdiv : (X : ℝ) / width X K R = K * R^2 * (1 + log R) := by
    rw [width]
    field_simp
  have hbig : 1 ≤ K * R^2 * (1 + log R) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hR)) (by linarith)
  refine le_of_mul_le_mul_right ?_ (div_pos hX (mul_pos hD hR0))
  calc
    _ ≤ _ := h
    _ ≤ (2 * (K * R^2 * (1 + log R))) * (2 * (A * X)) := by
      rw [hdiv]
      exact mul_le_mul_of_nonneg_right (by linarith only [hbig]) (by positivity)
    _ = _ := by
      change _ = 4 * A * D * K * R^3 * (1 + log R) * (X / (D * R))
      field_simp
      norm_num

end OddZeta.SingleRow

#lint+ docBlameThm

