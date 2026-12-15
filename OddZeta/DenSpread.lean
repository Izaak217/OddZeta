module

import Batteries.Tactic.Lint
public import OddZeta.Gap
import OddZeta.LogTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # OddZeta.DenSpread · v0.3.1

Finite incidence bounds and isolation of near-integral phases in Section 5.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Kernel.Den

open Filter Finset Topology

variable {ι κ : Type*}

/-- Weighted second moment of row incidences. The off-diagonal hypothesis
only concerns distinct rows. An incidence can be any number in [0,1]. -/
theorem missing_second_moment (I : Finset ι) (P : Finset κ) (w : κ → ℝ)
    (a : ι → κ → ℝ) {T : ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (ht : 0 ≤ T)
    (ha : ∀ i ∈ I, ∀ p ∈ P, a i p ∈ Set.Icc (0:ℝ) 1)
    (hov : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∑ p ∈ P, w p * a i p * a j p ≤ T) :
    (∑ i ∈ I, ∑ p ∈ P, w p * a i p)^2 ≤
      (∑ p ∈ P, w p) * ((∑ i ∈ I, ∑ p ∈ P, w p * a i p) + (I.card:ℝ)^2 * T) := by
  classical
  let m := fun p => ∑ i ∈ I, a i p
  let row := fun i => ∑ p ∈ P, w p * a i p
  have hsum : (∑ i ∈ I, row i) = ∑ p ∈ P, w p * m p := by
    simp only [row, m, mul_sum]
    rw [sum_comm]
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul P (r := fun p => w p * m p)
    (g := fun p => w p * m p ^ 2) hw
    (fun p hp => mul_nonneg (hw p hp) (sq_nonneg _)) (fun p _ => by apply le_of_eq; ring)
  rw [← hsum] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg hw))
  have hrow (i : ι) (hi : i ∈ I) :
      (∑ p ∈ P, w p * a i p * m p) ≤ row i + I.card * T := by
    calc
      _ = ∑ j ∈ I, ∑ p ∈ P, w p * a i p * a j p := by
        simp only [m, mul_sum]
        rw [sum_comm]
      _ ≤ ∑ j ∈ I, ((if i = j then row i else 0) + T) := by
        refine sum_le_sum fun j hj => ?_
        by_cases h : i = j
        · subst j
          rw [ite_eq_left rfl]
          refine le_add_of_le_of_nonneg (sum_le_sum fun p hp => ?_) ht
          exact mul_le_of_le_one_right (mul_nonneg (hw p hp) (ha i hi p hp).1) (ha i hi p hp).2
        · rw [ite_eq_right h, zero_add]
          exact hov i hi j hj h
      _ = _ := by simp [sum_add_distrib, hi]
  calc
    _ = ∑ i ∈ I, ∑ p ∈ P, w p * a i p * m p := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_mul, ← mul_sum, sq, ← mul_assoc]
    _ ≤ ∑ i ∈ I, (row i + I.card * T) := sum_le_sum hrow
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, sq, mul_assoc]

/-- The block bound in the counting step of Theorem 5.4. If every missing
weight is at least D and each distinct pair overlaps by at most T, the
threshold 2 M T ≤ D² gives at most 2 M / D rows, where M is total weight. -/
theorem missing_block_count (I : Finset ι) (P : Finset κ) (w : κ → ℝ)
    (a : ι → κ → ℝ) {T D : ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (ht : 0 ≤ T)
    (ha : ∀ i ∈ I, ∀ p ∈ P, a i p ∈ Set.Icc (0:ℝ) 1)
    (hov : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∑ p ∈ P, w p * a i p * a j p ≤ T)
    (hd : 0 < D) (hrow : ∀ i ∈ I, D ≤ ∑ p ∈ P, w p * a i p)
    (hsmall : 2 * (∑ p ∈ P, w p) * T ≤ D^2) :
    (I.card:ℝ) ≤ 2 * (∑ p ∈ P, w p) / D := by
  let W := ∑ i ∈ I, ∑ p ∈ P, w p * a i p
  let M := ∑ p ∈ P, w p
  have hm : 0 ≤ M := sum_nonneg hw
  have hfirst : (I.card:ℝ)*D ≤ W := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum hrow : (∑ _i ∈ I, D) ≤ W)
  have hk : 0 ≤ (I.card:ℝ)*D := by positivity
  have hcs : W^2 ≤ M * (W + (I.card:ℝ)^2*T) :=
    missing_second_moment I P w a hw ht ha hov
  have hs : 2*M*((I.card:ℝ)^2*T) ≤ W^2 := by
    calc
      _ = (I.card:ℝ)^2 * (2*M*T) := by ring
      _ ≤ (I.card:ℝ)^2 * D^2 := mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
      _ ≤ W^2 := by rw [← mul_pow]; gcongr
  apply (le_div_iff₀ hd).mpr
  refine hfirst.trans ?_
  by_contra! he
  have ht' : 2*M < W := he
  have hw' : 0 < W := by linarith
  nlinarith only [hcs, hs, mul_lt_mul_of_pos_right ht' hw']

/-- In every sufficiently late triple two phases stay uniformly away
from the integers. No quantitative irrationality measure is needed. -/
theorem two_clear_of_three {f : ℕ → ℝ} (h : AffineLimit f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ i j : ℕ,
      n ≤ i ∧ i < j ∧ j ≤ n + 2 ∧ δ ≤ distZ (f i) ∧ δ ≤ distZ (f j) := by
  obtain ⟨a,b,ha,he⟩ := h
  have hp (d : ℕ) (hd : 0 < d) : 0 < distZ (d*a) :=
    abs_pos.mpr (sub_ne_zero.mpr ((ha.natCast_mul hd.ne').ne_int _))
  let δ := min (distZ ((1:ℕ)*a)) (distZ ((2:ℕ)*a)) / 4
  have hδ : 0 < δ := div_pos (lt_min (hp 1 one_pos) (hp 2 (by decide))) (by norm_num)
  refine ⟨δ,hδ,?_⟩
  have near := he.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < δ by rwa [abs_zero]))
  obtain ⟨N,hN⟩ := eventually_atTop.mp near
  filter_upwards [eventually_ge_atTop N] with n hn
  have far (i d : ℕ) (hi : n ≤ i) (hd : d = 1 ∨ d = 2)
      (h₀ : ¬δ ≤ distZ (f i)) : δ ≤ distZ (f (i+d)) := by
    by_contra h₁
    have hb (k : ℕ) (hk : n ≤ k) (ht : ¬δ ≤ distZ (f k)) :
        |a*k + b - (round (f k) : ℤ)| < 2*δ := by
      rw [two_mul]
      refine (abs_sub_le _ (f k) _).trans_lt (add_lt_add ?_ (lt_of_not_ge ht))
      rw [abs_sub_comm]
      exact hN k (hn.trans hk)
    have hl : 4*δ ≤ distZ (d*a) := by
      unfold δ
      rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      rcases hd with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    apply (not_lt_of_ge hl)
    refine (distZ_le _ (round (f (i+d)) - round (f i))).trans_lt ?_
    rw [Int.cast_sub, show (d:ℝ)*a - ((round (f (i+d)) : ℝ) - (round (f i) : ℝ)) =
      (a*↑(i+d) + b - (round (f (i+d)) : ℤ)) -
      (a*i + b - (round (f i) : ℤ)) by push_cast; ring]
    refine (abs_sub _ _).trans_lt ?_
    linarith only [hb i hi h₀, hb (i+d) (by omega) h₁]
  by_cases h₀ : δ ≤ distZ (f n)
  · by_cases h₁ : δ ≤ distZ (f (n+1))
    · exact ⟨n,n+1,le_rfl,by omega,by omega,h₀,h₁⟩
    · exact ⟨n,n+2,le_rfl,by omega,le_rfl,h₀,far (n+1) 1 (by omega) (.inl rfl) h₁⟩
  · exact ⟨n+1,n+2,by omega,by omega,le_rfl,far n 1 le_rfl (.inl rfl) h₀,
      far n 2 le_rfl (.inr rfl) h₀⟩

/-- Both actual seventh-order grids have an irrational limiting slope. -/
theorem phase7_affine {e : ℕ} (he : e ≤ 1) : AffineLimit (phase7 e) := by
  have hi := (Asym.slope_transcendental LogTwo.transcendental (by decide : 0 < 4)).irrational
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · exact ⟨_,_,hi,affine_limit (phase_expansion (by decide : 0 < 4))⟩
  · have hi' : Irrational (Asym.kappa 4 / 16) := by
      simpa using hi.div_natCast (by decide : (16:ℕ) ≠ 0)
    exact ⟨_,_,hi',affine_limit translated_expansion⟩

/-- Two actual rows in a triple admit a common positive error threshold
in grid units, simultaneously for all integer corrections. -/
theorem three_grid_errors {e : ℕ} (he : e ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ i j : ℕ,
      n ≤ i ∧ i < j ∧ j ≤ n + 2 ∧
      ∀ k ∈ ({i,j} : Finset ℕ), ∀ m : ℤ,
        δ ≤ (gridSize k : ℝ) * |zetaReal 7 - (point k e m : ℝ)| := by
  obtain ⟨δ,hδ,h⟩ := two_clear_of_three (phase7_affine he)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h, eventually_gt_atTop (0:ℕ)] with n hs hn
  obtain ⟨i,j,hi,hij,hj,h₀,h₁⟩ := hs
  refine ⟨i,j,hi,hij,hj,?_⟩
  intro k hk m
  simp only [mem_insert,mem_singleton] at hk
  rw [← phase_distance (show 0 < k by omega)]
  refine le_trans ?_ (distZ_le _ _)
  rcases hk with rfl | rfl
  · exact h₀
  · exact h₁

/-- Summing the block bound over a dyadic interval. The overlap test is
needed only for distinct rows less than H apart. The number of blocks
is at most floor(X/H)+1, including any final incomplete block. -/
theorem missing_dyadic_count (I : Finset ℕ) (P : Finset κ) (w : κ → ℝ)
    (a : ℕ → κ → ℝ) {X H : ℕ} (hH : 0 < H) (hi : ∀ i ∈ I, X ≤ i ∧ i < 2*X)
    {T D : ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (ht : 0 ≤ T)
    (ha : ∀ i ∈ I, ∀ p ∈ P, a i p ∈ Set.Icc (0:ℝ) 1)
    (hov : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → i < j+H → j < i+H →
      ∑ p ∈ P, w p * a i p * a j p ≤ T)
    (hd : 0 < D) (hrow : ∀ i ∈ I, D ≤ ∑ p ∈ P, w p * a i p)
    (hsmall : 2 * (∑ p ∈ P, w p) * T ≤ D^2) :
    (I.card:ℝ) ≤ ((X/H+1:ℕ):ℝ) * (2 * (∑ p ∈ P, w p) / D) := by
  let f := fun i : ℕ => (i-X)/H
  have hm : Set.MapsTo f (I:Set ℕ) (range (X/H+1) : Set ℕ) := by
    intro i h
    have hix := hi i h
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i-X ≤ X)))
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  refine le_trans (sum_le_sum (g := fun _ => 2 * (∑ p ∈ P, w p) / D) ?_) ?_
  · intro b _
    refine missing_block_count _ P w a hw ht
      (fun i h => ha i (mem_filter.mp h).1) ?_ hd
      (fun i h => hrow i (mem_filter.mp h).1) hsmall
    intro i hi' j hj' hne
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hi'
    obtain ⟨h₂,h₃⟩ := mem_filter.mp hj'
    have ei := Nat.div_add_mod (i-X) H
    have ej := Nat.div_add_mod (j-X) H
    unfold f at h₁ h₃
    rw [h₁] at ei
    rw [h₃] at ej
    have hix := hi i h₀
    have hjx := hi j h₂
    have mi := Nat.mod_lt (i-X) hH
    have mj := Nat.mod_lt (j-X) hH
    exact hov i h₀ j h₂ hne (by omega) (by omega)
  · rw [sum_const, card_range, nsmul_eq_mul]

end OddZeta.Kernel.Den
end

#lint+ docBlameThm
