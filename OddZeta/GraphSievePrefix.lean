module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveGeometry
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSievePrefix · v0.3.1

Dyadic summation of homogeneous residue counts in real prefixes.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Filter
open scoped Topology

variable {ι : Type} {D : ℕ} {P : ι → ℕ} {h α : ι → ℝ} {S : Finset Nat.Primes}
    {a : ℝ}

/-- A real prefix of natural indices satisfying one residue condition. -/
def multiples (Y : ℝ) (D : ℕ) : Finset ℕ :=
  (range ⌈Y⌉₊).filter fun n => (n:ℤ) ≡ 0 [ZMOD D]

/-- Membership in the prefix. -/
theorem mem_multiples {Y : ℝ} {n : ℕ} :
    n ∈ multiples Y D ↔ (n:ℝ) < Y ∧ (n:ℤ) ≡ 0 [ZMOD D] := by
  simp [multiples,Nat.lt_ceil]

variable [Fintype ι]

/-- Index projections of integral rows in a homogeneous prefix. -/
def prefixRows (α : ι → ℝ) (Y : ℝ) (D : ℕ) (P : ι → ℕ) (h : ι → ℝ) : Finset ℕ := by
  classical
  exact (multiples Y D).filter fun n =>
    ∀ i, distZ (α i*n) < h i ∧ round (α i*n) ≡ 0 [ZMOD P i]

/-- Membership in the homogeneous prefix. -/
theorem mem_prefixRows {Y : ℝ} {n : ℕ} : n ∈ prefixRows α Y D P h ↔
    ((n:ℝ) < Y ∧ (n:ℤ) ≡ 0 [ZMOD D]) ∧ ∀ i, distZ (α i*n) < h i ∧
      round (α i*n) ≡ 0 [ZMOD P i] := by
  classical
  simp only [prefixRows,mem_filter,mem_multiples]

/-- Split a homogeneous prefix at its midpoint. -/
theorem prefix_half (α : ι → ℝ) (Y : ℝ) (D : ℕ) (P : ι → ℕ) (h : ι → ℝ) :
    (prefixRows α Y D P h).card =
      (prefixRows α (Y/2) D P h).card +
      residueCount (block (Y/2) D 0) (fun n i => α i*n) P 0 h := by
  classical
  let W := prefixRows α Y D P h
  have h₁ : prefixRows α (Y/2) D P h = W.filter (fun n : ℕ => (n:ℝ) < Y/2) := by
    ext n
    simp only [mem_filter,mem_prefixRows,W]
    constructor
    · rintro ⟨⟨hn,hd⟩,hi⟩
      exact ⟨⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) n],hd⟩,hi⟩,hn⟩
    · exact fun hn => ⟨⟨hn.2,hn.1.1.2⟩,hn.1.2⟩
  have h₂ : residueCount (block (Y/2) D 0) (fun n i => α i*n) P 0 h =
      (W.filter (fun n : ℕ => ¬ (n:ℝ) < Y/2)).card := by
    unfold residueCount
    congr 1
    ext n
    simp only [W,mem_filter,mem_block,Pi.zero_apply,mem_prefixRows,mul_div_cancel₀ _
      (by norm_num : (2:ℝ) ≠ 0),not_lt]
    tauto
  rw [h₁,h₂,card_filter_add_card_filter_not]

/-- The dyadic residue theorem yields a uniform homogeneous prefix
upper bound including index zero. -/
theorem prefix_bound (hr : ResidueDiscrepancy S (fun n i => α i*n)) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 ≤ Y →
      ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
      ∀ h : ι → ℝ, (∀ i, 0 < h i ∧ h i ≤ 1/2) →
      ((prefixRows α Y D P h).card:ℝ) ≤ Y/D * (∏ i, 2*h i/P i) + C * (1+Y^a) := by
  obtain ⟨B,hB,hb⟩ := hr a ha
  obtain ⟨M,hM⟩ := eventually_atTop.mp hb
  obtain ⟨N,hN⟩ := exists_nat_gt (max M (1:ℝ))
  have hnm := (le_max_left _ _).trans_lt hN
  have hn1 := (le_max_right _ _).trans_lt hN
  have hn0 : (0:ℝ) < N := by linarith
  have hp := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha
  have hs := sub_pos.mpr hp
  let C := 2*(N:ℝ) + B/(2^a-1)
  have hc : 0 < C := by unfold C; positivity
  have hc' : 2*(N:ℝ) ≤ C := le_add_of_nonneg_right (by positivity)
  have he : B ≤ C*(2^a-1) := (div_le_iff₀ hs).mp (le_add_of_nonneg_left (by positivity))
  refine ⟨C,hc,?_⟩
  intro Y hy D hD P hP h hh
  suffices ∀ k : ℕ, ∀ Z : ℝ, 0 ≤ Z → ⌈Z⌉₊ = k →
      ((prefixRows α Z D P h).card:ℝ) ≤ Z/D * (∏ i, 2*h i/P i) + C * (1+Z^a) from
    this _ Y hy rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Z hz hk
    rcases le_or_gt Z (2*N) with hl | hl
    · have hsize : (prefixRows α Z D P h).card ≤ 2*N := by
        refine (card_le_card ((filter_subset _ _).trans (filter_subset _ _))).trans ?_
        rw [card_range]
        exact Nat.ceil_le.mpr (by exact_mod_cast hl)
      have ht : 0 ≤ Z/D * (∏ i, 2*h i/P i) := mul_nonneg (by positivity)
        (prod_nonneg fun i _ => by have := (hh i).1; positivity)
      exact (show ((prefixRows α Z D P h).card:ℝ) ≤ 2*N by exact_mod_cast hsize).trans
        (hc'.trans ((le_mul_of_one_le_right hc.le (le_add_of_nonneg_right
          (Real.rpow_nonneg hz a))).trans (le_add_of_nonneg_left ht)))
    have hk' : ⌈Z/2⌉₊ < k := by
      rw [← hk]
      apply Nat.cast_lt (α := ℝ) |>.mp
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ Z/2)).trans_le
        (le_trans (by linarith) (Nat.le_ceil Z))
    have hlow := ih _ hk' (Z/2) (by positivity) rfl
    have hhigh := (abs_le.mp (hM (Z/2) (by linarith) D hD P hP 0 0 h hh)).2
    have he' := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (by positivity : 0 ≤ Z/2) a)
    have hp' : (2:ℝ)^a*(Z/2)^a = Z^a := by
      rw [← Real.mul_rpow (by norm_num) (by positivity),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [prefix_half,Nat.cast_add]
    rw [div_right_comm Z 2 (D:ℝ)] at hlow hhigh
    linarith only [hlow,hhigh,he',congrArg (fun x => C*x) hp']

end OddZeta.GraphSieve
end

#lint+ docBlameThm
