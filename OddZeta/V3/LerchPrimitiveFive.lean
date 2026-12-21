module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveFiveMean
public import OddZeta.V3.LerchPrimitiveFiveBounds
public import OddZeta.V3.LerchPrimitiveOdd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Elimination of the split order-five logarithmic relation · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


/-- A weighted zero sum with only one large term cannot reach the
maximum when every other term is at most 13 percent of it. -/
theorem five_contradiction (f : ZMod 5 → ℂ) (j : ZMod 5) (hf : f j ≠ 0)
    (hs : (∑ k, fiveWeight k * f k) = 0)
    (hm : ∀ k, k ≠ j → ‖f k‖ ≤ ‖f j‖ * (13/100)) : False := by
  have hp := norm_pos_iff.mpr hf
  obtain ⟨ht,hw⟩ := five_weight_norm
  rw [← add_sum_erase _ _ (mem_univ j)] at hs ht
  have hle : (∑ k ∈ univ.erase j, ‖fiveWeight k‖) ≤ 7 := by linarith [hw j]
  have hz : ‖f j‖ ≤ 7 * (‖f j‖ * (13/100)) := by
    calc
      _ = 1 * ‖f j‖ := by rw [one_mul]
      _ ≤ ‖fiveWeight j‖ * ‖f j‖ := mul_le_mul_of_nonneg_right (hw j) hp.le
      _ = ‖∑ k ∈ univ.erase j, fiveWeight k * f k‖ := by
        rw [← norm_mul, eq_neg_of_add_eq_zero_left hs, norm_neg]
      _ ≤ ∑ k ∈ univ.erase j, ‖fiveWeight k * f k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ univ.erase j, ‖fiveWeight k‖ * (‖f j‖ * (13/100)) := by
        refine sum_le_sum fun k hk => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hm k (mem_erase.mp hk).1) (norm_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hle (by positivity)
  linarith

/-- The unique exceptional coordinate in each parity of the residue
group modulo ten. -/
theorem five_coordinates (h : ℕ) (v : ZMod 10) (he : h % 2 = v.val % 2)
    (hv : 5 ∣ v.val) :
    ∃ j : ZMod 5, ((h + 2 * 11 * j.val : ℕ) : ZMod 10) = v ∧
      ∀ k : ZMod 5, k ≠ j → ¬5 ∣ ((h + 2 * 11 * k.val : ℕ) : ZMod 10).val := by
  have ht : ∀ a v : ZMod 10, a.val % 2 = v.val % 2 → 5 ∣ v.val →
      ∃ j : ZMod 5, a + 2 * 11 * (j.val : ZMod 10) = v ∧
        ∀ k : ZMod 5, k ≠ j → ¬5 ∣ (a + 2 * 11 * (k.val : ZMod 10)).val := by
    decide +kernel
  have ha : (h : ZMod 10).val % 2 = v.val % 2 := by rw [val_natCast]; omega
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using ht h v ha hv

variable {Q : ℕ} [NeZero Q] {q : Nat.Primes} {I : Type} [Fintype I]
    {J : Finset Index} {x : I → Index} {c : I → ℂ}

/-- The possible split factor of norm eleven at the prime five leads
to no interior dependence, including in the presence of ordinary columns. -/
theorem Band.no_split (B : Band J q 11 5 Q x c) (C : Chart 11 10 Q)
    (S : C.Solution q) (hw : S.w = B.w) (hp : q.val = 5) : False := by
  obtain ⟨v,_,hm⟩ := exists_max_image univ (fun r => ‖S.V r‖) univ_nonempty
  have hmax (r) := hm r (mem_univ r)
  have hv : S.V v ≠ 0 := by
    intro hz
    apply B.nonzero
    rw [← hw]
    apply S.zero
    intro r
    have h := hmax r
    rw [hz, norm_zero] at h
    exact norm_le_zero_iff.mp h
  have hl := S.five_bound hp (norm_nonneg (S.V v)) hmax
  have hd : 5 ∣ v.val := by
    by_contra hn
    linarith [hl v hn, norm_pos_iff.mpr hv]
  obtain ⟨h,_,_,hpar,hseq⟩ := B.sequence C S hw v
  obtain ⟨j,hj,hk⟩ := five_coordinates h v hpar hd
  let f : ZMod 5 → ℂ := fun k => S.V ((h + 2 * 11 * k.val : ℕ) : ZMod 10)
  have he : f j = S.V v := by unfold f; rw [hj]
  apply five_contradiction f j (he.trans_ne hv)
  · have ht (k : ZMod 5) : f k = profile (2 * 11) x c h k.val := hseq k.val
    simp only [ht]
    exact five_profile_zero x c _ h B.divides
  · intro k hne
    rw [he]
    exact hl _ (hk k hne)

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
