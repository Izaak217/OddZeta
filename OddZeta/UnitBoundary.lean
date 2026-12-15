module

import Batteries.Tactic.Lint
public import OddZeta.UnitAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.UnitBoundary · v0.3.1

For a pattern of modulus q the discrepancy of one step of length q
retains the full density of the pattern. This uses nested translates only.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve.Units

open Finset Filter
open scoped Topology

variable {α R : Type} [AddCommGroup R] {U H : Finset α} {φ : α → R} {v : R}

/-- Two equally large subsets of one enlargement agree up to the number
of added points against any test between zero and one. -/
theorem translated (h : U ⊆ H) (τ : α → α) (hin : Function.Injective τ)
    (hin' : ∀ x ∈ U, τ x ∈ H) (hv : ∀ x ∈ U, φ (τ x) = φ x + v) :
    Stable U φ v ((H.card:ℝ)-U.card) := by
  classical
  intro f hf
  let Y := U.image τ
  have ha : Y ⊆ H := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hin' x hx
  have hb : ∑ x ∈ U, f (φ x+v) = ∑ y ∈ Y, f (φ y) := by
    rw [show Y = U.image τ from rfl, sum_image hin.injOn]
    exact sum_congr rfl fun x hx => congrArg f (hv x hx).symm
  have hc (Z : Finset α) (hz : Z ⊆ H) (hh : Z.card = U.card) :
      0 ≤ (∑ x ∈ H, f (φ x)) - ∑ x ∈ Z, f (φ x) ∧
      (∑ x ∈ H, f (φ x)) - ∑ x ∈ Z, f (φ x) ≤ (H.card:ℝ)-U.card := by
    rw [← sum_sdiff_eq_sub hz]
    refine ⟨sum_nonneg fun _ _ => (hf _).1, ?_⟩
    have hs := sum_le_sum (s := H \ Z) (fun x _ => (hf (φ x)).2)
    rw [sum_const, nsmul_eq_mul, mul_one,card_sdiff_of_subset hz,
        Nat.cast_sub (card_le_card hz),hh] at hs
    exact hs
  have ht := hc U h rfl
  have hu := hc Y ha (card_image_of_injective _ hin)
  rw [hb, abs_le]
  constructor <;> linarith

variable {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
    {G : Finset (ι × ι)} {T : Finset (ι → ℤ)} {Q : Finset Nat.Primes}
    {A : ξ → ι → ℤ} {d : ι → ℕ} {L K : ℕ} {V : ℝ}

/-- The expanded bad-pattern set has at most three normalised boundary units
more than the original set. The constant is uniform in the pattern. -/
theorem expanded (hb : LatticeBounds G T A d L K V)
    (hd : ∀ p ∈ Q, ∀ i, ¬ p.val ∣ d i) (hq : modulus Q ≤ L) :
    (((events G Q (back T A (modulus Q+1))).card:ℝ) - (events G Q T).card) * L ≤
      3 * prob G Q * V * modulus Q := by
  let q := modulus Q
  have qp : 0 < q := modulus_pos Q
  have hp := prob_nonneg G Q
  have hV := (Nat.cast_nonneg _).trans hb.border.size
  have hu : ((events G Q (back T A (q+1))).card:ℝ) ≤ prob G Q * (back T A (2*q)).card := by
    refine pattern_upper hb.span hd ?_
    intro x hx t ht
    obtain ⟨z,hz,s,hs,rfl⟩ := mem_back.mp hx
    refine mem_back.mpr ⟨z,hz,s+t,?_,?_⟩
    · rw [mem_box,two_mul]
      intro j
      have hh : s j < q+1 := mem_box.mp hs j
      have ht' : t j < q := mem_box.mp ht j
      rw [Pi.add_apply]
      omega
    · rw [shift_add,sub_add_eq_sub_sub]
  have hu' := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) L)
  change (((events G Q (back T A (q+1))).card:ℝ) - (events G Q T).card) * L ≤
    3 * prob G Q * V * q
  by_cases hk : 2*q ≤ L
  · have h0 := pattern_gap (G := G) hb.span hd hq hb.border
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L), ← abs_mul] at h0
    have h1 := (abs_le.mp h0).1
    have h2 := mul_le_mul_of_nonneg_left (hb.border.add (2*q) (by omega) hk) hp
    push_cast at h2
    unfold q at h2 hu' ⊢
    linarith only [h1,h2,hu']
  · have hs : back T A (2*q) ⊆ back T A (2*L) := by
      intro x hx
      obtain ⟨z,hz,t,ht,rfl⟩ := mem_back.mp hx
      exact mem_back.mpr ⟨z,hz,t,mem_box.mpr (fun j =>
        (mem_box.mp ht j).trans_le (Nat.mul_le_mul_left _ hq)),rfl⟩
    have he := hu.trans (mul_le_mul_of_nonneg_left
       ((Nat.cast_le.mpr (card_le_card hs)).trans hb.border.outer) hp)
    have hh : (L:ℝ) ≤ 3*q := by exact_mod_cast (by omega : L ≤ 3*q)
    refine (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg L)).trans ?_
    exact (mul_le_mul he hh (Nat.cast_nonneg L) (mul_nonneg hp hV)).trans_eq (by ring)

/-- Quantitative translation invariance for a pattern, valid for every
test on the finite group. -/
theorem stable_step {ψ : (ι → ℤ) → R}
    (hb : LatticeBounds G T A d L K V) (hd : ∀ p ∈ Q, ∀ i, ¬ p.val ∣ d i)
    (hq : modulus Q ≤ L) (j : ξ) (hv : ∀ x ∈ T, ψ (x - (modulus Q) • A j) = ψ x + v) :
    Stable (events G Q T) ψ v (3 * prob G Q * V * modulus Q / L) := by
  let q := modulus Q
  have hp : (0:ℝ) < L := Nat.cast_pos.mpr ((modulus_pos Q).trans_le hq)
  have hsm : events G Q T ⊆ events G Q (back T A (q+1)) := by
    intro z hz
    obtain ⟨ht,hm⟩ := mem_events.mp hz
    exact mem_events.mpr ⟨mem_back.mpr ⟨z,ht,0,by simp [mem_box],by simp⟩,hm⟩
  have hadd (x) (hx : x ∈ events G Q T) : x - q • A j ∈ events G Q (back T A (q+1)) := by
    obtain ⟨ht,hm⟩ := mem_events.mp hx
    refine mem_events.mpr ⟨mem_back.mpr ⟨x,ht,fun i => if i=j then q else 0,?_,?_⟩,
      events_move hm ?_⟩
    · exact mem_box.mpr fun i => by split <;> omega
    · congr 1
      ext i
      simp [shift,mul_ite,mul_comm]
    · intro i
      simp [Pi.sub_apply, q]
  have hs := translated hsm (fun x => x - q • A j) (fun _ _ he => sub_left_inj.mp he) hadd
    (fun x hx => hv x (mem_events.mp hx).1)
  exact fun f hf => (hs f hf).trans ((le_div_iff₀ hp).mpr (expanded hb hd hq))

end OddZeta.GraphSieve.Units
end

#lint+ docBlameThm
