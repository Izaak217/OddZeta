module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveBoundary
public import OddZeta.GraphSieveHeight
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveLattice · v0.3.1

The geometric sieve from face estimates and height bounds.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
    [Nonempty ξ] {D : ℕ} {P : ι → ℕ} {α : ι → ℝ}
    {T : Finset (Option ι → ℤ)} {A : ξ → Option ι → ℤ} {L q : ℕ}
    {r lo hi : Option ι → ℝ} {m : Option ι → ℕ} {C : ℝ}

/-- The number of oriented faces times the packing constant, with a
factor of two to absorb the smallest admissible strip width. -/
def faceCost (ι : Type) [Fintype ι] (C : ℝ) : ℝ :=
  (Fintype.card (Option ι × Bool):ℝ) * (2*C)

/-- All row counts required for the geometric sieve follow from the
packing estimate and a short generating family. -/
theorem Window.border (hw : Window T α D P m L r lo hi)
    (hs : Steps A α m L r) (hL : 0 < L) (hr : ∀ l, 0 < r l)
    (hC : 0 < C) (hp : Packing α D P r L C) :
    Border T A L (faceCost ι C * boxVolume D P r) := by
  classical
  have hv := boxVolume_nonneg D P hr
  have hcard : (1:ℝ) ≤ Fintype.card (Option ι × Bool) :=
    by exact_mod_cast Fintype.card_pos (α := Option ι × Bool)
  have hsubset (n : ℕ) (hn : 0 < n) : T ⊆ back T A n := by
    intro z hz
    exact mem_back.mpr ⟨z,hz,0,by simpa [mem_box] using fun _ : ξ => hn, by simp⟩
  have houter : ((back T A (2*L)).card:ℝ) ≤ faceCost ι C * boxVolume D P r := by
    have h := hp r lo hr (fun _ => le_rfl) (back T A (2*L))
      (fun _ hz => hw.back_div hs hz) (fun _ hz => hw.back_inside hs hL hr le_rfl hz)
    refine h.trans ?_
    calc
      _ ≤ 2*C*boxVolume D P r := by
        linarith only [mul_le_mul_of_nonneg_left
          (div_le_self hv (by exact_mod_cast hL : (1:ℝ) ≤ L)) hC.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hcard) hv
  refine ⟨(Nat.cast_le.mpr (card_le_card (hsubset _ (by positivity)))).trans houter,
    houter,?_,?_⟩
  · intro q hq hql
    rw [← Nat.cast_sub (card_le_card (hsubset _ hq)),← card_sdiff_of_subset (hsubset _ hq)]
    have hql' : q ≤ 2*L := by omega
    refine strip_card (hi := hi) (lo := lo) hC hL hq hql hr hp
      (fun _ hz => hw.back_div hs (mem_sdiff.mp hz).1)
      (fun _ hz => hw.back_inside hs hL hr hql' (mem_sdiff.mp hz).1) ?_
    intro z hz
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hz
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_back.mp hb
    have hm l : (m l:ℤ) ∣ (x - shift A t) l - x l := by
      rw [Pi.sub_apply,sub_right_comm,sub_self,zero_sub,dvd_neg]
      exact hs.divides t l
    have hh l : |linear α (x - shift A t) l - linear α x l| ≤ r l*q/L := by
      rw [linear_sub,sub_right_comm,sub_self,zero_sub,abs_neg]
      exact hs.bound hL ht l
    obtain ⟨l,c,_,he⟩ := hw.exits hL hr hq hx hn hm hh
    exact ⟨l,c,he⟩
  · intro q hq hql
    have hsub : core T A q ⊆ T := fun _ hz => (mem_core.mp hz).1
    rw [← Nat.cast_sub (card_le_card hsub),← card_sdiff_of_subset hsub]
    refine strip_card (hi := hi) (lo := lo) hC hL hq hql hr hp
      (fun _ hz => hw.div _ (mem_sdiff.mp hz).1) ?_ ?_
    · intro z hz l
      have h := hw.inside hL hr (mem_sdiff.mp hz).1 l
      linarith only [h,hr l]
    · intro x hx'
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx'
      have h' : ¬ ∀ t ∈ box ξ q, x + shift A t ∈ T :=
        fun ht => hn (mem_core.mpr ⟨hx,ht⟩)
      push Not at h'
      obtain ⟨t,ht,he⟩ := h'
      have hm l : (m l:ℤ) ∣ (x + shift A t) l - x l := by
        rw [Pi.add_apply,add_sub_cancel_left]
        exact hs.divides t l
      have hh l : |linear α (x+shift A t) l - linear α x l| ≤ r l*q/L := by
        rw [linear_add,add_sub_cancel_left]
        exact hs.bound hL ht l
      obtain ⟨l,c,h₁,_⟩ := hw.exits hL hr hq hx he hm hh
      exact ⟨l,c,h₁⟩

/-- Assembling the geometric sieve certificate with a deterministic
logarithmic prime-factor budget. -/
theorem Window.lattice {X : ℕ}
    (hw : Window T α D P m L r lo hi)
    (hs : Steps A α m L r) (hL : 0 < L) (hr : ∀ l, 0 < r l)
    (hC : 0 < C) (hp : Packing α D P r L C)
    (hspan : ∀ i, ∃ c : ξ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (m i:ℤ) else 0)
    (hx : 2*Fintype.card ξ + 1 ≤ X) (hL' : L ≤ X)
    (ha : ∀ j i, (A j i).natAbs ≤ X^2) (hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ X^2)
    (G : Finset (Option ι × Option ι)) :
    LatticeBounds G T A m L (budget (X^2:ℝ)) (faceCost ι C * boxVolume D P r) :=
  ⟨hspan,hw.border hs hL hr hC hp,fun q hq x hh t ht e _ j =>
    height_budget hx hL' ha hz q hq x hh t ht e j⟩

end OddZeta.GraphSieve
end

#lint+ docBlameThm
