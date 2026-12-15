module

import Batteries.Tactic.Lint
public import OddZeta.SearchCutTiles
public import OddZeta.SearchQueryBlock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchDyadic · v0.3.1

The clipped dyadic algorithm, with an unconditional query count and eventual exactness.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Filter

namespace Queries

/-- The clipped endpoints give no larger bisection depths. -/
theorem cut_depth {X : ℕ} (hx : 0 < X) (z : ℕ × ℕ) :
    outer (cut X z) ≤ E X ∧ inner (cut X z) ≤ E X := by
  obtain ⟨h₁,h₂⟩ := log_depth hx z.1 z.2
  constructor
  · refine le_trans ?_ h₁
    apply Nat.clog_mono_right 2
    simp only [cut]
    omega
  · refine le_trans ?_ h₂
    apply Nat.clog_mono_right 2
    simp only [cut]
    omega

/-- Budget for a single clipped box. -/
theorem cut_budget {X : ℕ} (hx : 1 < X) (z : ℕ × ℕ) :
    (box (cut X z)).2 ≤ 23*(E X)^2 := by
  obtain ⟨ho,hi⟩ := cut_depth (by omega : 0 < X) z
  have h := Nat.add_le_add (Nat.mul_le_mul ho (Nat.add_le_add_right hi 4)) hi
  have he : 0 < E X := Nat.clog_pos (by decide) hx
  exact (box_spec _).2.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 11).trans
    (by nlinarith))

/-- Search only the retained, clipped tiles. Retain the index to charge
each tile exactly once, including failures. -/
def clipped (X : ℕ) : Finset (ℕ × ℕ) × ℕ :=
  let t := (retained X).image fun z => (z,box (cut X z))
  (t.biUnion (fun z => z.2.1), ∑ z ∈ t, z.2.2)

/-- At most twenty times the fourth power of the binary ceiling logarithm
in retained boxes. -/
theorem retained_card {X : ℕ} (hx : 1 < X) : (retained X).card ≤ 20*(E X)^4 :=
  (card_le_card (filter_subset _ _)).trans (indices_card hx)

/-- The count includes every failed decoding and both parity checks. -/
theorem clipped_budget {X : ℕ} (hx : 1 < X) : (clipped X).2 ≤ 460*(E X)^6 := by
  have hi : Set.InjOn (fun z => (z,box (cut X z))) (retained X : Set (ℕ × ℕ)) := by
    intro u _ v _ he
    exact congrArg Prod.fst he
  simp only [clipped, sum_image hi]
  refine (sum_le_sum (g := fun _ => 23*(E X)^2) (fun z _ => cut_budget hx z)).trans ?_
  rw [sum_const, smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (retained_card hx)).trans_eq (by ring)

/-- A clipped block at a dyadic scale has the stated polynomial query budget. -/
theorem clipped_dyadic {d : ℕ} (hd : 0 < d) : (clipped (2^d)).2 ≤ 460*d^6 := by
  have hx : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  simpa only [E, Nat.clog_pow 2 d (by decide)] using clipped_budget hx

/-- The instrumented output is exactly the local reconstruction union. -/
theorem clipped_mem {X n N : ℕ} (hx : 7 ≤ X) :
    (n,N) ∈ (clipped X).1 ↔ ∃ z ∈ retained X, (n,N) ∈ (cut X z).points := by
  have h : ∀ b : Box, (box b).1 = b.pointsMod := fun b => (box_spec b).1
  simp only [clipped, image_biUnion, h, mem_biUnion]
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  have hv := cut_valid hz
  have hr : X ≤ (cut X z).lo := by simp only [cut,tile,offset]; omega
  rw [Box.pointsMod_eq hv (hx.trans (hr.trans hv.2.1))]

/-- The clipped computational procedure agrees with the entire mathematical
list, with no box margin, good-prime list or analytic cutoff as an input. -/
theorem clipped_spec :
    ∀ᶠ X : ℕ in atTop, ∀ n N : ℕ, (n,N) ∈ (clipped X).1 ↔
      X ≤ n ∧ n < 2*X ∧ n ≤ N ∧ N < 3*n ∧ (qmin n N:ℚ) ≤ limit n N := by
  obtain ⟨δ,hδ,hm⟩ := eventual_blockMargin
  filter_upwards [eventually_ge_atTop (7:ℕ),hm,tiles_small hδ] with X hx ht hs
  have hx' : 0 < X := by omega
  intro n N
  rw [clipped_mem hx]
  constructor
  · rintro ⟨z,hz,ha⟩
    obtain ⟨⟨h,h₁,h₂⟩,hc⟩ :=
      (Box.admissible_iff _ _ _).mp (Box.points_sound (cut_valid hz) ha)
    obtain ⟨hl,hu,_⟩ := cut_bounds hx' h
    exact ⟨hl,hu,h₁,h₂,hc⟩
  · rintro ⟨hl,hu,h₁,h₂,hc⟩
    obtain ⟨z,hz,h⟩ := retained_cover hx' hl hu h₁ h₂
    have hv := cut_valid hz
    have ha := (Box.admissible_iff _ _ _).mpr ⟨⟨h,h₁,h₂⟩,hc⟩
    have hh := (Nat.cast_le.mpr (cut_span X z)).trans (hs z.1 z.2)
    exact ⟨z,hz,Box.points_complete hv (hx.trans (hl.trans h.2.1)) ha
      (ht _ hv hh n N hl hu ha)⟩

/-- Consequently the clipped and rectangular procedures eventually
agree, even though their prime sets on the last tiles can differ. -/
theorem clipped_eq : ∀ᶠ X : ℕ in atTop, (clipped X).1 = denominatorList X := by
  filter_upwards [clipped_spec,denominator_spec] with X hc hd
  ext ⟨n,N⟩
  exact (hc n N).trans (hd n N).symm

end Queries

end OddZeta.Search

#lint+ docBlameThm
