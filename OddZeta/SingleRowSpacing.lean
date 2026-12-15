module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowFixedPairs
public import OddZeta.SingleRowCube
/-! # OddZeta.SingleRowSpacing · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- Remove all short-gap left endpoints. The survivors have distinct
integer quotients by H, so there are at most ⌊p/H⌋+1 of them. -/
theorem spacing {S : Finset ℕ} {p H : ℕ} (hS : S ⊆ range p) (hH : 0<H)
    (hpairs : ∀ h, 0<h → h ≤ H → (gapPairs S h).card ≤ 7*h) :
    S.card ≤ p/H+1+7*H^2 := by
  let T := (Icc 1 H).biUnion (gapPairs S)
  have ht : T.card ≤ 7*H^2 := by
    refine card_biUnion_le.trans (le_trans (sum_le_sum (g:=fun _ => 7*H) ?_) ?_)
    · intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      exact (hpairs i h₁ h₂).trans (Nat.mul_le_mul_left 7 h₂)
    · rw [sum_const,Nat.card_Icc,smul_eq_mul,show H+1-1=H by omega]
      exact le_of_eq (by ring)
  have hT : T ⊆ S := by
    intro n hn
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hn
    exact (mem_filter.mp h).1
  have hsep {x y : ℕ} (hx : x ∈ S \ T) (hy : y ∈ S \ T)
      (hxy : x/H=y/H) (h : x<y) : False := by
    obtain ⟨hxs,hxt⟩ := mem_sdiff.mp hx
    have hd₁ := Nat.div_add_mod x H
    have hd₂ := Nat.div_add_mod y H
    rw [hxy] at hd₁
    have hm := Nat.mod_lt y hH
    apply hxt
    refine mem_biUnion.mpr ⟨y-x,mem_Icc.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨hxs,?_⟩⟩
    rw [Nat.add_sub_of_le h.le]
    exact (mem_sdiff.mp hy).1
  have hi : Set.InjOn (fun x : ℕ => x/H) (↑(S \ T : Finset ℕ) : Set ℕ) := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact (hsep hx hy he h).elim
    · exact h
    · exact (hsep hy hx he.symm h).elim
  have hcount : (S \ T).card ≤ p/H+1 := by
    rw [← card_image_iff.mpr hi]
    refine le_trans (card_le_card (t:=range (p/H+1)) ?_) (card_range _).le
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (hS (mem_sdiff.mp hy).1)).le))
  rw [← card_sdiff_add_card_eq_card hT]
  exact Nat.add_le_add hcount ht

/-- A linear gap bound up to the cube root yields the two-thirds
power estimate, with a uniform constant for small primes as well. -/
theorem spacing_cube {S : Finset ℕ} {p : ℕ} (hp : 0<p) (hS : S ⊆ range p)
    (hpairs : 13<p → ∀ h, 0<h → 2*h+1<p → (gapPairs S h).card ≤ 7*h) :
    (S.card:ℝ) ≤ 16*(cube p)^2 := by
  have hx : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hc := cube_one hx
  rcases le_or_gt p 13 with h | h
  · have ht : (S.card:ℝ) ≤ 13 := by exact_mod_cast
      ((card_le_card hS).trans ((card_range _).le.trans h))
    nlinarith
  let H := ⌊cube p⌋₊
  obtain ⟨hH,hl,hu,_⟩ := cube_floor hx
  have hi := cube_small h
  have hcard := spacing hS hH (fun i hi' hih => hpairs h i hi' (by omega))
  have hd : ((p/H:ℕ):ℝ)*H ≤ p := by exact_mod_cast Nat.div_mul_le_self p H
  have hq : ((p/H:ℕ):ℝ) ≤ 2*(cube p)^2 := by
    apply le_of_mul_le_mul_right _ (cube_pos (by positivity : (0:ℝ)<p))
    have hmul := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) (p/H))
    change cube p ≤ 2*H at hu
    nlinarith only [hmul,hd,cube_pow (by positivity : (0:ℝ) ≤ p)]
  have h1 : (S.card:ℝ) ≤ ((p/H:ℕ):ℝ)+1+7*(H:ℝ)^2 := by exact_mod_cast hcard
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
  nlinarith

/-- Uniform zero count on every admissible fixed-b slice. -/
theorem fixed_zeros {p b : ℕ} [hp : Fact p.Prime] (hb : b<p) :
    ((fixedZeros p b).card:ℝ) ≤ 16*(cube p)^2 := by
  refine spacing_cube hp.out.pos (filter_subset _ _) ?_
  intro _ h hh hs
  exact (fixed_pairs hb hh (by omega : 2*h<p)).trans (by omega)

end OddZeta.SingleRow

#lint+ docBlameThm

