module

import Batteries.Tactic.Lint
public import OddZeta.RaysCoding
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysCount · v0.3.1

A covering gives two-sided lattice point counts by finite residue counting.
No regularity of boundary decisions is required between the two comparison boxes.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


namespace Mesh

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D L : ℕ} {P : ι → ℕ}
  {T : Finset (Option ι → ℤ)} {α : ι → ℝ} {r lo hi : Option ι → ℝ}

/-- Multiplicity of the formal mesh refinement. -/
theorem product_card (q : ℕ) (T : Finset (Option ι → ℤ)) :
    (((univ : Finset (Option ι → Fin q)) ×ˢ T).card:ℝ) =
      (q:ℝ)^Fintype.card (Option ι) * T.card := by
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin]
  push_cast
  rfl

/-- Every lattice row in the closed box contributes a full set of residues
to a slightly larger, refined box. -/
theorem outer (hc : Covers α D P L r) (hL : 0 < L) (hr : ∀ l, 0 < r l)
    (hd : ∀ l : Option ι, 0 < l.elim D P)
    (hlen : ∀ l, lo l ≤ hi l) (ht : ∀ z ∈ T, dividesRow D P z)
    (hbox : ∀ z ∈ T, ∀ l, lo l ≤ linear α z l ∧ linear α z l ≤ hi l) :
    (T.card:ℝ) ≤ ∏ l : Option ι, (hi l - lo l + 3*(r l/L))/(l.elim D P) := by
  let d := fun l : Option ι => l.elim D P
  obtain ⟨q,hq,hfine⟩ := fine d hr hL
  obtain ⟨v,hv,he⟩ := corrections hc q
  let a := fun l => (q:ℝ)*(lo l-r l/L)
  let b := fun l => (q:ℝ)*(hi l+r l/L)
  have hqp := Nat.cast_pos (α:=ℝ) |>.mpr hq
  have hp l := div_pos (hr l) (by positivity : (0:ℝ) < L)
  have hc' : ((univ : Finset (Option ι → Fin q)) ×ˢ T).card ≤
      (rows α d a b).card := by
    apply card_le_card_of_injOn (encode d v)
    · rintro ⟨t,x⟩ hx
      have hx' := (mem_product.mp hx).2
      refine (mem_rows hd).mpr ⟨encode_dvd hv (ht x hx') t,?_⟩
      intro l
      rw [encode_linear hq]
      have hh := abs_le.mp (he t l)
      obtain ⟨h₁,h₂⟩ := hbox x hx' l
      unfold a b d
      constructor <;> apply mul_le_mul_of_nonneg_left _ hqp.le <;> linarith only [hh,h₁,h₂]
    · rintro ⟨t,x⟩ hx ⟨s,y⟩ hy h
      exact encode_injective hd hq hv (ht x (mem_product.mp hx).2) (ht y (mem_product.mp hy).2) h
  have huu : ((rows α d a b).card:ℝ) ≤
      ∏ l, (q:ℝ)*((hi l-lo l+3*(r l/L))/d l) := by
    apply rows_upper hd
    · intro l
      exact mul_le_mul_of_nonneg_left (by linarith only [hp l,hlen l]) hqp.le
    · intro l
      have hdp : (0:ℝ) < d l := Nat.cast_pos.mpr (hd l)
      unfold a b
      rw [← mul_div_assoc,le_div_iff₀ hdp,add_mul,div_mul_cancel₀ _ hdp.ne']
      linarith only [hfine l]
  have hc'' := (Nat.cast_le (α:=ℝ) |>.mpr hc').trans huu
  rw [product_card,prod_mul_distrib,prod_const,card_univ] at hc''
  exact le_of_mul_le_mul_left hc'' (by positivity)


/-- Every residue of the strictly interior mesh decodes to a row in the
required set, providing the lower estimate without a nonemptiness assumption. -/
theorem inner (hc : Covers α D P L r) (hL : 0 < L) (hr : ∀ l, 0 < r l)
    (hd : ∀ l : Option ι, 0 < l.elim D P)
    (hlen : ∀ l, 5*(r l/L) ≤ hi l-lo l)
    (hbox : ∀ z, dividesRow D P z →
      (∀ l, lo l < linear α z l ∧ linear α z l < hi l) → z ∈ T) :
    (∏ l : Option ι, (hi l - lo l - 5*(r l/L))/(l.elim D P)) ≤ (T.card:ℝ) := by
  let d := fun l : Option ι => l.elim D P
  obtain ⟨q,hq,hfine⟩ := fine d hr hL
  obtain ⟨v,hv,he⟩ := corrections hc q
  let a := fun l => (q:ℝ)*(lo l+2*(r l/L))
  let b := fun l => (q:ℝ)*(hi l-2*(r l/L))
  have hqp := Nat.cast_pos (α:=ℝ) |>.mpr hq
  have hp l := div_pos (hr l) (by positivity : (0:ℝ) < L)
  have hsub : rows α d a b ⊆
      ((univ : Finset (Option ι → Fin q)) ×ˢ T).image (encode d v) := by
    intro y hy
    obtain ⟨hy',hb⟩ := (mem_rows hd).mp hy
    obtain ⟨t,x,hx,rfl⟩ := encode_onto hq hv hy'
    refine mem_image.mpr ⟨(t,x),mem_product.mpr ⟨mem_univ _,hbox x hx ?_⟩,rfl⟩
    intro l
    have ht := hb l
    rw [encode_linear hq] at ht
    unfold a b at ht
    rw [mul_le_mul_iff_right₀ hqp,mul_le_mul_iff_right₀ hqp] at ht
    have hh := abs_le.mp (he t l)
    constructor <;> linarith only [hh,ht,hp l]
  have hll : (∏ l, (q:ℝ)*((hi l-lo l-5*(r l/L))/d l)) ≤
      ((rows α d a b).card:ℝ) := by
    apply rows_lower hd
    · intro l
      exact mul_le_mul_of_nonneg_left (by linarith only [hp l,hlen l]) hqp.le
    · intro l
      exact mul_nonneg hqp.le (div_nonneg (sub_nonneg.mpr (hlen l)) (Nat.cast_nonneg _))
    · intro l
      have hdp : (0:ℝ) < d l := Nat.cast_pos.mpr (hd l)
      unfold a b
      rw [le_sub_iff_add_le,← mul_div_assoc,le_div_iff₀ hdp,add_mul,div_mul_cancel₀ _ hdp.ne']
      linarith only [hfine l]
  have hc' := hll.trans (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le))
  rw [product_card,prod_mul_distrib,prod_const,card_univ] at hc'
  exact le_of_mul_le_mul_left hc' (by positivity)

end Mesh

end OddZeta.GraphSieve
end

#lint+ docBlameThm
