module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveLarge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.GraphSievePrime · v0.3.1

A finite avoidance theorem for edge coprimality. The small set of fixed
primes can be imposed on the seed. Every remaining bad prime needs a
usable two-column minor, which may depend on the prime and the edge.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset

/-- A finite initial set leaving arbitrarily little reciprocal-square mass. -/
theorem small_tail {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset Nat.Primes, ∀ P : Finset Nat.Primes, Disjoint P U →
      (∑ p ∈ P, 1/(p.val:ℝ)^2) ≤ η := by
  have h := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective
    Nat.Primes.coe_nat_injective
  obtain ⟨U,hU⟩ := summable_iff_vanishing_norm.mp h η hη
  refine ⟨U,fun P hp => ?_⟩
  have hu := hU P hp
  rw [Real.norm_eq_abs] at hu
  exact (le_abs_self _).trans hu.le

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]
    {b : ι → ℤ} {A : κ → ι → ℤ} {e : ι × ι} {G : Finset (ι × ι)}
    {L K : ℕ} {U : Finset Nat.Primes} {η : ℝ}

/-- The small-prime obstruction at one edge. -/
def smallSet (b : ι → ℤ) (A : κ → ι → ℤ) (L : ℕ) (U : Finset Nat.Primes)
    (e : ι × ι) : Finset (κ → ℕ) := by
  classical
  exact (box κ L).filter fun t => ∃ p : Nat.Primes, p ∉ U ∧ p.val ≤ L ∧
    fails (row b A t) e p.val ∧ ∃ j k, ¬ (p.val:ℤ) ∣ det (A j) (A k) e

/-- The total small-prime cost is bounded by the reciprocal-square tail
times the volume of the expanded box. -/
theorem small_bound (hU : ∀ P : Finset Nat.Primes, Disjoint P U →
      (∑ p ∈ P, 1/(p.val:ℝ)^2) ≤ η) :
    ((smallSet b A L U e).card:ℝ) ≤ η * ((3*L:ℕ):ℝ)^Fintype.card κ := by
  classical
  let T := smallSet b A L U e
  have hs : ∀ t ∈ T, ∃ p : Nat.Primes, p ∉ U ∧ p.val ≤ L ∧
      fails (row b A t) e p.val ∧ ∃ j k, ¬ (p.val:ℤ) ∣ det (A j) (A k) e :=
    fun _ ht => (mem_filter.mp ht).2
  choose! f hu hl hb hm using hs
  have hd : Disjoint (T.image f) U := by
    refine disjoint_left.mpr ?_
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact hu t ht
  have hx : T ⊆ box κ L := filter_subset _ _
  change (T.card:ℝ) ≤ _
  rw [card_eq_sum_card_image f T,Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hU _ hd) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨j,k,hjk⟩ := hm t ht
  have h := small_prime ((filter_subset (fun s => f s = f t) T).trans hx)
    (f t).2 (hl t ht) hjk (b := b) (fun s h => by
      obtain ⟨hs',he⟩ := mem_filter.mp h
      rw [← he]
      exact hb s hs')
  have hp' := (f t).2.pos
  rw [one_div, inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact_mod_cast h

/-- All primes larger than the side length are treated at once. -/
def largeSet (b : ι → ℤ) (A : κ → ι → ℤ) (L : ℕ)
    (v : (ι × ι) × κ × κ) : Finset (κ → ℕ) := by
  classical
  exact (box κ L).filter fun t => obstruction (row b A t) A v.1 v.2.1 v.2.2 L

/-- The entire large-prime tail costs a bounded number of slices for
each minor and each allowable determinant prime factor. -/
theorem large_bound (hd : ∀ t ∈ box κ L, ∀ e ∈ G, ∀ j,
    (det (A j) (row b A t) e).natAbs.primeFactors.card ≤ K) :
    ((G ×ˢ (univ ×ˢ univ)).biUnion (largeSet b A L)).card * L ≤
      G.card * (Fintype.card κ)^2 * (K+1) * (2*L)^Fintype.card κ := by
  classical
  let S := G ×ˢ ((univ : Finset κ) ×ˢ (univ : Finset κ))
  have hb : ∀ v ∈ S, (largeSet b A L v).card * L ≤ (K+1)*(2*L)^Fintype.card κ := by
    intro v hv
    have he : v.1 ∈ G := (mem_product.mp hv).1
    exact large_pair (b := b) (A := A) (e := v.1) (j := v.2.1) (k := v.2.2)
      (filter_subset _ _) (fun _ ht => (mem_filter.mp ht).2)
      (fun t ht => hd t (mem_filter.mp ht).1 _ he _)
  refine (Nat.mul_le_mul_right L (card_biUnion_le (s := S) (t := largeSet b A L))).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hb).trans_eq ?_
  rw [sum_const,smul_eq_mul]
  simp only [S,card_product,card_univ,sq]
  ring

/-- One parameter survives all primes, all edges and any given list of
exceptional values of the index. The proof allows the chosen minor to
depend on the obstructing prime as well as the edge. -/
theorem avoid (hL : 0 < L) {Z : Finset ℤ} {i : ι} {j : κ} (ha : A j i ≠ 0)
    (hU : ∀ P : Finset Nat.Primes, Disjoint P U → (∑ p ∈ P, 1/(p.val:ℝ)^2) ≤ η)
    (hη : (G.card:ℝ)*η*3^Fintype.card κ ≤ 1/4)
    (hsize : 4 * (G.card * (Fintype.card κ)^2 * (K+1) + Z.card) *
        2^Fintype.card κ ≤ L)
    (hd : ∀ t ∈ box κ L, ∀ e ∈ G, ∀ j,
      (det (A j) (row b A t) e).natAbs.primeFactors.card ≤ K)
    (hrank : ∀ t ∈ box κ L, ∀ e ∈ G, ∀ p : Nat.Primes, fails (row b A t) e p.val →
      p ∉ U ∧ ∃ j k, ¬ (p.val:ℤ) ∣ det (A j) (A k) e) :
    ∃ t ∈ box κ L, row b A t i ∉ Z ∧ ∀ e ∈ G,
      Nat.Coprime (row b A t e.1).natAbs (row b A t e.2).natAbs := by
  classical
  let r := Fintype.card κ
  let F := (box κ L).filter fun t => row b A t i ∈ Z
  let R := (G ×ˢ (univ ×ˢ univ)).biUnion (largeSet b A L)
  let T := G.biUnion (smallSet b A L U)
  have hb : F.card * L ≤ Z.card * (2*L)^r :=
    exclusions (filter_subset _ _) ha (fun _ h => (mem_filter.mp h).2)
  have hu : 4 * (R.card + F.card) ≤ L^r := by
    apply Nat.le_of_mul_le_mul_right _ hL
    rw [mul_assoc,add_mul]
    refine (Nat.mul_le_mul_left _ (Nat.add_le_add (large_bound hd) hb)).trans ?_
    calc
      _ = (4 * (G.card * r^2 * (K+1) + Z.card) * 2^r) * L^r := by
        change 4 * (G.card*r^2*(K+1)*(2*L)^r+Z.card*(2*L)^r) = _
        rw [mul_pow]
        ring
      _ ≤ _ := (Nat.mul_le_mul_right _ hsize).trans_eq (mul_comm _ _)
  have hv : 4 * T.card ≤ L^r := by
    have hh : (T.card:ℝ) ≤ 1/4 * (L:ℝ)^r := by
      have hu' : T.card ≤ ∑ e ∈ G, (smallSet b A L U e).card := card_biUnion_le
      have ht := Nat.cast_le (α := ℝ) |>.mpr hu'
      rw [Nat.cast_sum] at ht
      refine (ht.trans (sum_le_sum fun _ _ => small_bound hU)).trans ?_
      rw [sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
      exact (show (G.card:ℝ) * (η*(3^r*(L:ℝ)^r)) = G.card*η*3^r*(L:ℝ)^r by ring).le.trans
        (mul_le_mul_of_nonneg_right hη (by positivity))
    have h' : 4*(T.card:ℝ) ≤ (L:ℝ)^r := by linarith only [hh]
    exact_mod_cast h'
  have hlt : (R ∪ F ∪ T).card < (box κ L).card := by
    rw [card_box]
    have hp : 0 < L^r := pow_pos hL _
    have h₁ := card_union_le (R ∪ F) T
    have h₂ := card_union_le R F
    change _ < L^r
    omega
  obtain ⟨t,ht,hs⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t,ht,fun hz => hs (mem_union.mpr (Or.inl
    (mem_union.mpr (Or.inr (mem_filter.mpr ⟨ht,hz⟩))))),?_⟩
  intro e he
  by_contra hc
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hf : fails (row b A t) e p := ⟨Int.natCast_dvd.mpr h₁, Int.natCast_dvd.mpr h₂⟩
  obtain ⟨hu',j',k',hm⟩ := hrank t ht e he ⟨p,hp⟩ hf
  rcases le_or_gt p L with hh | hh
  · apply hs
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨e,he,
      mem_filter.mpr ⟨ht,⟨p,hp⟩,hu',hh,hf,j',k',hm⟩⟩))
  · apply hs
    have hR : t ∈ R := mem_biUnion.mpr ⟨(e,j',k'),mem_product.mpr
      ⟨he,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,
      mem_filter.mpr ⟨ht,p,hp,hh,hm,hf⟩⟩
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hR)))

end OddZeta.GraphSieve
end

#lint+ docBlameThm
