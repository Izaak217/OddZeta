module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveDensity
public import OddZeta.GraphSievePrime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveCrossBase · v0.3.1

The parameter-box large-prime bound also applies to arbitrary row sets.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι ξ : Type} {G : Finset (ι × ι)} {T H : Finset (ι → ℤ)}
    {A : ξ → ι → ℤ} {N K : ℕ} [Fintype ξ] [DecidableEq ξ]

omit [DecidableEq ξ] in
/-- An index of translation and its new base determine the original row. -/
theorem row_back (z : ι → ℤ) (A : ξ → ι → ℤ) (t : ξ → ℕ) :
    row (z - shift A t) A t = z := by
  ext i
  simp only [row,Pi.sub_apply,shift,sub_add_cancel]

/-- Remove a large-prime obstruction on row space by averaging the
finite parameter-box bound. This keeps any congruences imposed on all
the bases in H. -/
theorem averaged_tail (hN : 0 < N)
    (hm : ∀ z ∈ T, ∀ t ∈ box ξ N, z - shift A t ∈ H)
    (hb : ∀ z ∈ T, ∃ e ∈ G, ∃ j k, obstruction z A e j k N)
    (hd : ∀ x ∈ H, ∀ t ∈ box ξ N, ∀ e ∈ G, ∀ j,
      (det (A j) (row x A t) e).natAbs.primeFactors.card ≤ K) :
    T.card * N ≤ H.card * (G.card * (Fintype.card ξ)^2 * (K+1) * 2^Fintype.card ξ) := by
  classical
  let F := fun x => (G ×ˢ (univ ×ˢ univ)).biUnion (largeSet x A N)
  have h : (T ×ˢ box ξ N).card ≤ (H.sigma F).card := by
    let f : ((ι → ℤ) × (ξ → ℕ)) → (Σ _ : ι → ℤ, ξ → ℕ) :=
      fun y => ⟨y.1 - shift A y.2,y.2⟩
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨z,t⟩ hz
      obtain ⟨hz',ht⟩ := mem_product.mp hz
      obtain ⟨e,he,j,k,hk⟩ := hb z hz'
      refine mem_sigma.mpr ⟨hm z hz' t ht,mem_biUnion.mpr ⟨(e,j,k),mem_product.mpr
        ⟨he,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,mem_filter.mpr ⟨ht,?_⟩⟩⟩
      simpa only [f,row_back] using hk
    · rintro ⟨z,t⟩ _ ⟨x,s⟩ _ hf
      have ht : t = s := congrArg (fun y : (Σ _ : ι → ℤ, ξ → ℕ) => y.2) hf
      subst s
      have hz : z - shift A t = x - shift A t := congrArg Sigma.fst hf
      exact Prod.ext (sub_left_inj.mp hz) rfl
  rw [card_product,card_box,card_sigma] at h
  have h' := Nat.mul_le_mul_right N h
  rw [sum_mul] at h'
  have hF : ∀ x ∈ H, (F x).card * N ≤
      G.card * (Fintype.card ξ)^2 * (K+1) * (2*N)^Fintype.card ξ :=
    fun x hx => large_bound (hd x hx)
  have ht := h'.trans (sum_le_sum hF)
  rw [sum_const,smul_eq_mul,mul_pow] at ht
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hN (Fintype.card ξ))
  exact le_trans (le_of_eq (by ring)) (le_trans ht (le_of_eq (by ring)))

/-- The union of all backward translates of a finite set. -/
def back (T : Finset (ι → ℤ)) (A : ξ → ι → ℤ) (L : ℕ) : Finset (ι → ℤ) := by
  classical
  exact (T ×ˢ box ξ L).image fun y => y.1 - shift A y.2

/-- Characterization of the outer set. -/
theorem mem_back {L : ℕ} {x : ι → ℤ} :
    x ∈ back T A L ↔ ∃ z ∈ T, ∃ t ∈ box ξ L, z - shift A t = x := by
  classical
  simp [back]
  constructor
  · rintro ⟨z,t,⟨hz,ht⟩,he⟩
    exact ⟨z,hz,t,ht,he⟩
  · rintro ⟨z,hz,t,ht,he⟩
    exact ⟨z,t,⟨hz,ht⟩,he⟩

/-- Rows with every forward translate retained. -/
def core (T : Finset (ι → ℤ)) (A : ξ → ι → ℤ) (L : ℕ) : Finset (ι → ℤ) := by
  classical
  exact T.filter fun x => ∀ t ∈ box ξ L, x + shift A t ∈ T

/-- Characterization of the inner set. -/
theorem mem_core {L : ℕ} {x : ι → ℤ} :
    x ∈ core T A L ↔ x ∈ T ∧ ∀ t ∈ box ξ L, x + shift A t ∈ T := by
  classical
  exact mem_filter

omit [DecidableEq ξ] in
/-- Multiplying each direction by q amounts to taking every qth parameter. -/
theorem shift_stride (A : ξ → ι → ℤ) (q : ℕ) (t : ξ → ℕ) :
    shift (fun j i => A j i * (q:ℤ)) t = shift A (fun j => q*t j) := by
  ext i
  simp [shift,mul_assoc]

/-- Reducing the side length compensates for the longer stride. -/
theorem stride_mem {q L : ℕ} {t : ξ → ℕ} (hq : 0 < q) (ht : t ∈ box ξ (L/q)) :
    (fun j => q*t j) ∈ box ξ L := by
  rw [mem_box]
  intro j
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (mem_box.mp ht j) hq)
    (Nat.mul_div_le L q)

/-- Composing two backward shifts adds their parameter lengths. -/
theorem back_twice {L q : ℕ} (hq : q ≤ L) {x : ι → ℤ} (hx : x ∈ back T A L)
    {t : ξ → ℕ} (ht : t ∈ box ξ q) : x - shift A t ∈ back T A (2*L) := by
  obtain ⟨z,hz,s,hs,rfl⟩ := mem_back.mp hx
  refine mem_back.mpr ⟨z,hz,s+t,?_,?_⟩
  · rw [mem_box,two_mul]
    exact fun j => Nat.add_lt_add (mem_box.mp hs j) ((mem_box.mp ht j).trans_le hq)
  · rw [shift_add,sub_add_eq_sub_sub]

end OddZeta.GraphSieve
end

#lint+ docBlameThm
