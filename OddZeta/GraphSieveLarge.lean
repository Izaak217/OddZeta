module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveBox
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.GraphSieveLarge · v0.3.1

Large primes in the existence sieve. A nonzero line determinant has
few prime divisors. A zero determinant costs a hyperplane by a second
translation. No assertion about the graph discrepancy is needed here.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]
    {b : ι → ℤ} {A : κ → ι → ℤ} {e : ι × ι} {j k : κ} {L K : ℕ}
    {T : Finset (κ → ℕ)}

/-- Extra exclusions of a specified row coordinate consume at most
one translated slice per excluded value. -/
theorem exclusions (hT : T ⊆ box κ L) {i : ι} (ha : A j i ≠ 0)
    {Z : Finset ℤ} (hz : ∀ t ∈ T, row b A t i ∈ Z) :
    T.card * L ≤ Z.card * (2*L)^Fintype.card κ := by
  let f : (κ → ℕ) × ℕ → ℤ × (κ → ℕ) := fun x => (row b A x.1 i,push x.1 j x.2)
  have hf : (T ×ˢ range L).card ≤ (Z ×ˢ box κ (2*L)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨t,c⟩ hx
      obtain ⟨ht,hc⟩ := mem_product.mp hx
      rw [two_mul]
      exact mem_product.mpr ⟨hz t ht,push_mem (hT ht) j (mem_range.mp hc)⟩
    · rintro ⟨t,c⟩ _ ⟨u,d⟩ _ he
      have he' : row b A t i = row b A u i := congrArg Prod.fst he
      have ht : push t j c = push u j d := congrArg Prod.snd he
      have h := congrArg (fun a => row b A a i) ht
      simp only [row_push, he'] at h
      have hd : c = d := by exact_mod_cast mul_left_cancel₀ ha (add_left_cancel h)
      subst d
      rw [push_injective j c ht]
  simpa only [card_product,card_range,card_box] using hf

/-- The zero locus of a nonconstant determinant costs a single slice
of the parameter box. -/
theorem zero_determinant (hT : T ⊆ box κ L) (hm : det (A j) (A k) e ≠ 0)
    (hz : ∀ t ∈ T, det (A j) (row b A t) e = 0) :
    T.card * L ≤ (2*L)^Fintype.card κ := by
  let f : (κ → ℕ) × ℕ → κ → ℕ := fun x => push x.1 k x.2
  have hf : (T ×ˢ range L).card ≤ (box κ (2*L)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨t,c⟩ hx
      obtain ⟨ht,hc⟩ := mem_product.mp hx
      rw [two_mul]
      exact push_mem (hT ht) k (mem_range.mp hc)
    · rintro ⟨t,c⟩ hx ⟨u,d⟩ hy he
      change push t k c = push u k d at he
      have h := congrArg (fun a => det (A j) (row b A a) e) he
      simp only [det_push,hz t (mem_product.mp hx).1,hz u (mem_product.mp hy).1,zero_add] at h
      have hd : c = d := by exact_mod_cast mul_left_cancel₀ hm h
      subst d
      rw [push_injective k c he]
  simpa only [card_product,card_range,card_box] using hf

/-- A large prime obstruction with the specified usable pair of directions. -/
def obstruction (z : ι → ℤ) (A : κ → ι → ℤ) (e : ι × ι) (j k : κ) (L : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ L < p ∧ (¬ (p:ℤ) ∣ det (A j) (A k) e) ∧ fails z e p

/-- Each translated parameter has at most K origins, even if the obstructing
prime varies. The determinant is constant along this translation. -/
theorem nonzero_determinant (hT : T ⊆ box κ L)
    (hh : ∀ t ∈ T, obstruction (row b A t) A e j k L)
    (hn : ∀ t ∈ T, det (A j) (row b A t) e ≠ 0)
    (hd : ∀ t ∈ T, (det (A j) (row b A t) e).natAbs.primeFactors.card ≤ K) :
    T.card * L ≤ K * (2*L)^Fintype.card κ := by
  classical
  let f : (κ → ℕ) × ℕ → κ → ℕ := fun x => push x.1 j x.2
  have hf : ∀ x ∈ T ×ˢ range L, f x ∈ box κ (2*L) := by
    rintro ⟨t,c⟩ hx
    obtain ⟨ht,hc⟩ := mem_product.mp hx
    rw [two_mul]
    exact push_mem (hT ht) j (mem_range.mp hc)
  suffices (T ×ˢ range L).card ≤ K * (box κ (2*L)).card by
    simpa only [card_product,card_range,card_box] using this
  apply card_le_mul_card_image_of_maps_to hf K
  intro a _
  let U := (T ×ˢ range L).filter fun x => f x = a
  by_cases hU : U.Nonempty
  · obtain ⟨⟨t₀,c₀⟩,h₀⟩ := hU
    obtain ⟨h₀',he₀⟩ := mem_filter.mp h₀
    have hb : (det (A j) (row b A a) e).natAbs.primeFactors.card ≤ K := by
      change push t₀ j c₀ = a at he₀
      rw [← he₀,det_push_self]
      exact hd t₀ (mem_product.mp h₀').1
    choose! p hp hL hm hbad using hh
    refine le_trans (card_le_card_of_injOn (fun x : (κ → ℕ) × ℕ => p x.1) ?_ ?_) hb
    · rintro ⟨t,c⟩ hx
      obtain ⟨hx',he⟩ := mem_filter.mp hx
      have ht : t ∈ T := (mem_product.mp hx').1
      change push t j c = a at he
      rw [← he,det_push_self]
      exact (hp t ht).mem_primeFactors (Int.natCast_dvd.mp ((hbad t ht).dvd (A j)))
        (Int.natAbs_ne_zero.mpr (hn t ht))
    · rintro ⟨t,c⟩ hx ⟨u,d⟩ hy he
      obtain ⟨hx',ht'⟩ := mem_filter.mp hx
      obtain ⟨hy',hu'⟩ := mem_filter.mp hy
      obtain ⟨ht,hc⟩ := mem_product.mp hx'
      obtain ⟨hu,hd'⟩ := mem_product.mp hy'
      have huv : push t j c = push u j d := ht'.trans hu'.symm
      change p t = p u at he
      have hb' : fails (row b A u) e (p t) := he.symm ▸ hbad u hu
      have hcd : c = d := shift_coord (hp t ht) (det_not_dvd_swap (hm t ht))
        ((mem_range.mp hc).trans (hL t ht)) ((mem_range.mp hd').trans (hL t ht))
        (hbad t ht) hb' (congrArg (fun x => det (A k) (row b A x) e) huv)
      subst d
      rw [push_injective j c huv]
  · change U.card ≤ K
    rw [not_nonempty_iff_eq_empty.mp hU,card_empty]
    exact Nat.zero_le _

/-- Combined large-prime bound for a single pair of usable directions. -/
theorem large_pair (hT : T ⊆ box κ L)
    (hh : ∀ t ∈ T, obstruction (row b A t) A e j k L)
    (hd : ∀ t ∈ T, (det (A j) (row b A t) e).natAbs.primeFactors.card ≤ K) :
    T.card * L ≤ (K+1) * (2*L)^Fintype.card κ := by
  by_cases hne : T.Nonempty
  · obtain ⟨t,ht⟩ := hne
    obtain ⟨_,_,_,hm,_⟩ := hh t ht
    have hm' : det (A j) (A k) e ≠ 0 := fun he => hm (he ▸ dvd_zero _)
    let R := fun t => det (A j) (row b A t) e = 0
    have h₀ := zero_determinant (b := b) ((filter_subset R T).trans hT) hm'
      (fun _ h => (mem_filter.mp h).2)
    have h₁ := nonzero_determinant ((filter_subset (fun t => ¬ R t) T).trans hT)
      (fun u hu => hh u (mem_filter.mp hu).1) (fun _ hu => (mem_filter.mp hu).2)
      (fun u hu => hd u (mem_filter.mp hu).1)
    rw [← card_filter_add_card_filter_not (s := T) R,add_mul,add_mul,one_mul,add_comm]
    exact Nat.add_le_add h₁ h₀
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,zero_mul]
    exact Nat.zero_le _

/-- Distinct-prime factors are controlled by size, including the zero case. -/
theorem factor_budget {n K : ℕ} (h : n < 2^K) : n.primeFactors.card ≤ K := by
  by_cases hn : n = 0
  · simp [hn]
  have hs : 2^n.primeFactors.card ≤ n := by
    refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
    rw [← prod_const]
    exact prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  by_contra! hlt
  exact h.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hlt.le).trans hs)

/-- A common polynomial bound on the coefficients and the rows supplies
the required factor budget for every determinant. -/
theorem determinant_budget {w z : ι → ℤ} {H : ℕ}
    (hw : ∀ i, (w i).natAbs ≤ H) (hz : ∀ i, (z i).natAbs ≤ H)
    (h : 2*H^2 < 2^K) (e : ι × ι) :
    (det w z e).natAbs.primeFactors.card ≤ K := by
  apply factor_budget
  refine lt_of_le_of_lt ?_ h
  unfold det
  rw [sub_eq_add_neg,two_mul,sq]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (hw _) (hz _)) (Nat.mul_le_mul (hw _) (hz _))

omit [DecidableEq κ] in
/-- Divisibility of all generator minors implies the same divisibility
for every integer combination against a fixed row. -/
theorem dvd_linear {w z : ι → ℤ} {p : ℕ}
    (hd : ∀ j, (p:ℤ) ∣ det w (A j) e)
    (hz : ∃ c : κ → ℤ, ∀ i, ∑ j, c j * A j i = z i) :
    (p:ℤ) ∣ det w z e := by
  obtain ⟨c,hc⟩ := hz
  have he : det w z e = ∑ j, c j * det w (A j) e := by
    unfold det
    rw [← hc,← hc,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact dvd_sum fun j _ => dvd_mul_of_dvd_right (hd j) _

omit [DecidableEq κ] in
/-- If the directions generate a rectangular sublattice, each pair of
coordinates has a nonzero minor at every prime outside its two scales.
A single basis simultaneously usable for all primes is unnecessary. -/
theorem rank_pair [DecidableEq ι] {d : ι → ℤ} {p : ℕ}
    (hs : ∀ i, ∃ c : κ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then d i else 0)
    (he : e.1 ≠ e.2) (hp : ¬ (p:ℤ) ∣ d e.1 * d e.2) :
    ∃ j k, ¬ (p:ℤ) ∣ det (A j) (A k) e := by
  by_contra! h
  let z := fun i l => if l = i then d i else 0
  have h₁ (j : κ) : (p:ℤ) ∣ det (A j) (z e.2) e := dvd_linear (h j) (hs e.2)
  have h₂ (j : κ) : (p:ℤ) ∣ det (z e.2) (A j) e := by
    rw [det_swap,dvd_neg]
    exact h₁ j
  have h₃ : (p:ℤ) ∣ det (z e.2) (z e.1) e := dvd_linear h₂ (hs e.1)
  rw [det_swap,dvd_neg] at h₃
  exact hp (by simpa [det,z,he,he.symm] using h₃)

end OddZeta.GraphSieve
end

#lint+ docBlameThm
