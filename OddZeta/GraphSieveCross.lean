module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveTreeBase
public import OddZeta.GraphSieveCrossBase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveCross · v0.3.1

On the first crossing of L, the unused primes exceed L/q.
Stride q preserves the active pattern, including every failed edge.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
    {G : Finset (ι × ι)} {P Q : Finset Nat.Primes} {T : Finset (ι → ℤ)}
    {A : ξ → ι → ℤ} {d : ι → ℕ} {L K : ℕ}

/-- The enlarged set for the strided average can itself be bounded
by the exact product of local proportions, with one more enlargement. -/
theorem back_pattern
    (hs : ∀ i, ∃ c : ξ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0)
    (hd : ∀ p ∈ Q, ∀ i, ¬ p.val ∣ d i) (hq : modulus Q ≤ L) :
    ((events G Q (back T A L)).card:ℝ) ≤ prob G Q * (back T A (2*L)).card :=
  pattern_upper hs hd (fun _ hx _ ht => back_twice hq hx ht)

omit [Fintype ι] [DecidableEq ξ] in
/-- A fresh prime outside the prescribed scales still sees rank two
when every direction is multiplied by q. -/
theorem stride_rank
    (hs : ∀ i, ∃ c : ξ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0)
    {p : Nat.Primes} {q : ℕ} (hd : ∀ i, ¬ p.val ∣ d i) (hq : ¬ p.val ∣ q)
    {e : ι × ι} (he : e.1 ≠ e.2) :
    ∃ j k, ¬ (p.val:ℤ) ∣ det (fun i => A j i * (q:ℤ)) (fun i => A k i * (q:ℤ)) e := by
  let B := fun j i => A j i * (q:ℤ)
  have hB (i) : ∃ c : ξ → ℤ, ∀ l, ∑ j, c j * B j l =
      if l = i then (↑(d i*q):ℤ) else 0 := by
    obtain ⟨c,hc⟩ := hs i
    refine ⟨c,fun l => ?_⟩
    simp only [B,← mul_assoc,← sum_mul,hc,Nat.cast_mul,ite_mul,zero_mul]
  have ht (i) : ¬ p.val ∣ d i*q := fun h => (p.2.dvd_mul.mp h).elim (hd i) hq
  apply rank_pair (A := B) (d := fun i => (↑(d i*q):ℤ)) hB he
  rw [← Nat.cast_mul,Int.natCast_dvd,Int.natAbs_natCast,p.2.dvd_mul]
  exact not_or.mpr ⟨ht _,ht _⟩

/-- The cost of a crossing depends on the number of directions, the
number of edges, and the determinant prime-factor budget. -/
def tailCost (g s K : ℕ) : ℕ := g*s^2*(K+1)*2^s

/-- First crossing of the truncation level. On the rows already
failing at Q, use every qth shift, with q the product over Q. -/
theorem crossing
    (hs : ∀ i, ∃ c : ξ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0)
    (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (hd : ∀ p ∈ P ∪ Q, ∀ i, ¬ p.val ∣ d i)
    (hdis : Disjoint P Q) (hq : modulus Q ≤ L)
    (hstop : ∀ p ∈ P, L < p.val*modulus Q)
    (hK : ∀ x ∈ back T A L, ∀ t ∈ box ξ L, ∀ e ∈ G, ∀ j,
      (det (fun i => A j i * (modulus Q:ℤ)) (row x A t) e).natAbs.primeFactors.card ≤ K) :
    ((cross G P Q T).card:ℝ) * (L:ℝ) ≤ prob G Q * (back T A (2*L)).card *
      (tailCost G.card (Fintype.card ξ) K:ℝ) * (2 * modulus Q) := by
  classical
  let q := modulus Q
  let N := L / q
  let B := fun j i => A j i * (q:ℤ)
  let W := events G Q (back T A L)
  have hq' : 0 < q := modulus_pos Q
  have hN : 0 < N := Nat.div_pos hq hq'
  have hm : ∀ z ∈ cross G P Q T, ∀ t ∈ box ξ N, z - shift B t ∈ W := by
    intro z hz t ht
    obtain ⟨hz',hm'⟩ := mem_events.mp (mem_cross.mp hz).1
    rw [show shift B t = _ from shift_stride A q t]
    refine mem_events.mpr ⟨mem_back.mpr ⟨z,hz',_,stride_mem hq' ht,rfl⟩,
      events_move hm' ?_⟩
    intro l
    rw [Pi.sub_apply,sub_right_comm,sub_self,zero_sub,dvd_neg]
    exact shift_dvd A q t l
  have hb : ∀ z ∈ cross G P Q T, ∃ e ∈ G, ∃ j k, obstruction z B e j k N := by
    intro z hz
    obtain ⟨p,hp,e,he,hf⟩ := (mem_cross.mp hz).2
    have hu : ¬ p.val ∣ q := mt dvd_modulus.mp (Finset.disjoint_left.mp hdis hp)
    obtain ⟨j,k,hjk⟩ := stride_rank hs (hd p (mem_union_left _ hp)) hu (hG e he)
    have ht : N < p.val := (Nat.div_lt_iff_lt_mul hq').mpr (hstop p hp)
    exact ⟨e,he,j,k,p.val,p.2,ht,hjk,hf⟩
  have hc : (cross G P Q T).card * N ≤ W.card * tailCost G.card (Fintype.card ξ) K := by
    refine averaged_tail (K := K) hN hm hb ?_
    intro x hx t ht e he j
    have hr : row x B t = row x A (fun j => q*t j) :=
      congrArg (fun z => x + z) (shift_stride A q t)
    rw [hr]
    exact hK x (mem_events.mp hx).1 _ (stride_mem hq' ht) e he j
  have hL : L ≤ N*(2*q) := by
    have h₀ : L < (N+1)*q := (Nat.div_lt_iff_lt_mul hq').mp (Nat.lt_succ_self N)
    nlinarith [Nat.mul_le_mul_right q hN]
  have hW : (W.card:ℝ) ≤ prob G Q * (back T A (2*L)).card :=
    back_pattern hs (fun p hp => hd p (mem_union_right _ hp)) hq
  calc
    _ ≤ (W.card:ℝ) * (tailCost G.card (Fintype.card ξ) K:ℝ) * (2 * modulus Q) := by
      exact_mod_cast ((Nat.mul_le_mul_left (cross G P Q T).card hL).trans
        (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hc))
    _ ≤ _ := by gcongr

end OddZeta.GraphSieve
end

#lint+ docBlameThm
