module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieve
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.GraphSieveBox · v0.3.1

A finite sieve on an integral parameter box. Translating parameters
in two independent directions gives a uniform small-prime bound.
This argument needs a generating family, not a unimodular basis.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset

variable {ι κ : Type}

/-- A pair fails at p if both integer components vanish modulo p. -/
def fails (z : ι → ℤ) (e : ι × ι) (p : ℕ) : Prop :=
  (p:ℤ) ∣ z e.1 ∧ (p:ℤ) ∣ z e.2

/-- A failed pair forces every determinant at this edge to vanish mod p. -/
theorem fails.dvd {z : ι → ℤ} {e : ι × ι} {p : ℕ} (h : fails z e p) (w : ι → ℤ) :
    (p:ℤ) ∣ det w z e :=
  dvd_sub (dvd_mul_of_dvd_right h.2 _) (dvd_mul_of_dvd_right h.1 _)

/-- Swapping the two vectors changes only the sign. -/
theorem det_swap (x y : ι → ℤ) (e : ι × ι) : det x y e = -det y x e := by
  unfold det
  ring

/-- A nonzero determinant modulo p remains nonzero after swapping vectors. -/
theorem det_not_dvd_swap {x y : ι → ℤ} {e : ι × ι} {p : ℕ}
    (h : ¬ (p:ℤ) ∣ det x y e) : ¬ (p:ℤ) ∣ det y x e := by
  rwa [det_swap, dvd_neg]

/-- Distinct small shifts remain distinct after multiplication by a unit mod p. -/
theorem small_shift_eq {p c d : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (hc : c < p) (hd : d < p)
    (h : (p:ℤ) ∣ a * ((c:ℤ) - d)) : c = d := by
  rw [Int.natCast_dvd, Int.natAbs_mul, hp.dvd_mul] at h
  have he := Int.natCast_dvd.mpr (h.resolve_left (fun h => ha (Int.natCast_dvd.mpr h)))
  have ht : ((c:ℤ) - d).natAbs < (p:ℤ).natAbs := by omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he ht
  omega

variable [Fintype κ] [DecidableEq κ]

/-- Integer box with each coordinate in the half-open interval [0,L). -/
def box (κ : Type) [Fintype κ] [DecidableEq κ] (L : ℕ) : Finset (κ → ℕ) :=
  Fintype.piFinset fun _ => range L

/-- Membership in the parameter box. -/
theorem mem_box {L : ℕ} {t : κ → ℕ} : t ∈ box κ L ↔ ∀ j, t j < L := by
  simp only [box,Fintype.mem_piFinset,mem_range]

/-- Cardinality of the box, including the zero-dimensional case. -/
theorem card_box (κ : Type) [Fintype κ] [DecidableEq κ] (L : ℕ) :
    (box κ L).card = L ^ Fintype.card κ := by
  simp [box,Fintype.card_piFinset]

/-- The translated integer row, as an affine function of the parameters. -/
def row (b : ι → ℤ) (A : κ → ι → ℤ) (t : κ → ℕ) (i : ι) : ℤ :=
  b i + ∑ j, A j i * (t j:ℤ)

variable {b : ι → ℤ} {A : κ → ι → ℤ}
    {L p : ℕ} {e : ι × ι} {j k : κ}

/-- Increase one parameter by an integer amount. -/
def push (t : κ → ℕ) (j : κ) (c : ℕ) (l : κ) : ℕ := t l + if l = j then c else 0

omit [Fintype κ] in
/-- A fixed shift can be canceled. -/
theorem push_injective (j : κ) (c : ℕ) : Function.Injective (fun t => push t j c) := by
  intro t u he
  exact funext fun l => Nat.add_right_cancel (congrFun he l)

/-- A single push increases the side by at most its range. -/
theorem push_mem {t : κ → ℕ} {c M : ℕ} (ht : t ∈ box κ L) (j : κ) (hc : c < M) :
    push t j c ∈ box κ (L+M) := by
  apply mem_box.mpr
  intro l
  have := mem_box.mp ht l
  unfold push
  split <;> omega

/-- Evaluation after translating a single variable. -/
theorem row_push (b : ι → ℤ) (A : κ → ι → ℤ) (t : κ → ℕ) (j : κ) (c : ℕ) (i : ι) :
    row b A (push t j c) i = row b A t i + A j i * c := by
  simp only [row,push,Nat.cast_add,mul_add,sum_add_distrib,add_assoc]
  simp [mul_ite]

/-- The determinant is affine in a shifted parameter. -/
theorem det_push (b w : ι → ℤ) (A : κ → ι → ℤ) (t : κ → ℕ) (j : κ) (c : ℕ)
    (e : ι × ι) :
    det w (row b A (push t j c)) e =
      det w (row b A t) e + det w (A j) e * c := by
  unfold det
  rw [row_push,row_push]
  ring

/-- In its own direction the determinant is constant. -/
theorem det_push_self (b : ι → ℤ) (A : κ → ι → ℤ) (t : κ → ℕ) (j : κ) (c : ℕ)
    (e : ι × ι) :
    det (A j) (row b A (push t j c)) e = det (A j) (row b A t) e := by
  rw [det_push]
  rw [show det (A j) (A j) e = 0 by unfold det; ring, zero_mul, add_zero]

/-- One residue coordinate of two shifted failures is fixed by the other
direction. This form works for both one and two parameter shifts. -/
theorem shift_coord {t u : κ → ℕ} {c d : ℕ} {w : ι → ℤ} (hp : p.Prime)
    (hm : ¬ (p:ℤ) ∣ det w (A j) e) (hc : c < p) (hd : d < p)
    (ht : fails (row b A t) e p) (hu : fails (row b A u) e p)
    (he : det w (row b A (push t j c)) e = det w (row b A (push u j d)) e) :
    c = d := by
  rw [det_push,det_push] at he
  refine small_shift_eq hp hm hc hd ?_
  rw [show det w (A j) e * ((c:ℤ)-d) = det w (row b A u) e - det w (row b A t) e by
    rw [mul_sub]; linarith only [he]]
  exact dvd_sub (hu.dvd w) (ht.dvd w)

/-- Two shifts with a minor prime to p give an injection from p² copies
of the failure set into a box at most three times as wide. -/
theorem small_prime {T : Finset (κ → ℕ)} (hT : T ⊆ box κ L)
    (hp : p.Prime) (hL : p ≤ L) (hm : ¬ (p:ℤ) ∣ det (A j) (A k) e)
    (hb : ∀ t ∈ T, fails (row b A t) e p) :
    T.card * p^2 ≤ (3*L)^Fintype.card κ := by
  let f : (κ → ℕ) × ℕ × ℕ → κ → ℕ := fun x => push (push x.1 j x.2.1) k x.2.2
  have hf : (T ×ˢ (range p ×ˢ range p)).card ≤ (box κ (3*L)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨t,c,d⟩ hx
      obtain ⟨ht,hcd⟩ := mem_product.mp hx
      obtain ⟨hc,hd⟩ := mem_product.mp hcd
      have h₁ := push_mem (hT ht) j ((mem_range.mp hc).trans_le hL)
      rw [show 3*L = L+L+L by omega]
      exact push_mem h₁ k ((mem_range.mp hd).trans_le hL)
    · rintro ⟨t,c,d⟩ hx ⟨u,c',d'⟩ hy he
      obtain ⟨ht,hcd⟩ := mem_product.mp hx
      obtain ⟨hu,hcd'⟩ := mem_product.mp hy
      obtain ⟨hc,hd⟩ := mem_product.mp hcd
      obtain ⟨hc',hd'⟩ := mem_product.mp hcd'
      change push (push t j c) k d = push (push u j c') k d' at he
      have he₁ := congrArg (fun x => det (A j) (row b A x) e) he
      simp only [det_push, show det (A j) (A j) e = 0 by unfold det; ring,
        zero_mul, add_zero] at he₁
      have he₂ := congrArg (fun x => det (A k) (row b A x) e) he
      simp only [det_push_self] at he₂
      have hcc : c = c' := shift_coord hp (det_not_dvd_swap hm)
        (mem_range.mp hc) (mem_range.mp hc') (hb t ht) (hb u hu) he₂
      have hdd : d = d' := by
        apply shift_coord hp hm (mem_range.mp hd) (mem_range.mp hd') (hb t ht) (hb u hu)
        rw [det_push,det_push]
        exact he₁
      subst c' d'
      have htu := push_injective j c (push_injective k d he)
      rw [htu]
  simpa only [card_product,card_range,card_box,sq] using hf

end OddZeta.GraphSieve
end

#lint+ docBlameThm
