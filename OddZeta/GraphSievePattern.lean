module

import Batteries.Tactic.Lint
public import OddZeta.GraphSievePatternBase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSievePattern · v0.3.1

Averaging over one prime at a time yields the independent product.
The intermediate rows stay in the single squarefree parameter box.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι ξ : Type} {G : Finset (ι × ι)} {Q : Finset Nat.Primes} {p : Nat.Primes}
    {T H : Finset (ι → ℤ)} {A : ξ → ι → ℤ} {d : ι → ℕ}

variable [Fintype ξ]

/-- Zero shift fixes the base. -/
@[simp] theorem shift_zero (A : ξ → ι → ℤ) : shift A 0 = 0 := by
  ext i
  simp [shift]

/-- Multiplying an integral parameter by a modulus gives an admissible
translation for the already imposed primes. -/
theorem shift_dvd (A : ξ → ι → ℤ) (q : ℕ) (t : ξ → ℕ) (l : ι) :
    (q:ℤ) ∣ shift A (fun j => q*t j) l := by
  apply dvd_sum
  intro j _
  rw [Nat.cast_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Combining one fresh prime digit with a shorter residue parameter
stays inside the product box. -/
theorem digit_lt {q b c : ℕ} (hb : b < q) (hc : c < p.val) :
    b + q*c < p.val*q := by
  calc
    _ < q + q*c := Nat.add_lt_add_right hb _
    _ = (c+1)*q := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hc

variable [Fintype ι] [DecidableEq ι] [DecidableEq ξ]

/-- Product of the independent local proportions of a pattern. -/
def prob (G : Finset (ι × ι)) (Q : Finset Nat.Primes) : ℝ := ∏ p ∈ Q, delta G p

/-- Nonnegativity for the finite pattern probability. -/
theorem prob_nonneg (G : Finset (ι × ι)) (Q : Finset Nat.Primes) : 0 ≤ prob G Q :=
  prod_nonneg fun p _ => delta_nonneg G p

/-- Each new prime contributes exactly its local failure probability. -/
theorem prob_insert (hp : p ∉ Q) : prob G (insert p Q) = delta G p * prob G Q :=
  prod_insert hp

/-- An upper bound for the simultaneous failures at all primes of Q.
The outer set need only absorb the backward translates. -/
theorem pattern_upper
    (hs : ∀ i, ∃ c : ξ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0)
    (hd : ∀ p ∈ Q, ∀ i, ¬ p.val ∣ d i)
    (hm : ∀ z ∈ T, ∀ t ∈ box ξ (modulus Q), z - shift A t ∈ H) :
    ((events G Q T).card:ℝ) ≤ prob G Q * H.card := by
  classical
  induction Q using Finset.induction_on generalizing T H with
  | empty =>
    have ht : T ⊆ H := by
      intro z hz
      have h := hm z hz 0 (by simp [mem_box])
      simpa using h
    simpa [prob] using Nat.cast_le (α := ℝ) |>.mpr (card_le_card ht)
  | @insert p Q hp ih =>
    have : NeZero p.val := ⟨p.2.ne_zero⟩
    let q := modulus Q
    let v := fun (t : ξ → ZMod p.val) j => q * (t j).val
    let F := fun t => shift A (v t)
    let W := (T ×ˢ (univ : Finset (ξ → ZMod p.val))).image (fun y => y.1 - F y.2)
    have hu : ((events G Q W).card:ℝ) ≤ prob G Q * H.card := by
      apply ih (fun r hr => hd r (mem_insert_of_mem hr))
      intro z hz t ht
      obtain ⟨⟨x,s⟩,hxs,rfl⟩ := mem_image.mp hz
      have ht' : t + v s ∈ box ξ (modulus (insert p Q)) := by
        rw [modulus_insert hp,mem_box]
        exact fun j => digit_lt (mem_box.mp ht j) (s j).val_lt
      simpa only [shift_add,sub_add_eq_sub_sub,sub_right_comm,F] using
        hm x (mem_product.mp hxs).1 (t + v s) ht'
    rw [events_insert,prob_insert hp,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (delta_nonneg _ _))
    refine translated_upper (F := F)
      (fun z => prime_frequency hs (hd p (mem_insert_self _ _)) (mt dvd_modulus.mp hp) G z) ?_
    intro z hz t
    obtain ⟨hz',hm'⟩ := mem_events.mp hz
    refine mem_events.mpr ⟨mem_image.mpr ⟨(z,t),mem_product.mpr ⟨hz',mem_univ _⟩,rfl⟩,
      events_move hm' ?_⟩
    intro l
    simp only [Pi.sub_apply,sub_right_comm,sub_self,zero_sub,dvd_neg]
    exact shift_dvd A q (fun j => (t j).val) l

/-- A lower bound for the simultaneous failures. The inner set allows
all forward translates in the same product box. -/
theorem pattern_lower
    (hs : ∀ i, ∃ c : ξ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0)
    (hd : ∀ p ∈ Q, ∀ i, ¬ p.val ∣ d i)
    (hm : ∀ z ∈ H, ∀ t ∈ box ξ (modulus Q), z + shift A t ∈ T) :
    prob G Q * H.card ≤ ((events G Q T).card:ℝ) := by
  classical
  induction Q using Finset.induction_on generalizing T H with
  | empty =>
    have ht : H ⊆ T := by
      intro z hz
      have h := hm z hz 0 (by simp [mem_box])
      simpa using h
    simpa [prob] using Nat.cast_le (α := ℝ) |>.mpr (card_le_card ht)
  | @insert p Q hp ih =>
    have : NeZero p.val := ⟨p.2.ne_zero⟩
    let q := modulus Q
    let v := fun (t : ξ → ZMod p.val) j => q * (t j).val
    let F := fun t => shift A (v t)
    let W := (H ×ˢ box ξ q).image (fun y => y.1 + shift A y.2)
    have hu : prob G Q * H.card ≤ ((events G Q W).card:ℝ) := by
      apply ih (fun r hr => hd r (mem_insert_of_mem hr))
      exact fun z hz t ht => mem_image.mpr ⟨(z,t),mem_product.mpr ⟨hz,ht⟩,rfl⟩
    rw [events_insert,prob_insert hp,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left hu (delta_nonneg _ _)) ?_
    refine translated_lower (F := F)
      (fun z => prime_frequency hs (hd p (mem_insert_self _ _)) (mt dvd_modulus.mp hp) G z) ?_
    intro z hz s
    obtain ⟨hz',hm'⟩ := mem_events.mp hz
    refine mem_events.mpr ⟨?_,events_move hm' ?_⟩
    · obtain ⟨⟨x,t⟩,hxt,rfl⟩ := mem_image.mp hz'
      obtain ⟨hx,ht⟩ := mem_product.mp hxt
      have ht' : t + v s ∈ box ξ (modulus (insert p Q)) := by
        rw [modulus_insert hp,mem_box]
        exact fun j => digit_lt (mem_box.mp ht j) (s j).val_lt
      simpa only [shift_add,add_assoc,F] using hm x hx (t + v s) ht'
    · intro l
      rw [Pi.add_apply,add_sub_cancel_left]
      exact shift_dvd A q (fun j => (s j).val) l

end OddZeta.GraphSieve
end

#lint+ docBlameThm
