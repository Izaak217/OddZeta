module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveDensity
public import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSievePatternBase · v0.3.1

Patterns of bad primes and double counting for arbitrary translates.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι ξ : Type}

variable {G : Finset (ι × ι)} {Q : Finset Nat.Primes} {p : Nat.Primes}
    {T H : Finset (ι → ℤ)} {A : ξ → ι → ℤ} {d : ι → ℕ}

/-- The squarefree modulus attached to a finite prime pattern. -/
def modulus (Q : Finset Nat.Primes) : ℕ := ∏ p ∈ Q, p.val

/-- The empty pattern has unit modulus. -/
@[simp] theorem modulus_empty : modulus ∅ = 1 := prod_empty

/-- Appending a new prime multiplies the modulus. -/
theorem modulus_insert (hp : p ∉ Q) : modulus (insert p Q) = p.val * modulus Q :=
  prod_insert hp

/-- Each modulus is positive. -/
theorem modulus_pos (Q : Finset Nat.Primes) : 0 < modulus Q :=
  prod_pos fun p _ => p.2.pos

/-- Every prescribed prime divides the modulus, and no other prime does. -/
theorem dvd_modulus : p.val ∣ modulus Q ↔ p ∈ Q := by
  constructor
  · intro h
    obtain ⟨r,hr,hpr⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp p.2) (fun p : Nat.Primes => p.val)).mp h
    exact (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 r.2).mp hpr) : p = r).symm ▸ hr
  · exact fun h => dvd_prod_of_mem _ h

/-- Rows failing at every prime of the prescribed pattern. -/
def events (G : Finset (ι × ι)) (Q : Finset Nat.Primes) (T : Finset (ι → ℤ)) :
    Finset (ι → ℤ) := by
  classical
  exact T.filter fun z => ∀ p ∈ Q, marked G p z

/-- Unfold a prescribed pattern on a finite row set. -/
theorem mem_events {z : ι → ℤ} : z ∈ events G Q T ↔ z ∈ T ∧ ∀ p ∈ Q, marked G p z := by
  classical
  exact mem_filter

/-- No restriction arises at an empty pattern. -/
@[simp] theorem events_empty : events G ∅ T = T := by
  ext z
  simp [mem_events]

/-- Adding one prime amounts to filtering by that failure. -/
theorem events_insert [DecidablePred (marked G p)] :
    events G (insert p Q) T = (events G Q T).filter (marked G p) := by
  ext z
  simp only [mem_events,mem_filter,forall_mem_insert]
  tauto

/-- A coordinatewise multiple of the modulus preserves the pattern. -/
theorem events_move {x y : ι → ℤ} (h : ∀ p ∈ Q, marked G p x)
    (hm : ∀ l, (modulus Q:ℤ) ∣ y l - x l) : ∀ p ∈ Q, marked G p y := by
  intro p hp
  obtain ⟨e,he,h₁,h₂⟩ := h p hp
  have ht : (p.val:ℤ) ∣ (modulus Q:ℤ) := by exact_mod_cast (dvd_modulus.mpr hp)
  exact ⟨e,he,(dvd_sub_left h₁).mp (ht.trans (hm _)),(dvd_sub_left h₂).mp (ht.trans (hm _))⟩


section Averaging

variable {κ : Type} [Fintype κ] [Nonempty κ] {F : κ → ι → ℤ}
    {P : (ι → ℤ) → Prop} [DecidablePred P] {b : ℝ}

omit [Nonempty κ] in
/-- Total number of successful translations of a finite row set. -/
theorem pair_count (h : ∀ z, (∑ t, if P (z + F t) then (1:ℝ) else 0) =
      b * Fintype.card κ) (T : Finset (ι → ℤ)) :
    ((((T ×ˢ univ).filter (fun z : (ι → ℤ) × κ => P (z.1 + F z.2))).card:ℝ)) =
      T.card * (b*Fintype.card κ) := by
  calc
    _ = ∑ z ∈ T ×ˢ univ, if P (z.1 + F z.2) then (1:ℝ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ = _ := by rw [sum_product]; simp only [h,sum_const,nsmul_eq_mul]

/-- An outer set gives an upper bound by averaging translations. -/
theorem translated_upper (h : ∀ z, (∑ t, if P (z + F t) then (1:ℝ) else 0) =
      b * Fintype.card κ) (hm : ∀ z ∈ T, ∀ t, z - F t ∈ H) :
    ((T.filter P).card:ℝ) ≤ b * H.card := by
  classical
  have hc : ((T.filter P) ×ˢ (univ : Finset κ)).card ≤
      ((H ×ˢ univ).filter (fun z : (ι → ℤ) × κ => P (z.1 + F z.2))).card := by
    refine card_le_card_of_injOn (fun y => (y.1 - F y.2,y.2)) ?_ ?_
    · rintro ⟨z,t⟩ hz
      obtain ⟨hz',hp⟩ := mem_filter.mp (mem_product.mp hz).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm z hz' t,mem_univ _⟩,by simpa using hp⟩
    · rintro ⟨z,t⟩ _ ⟨y,s⟩ _ he
      have he' : t = s := congrArg Prod.snd he
      subst s
      exact Prod.ext (sub_left_inj.mp (congrArg Prod.fst he)) rfl
  have hr := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [pair_count h,card_product,card_univ,Nat.cast_mul,← mul_assoc,mul_comm _ b] at hr
  exact le_of_mul_le_mul_right hr (by positivity)

/-- An inner set gives a lower bound by averaging translations. -/
theorem translated_lower (h : ∀ z, (∑ t, if P (z + F t) then (1:ℝ) else 0) =
      b * Fintype.card κ) (hm : ∀ z ∈ H, ∀ t, z + F t ∈ T) :
    b * H.card ≤ ((T.filter P).card:ℝ) := by
  classical
  have hc : ((H ×ˢ univ).filter (fun z : (ι → ℤ) × κ => P (z.1 + F z.2))).card ≤
      ((T.filter P) ×ˢ (univ : Finset κ)).card := by
    refine card_le_card_of_injOn (fun y => (y.1 + F y.2,y.2)) ?_ ?_
    · rintro ⟨z,t⟩ hz
      obtain ⟨hz',hp⟩ := mem_filter.mp hz
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hm z (mem_product.mp hz').1 t,hp⟩,mem_univ _⟩
    · rintro ⟨z,t⟩ _ ⟨y,s⟩ _ he
      have he' : t = s := congrArg Prod.snd he
      subst s
      exact Prod.ext (add_right_cancel (congrArg Prod.fst he)) rfl
  have hr := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [pair_count h,card_product,card_univ,Nat.cast_mul,← mul_assoc,mul_comm _ b] at hr
  exact le_of_mul_le_mul_right hr (by positivity)

end Averaging

end OddZeta.GraphSieve
end

#lint+ docBlameThm
