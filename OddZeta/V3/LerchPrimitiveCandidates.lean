module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitivePeriods
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Classification of every maximal antichain in a putative relation · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {p e a b : ℕ} {S : Finset ℕ} {n : ℕ → ℕ}

/-- All constraints before the short pair and multiple checks. -/
structure Candidates (p e : ℕ) (S : Finset ℕ) (n : ℕ → ℕ) : Prop where
  /-- The period is positive. -/
  pos : 0 < e
  /-- There is a maximal order. -/
  nonempty : S.Nonempty
  /-- Every maximal order is nontrivial. -/
  lower : ∀ m ∈ S, 3 ≤ m
  /-- Distinct maximal orders cannot divide each other. -/
  maximal : ∀ a ∈ S, ∀ b ∈ S, a ∣ b → b = a
  /-- A primitive factor is larger than its order. -/
  large : ∀ m ∈ S, m < n m
  /-- The product of primitive factors divides the period. -/
  divides : (∏ m ∈ S, n m) ∣ e
  /-- The common maximum survives the sharp archimedean test. -/
  cutoff : Cutoff p (S.lcm id) e
  /-- Membership in the integer short list. -/
  listed : ∀ m ∈ S, p < 6 ∧ m < 21 ∧ n m = amount p m

namespace Candidates

variable (C : Candidates p e S n)

include C

/-- The maximum forces shortness on the product over each subset. -/
theorem subset {T : Finset ℕ} (h : T ⊆ S) : Short p (T.lcm id) (∏ m ∈ T, n m) := by
  have hm (m) (h' : m ∈ S) := lt_of_lt_of_le (by decide : 0 < 3) (C.lower m h')
  have hp : 0 < S.lcm id := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun m h' => (hm m h').ne')
  exact short_subset hm (fun m h' => (C.large m h').le) h (short_all hp C.pos C.cutoff C.divides)

/-- Distinct maximal orders form one of the three allowed pairs. -/
theorem pair (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) : Paired p a b := by
  have ht := C.subset (T := {a, b}) (by
    intro m hm
    rcases mem_insert.mp hm with rfl | h
    · exact ha
    · rw [mem_singleton.mp h]
      exact hb)
  rw [lcm_insert, lcm_singleton, prod_pair hab.ne, id_eq, id_eq, show normalize b = b by simp] at ht
  have ha' := C.listed _ ha
  have hb' := C.listed _ hb
  have h₁ := C.large _ ha
  have h₂ := C.large _ hb
  rw [ha'.2.2, hb'.2.2] at ht
  rw [ha'.2.2] at h₁
  rw [hb'.2.2] at h₂
  exact pair_table ⟨p, ha'.1⟩ ⟨a, ha'.2.1⟩ ((Nat.zero_le _).trans_lt h₁)
    ⟨b, hb'.2.1⟩ hab ((Nat.zero_le _).trans_lt h₂)
    (fun h => hab.ne (C.maximal a ha b hb h).symm) ht

/-- At most one maximal order can be different from three. -/
theorem unique_other (ha : a ∈ S) (hb : b ∈ S) (ha' : a ≠ 3) (hb' : b ≠ 3) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (ha' (C.pair ha hb h).2.1).elim
  · exact h
  · exact (hb' (C.pair hb ha h).2.1).elim

/-- A nonempty antichain consists of a singleton or an allowed pair. -/
theorem shape : (∃ a, S = {a}) ∨ ∃ b, S = {3, b} ∧ Paired p 3 b := by
  by_cases h : ∃ b ∈ S, b ≠ 3
  · obtain ⟨b, hb, hb'⟩ := h
    by_cases h₃ : 3 ∈ S
    · have h₀ := C.lower b hb
      refine Or.inr ⟨b, ?_, C.pair h₃ hb (by omega)⟩
      ext a
      simp only [mem_insert, mem_singleton]
      exact ⟨fun ha => or_iff_not_imp_left.mpr fun h => C.unique_other ha hb h hb',
        by rintro (rfl | rfl) <;> assumption⟩
    · refine Or.inl ⟨b, ?_⟩
      ext a
      rw [mem_singleton]
      exact ⟨fun ha => C.unique_other ha hb (fun h => h₃ (h ▸ ha)) hb', by rintro rfl; exact hb⟩
  · push Not at h
    obtain ⟨a, ha⟩ := C.nonempty
    refine Or.inl ⟨3, ?_⟩
    ext i
    rw [mem_singleton]
    exact ⟨h i, by rintro rfl; exact h a ha ▸ ha⟩

omit C in
/-- The remaining multiplier lies between one and six. -/
theorem multiple {M d : ℕ} (hp : 0 < e) (hm : 0 < M) (hd : M < d) (he : d ∣ e)
    (hc : Cutoff p M e) :
    ∃ k g, 0 < k ∧ k < 7 ∧ g ≤ 2 * M ∧ AtDivisor p M (d * k) g ∧ e = d * k := by
  obtain ⟨g, h⟩ := hc
  obtain ⟨k, hk⟩ := he
  have hg := Nat.le_of_dvd (show 0 < 2 * M by omega) h.2.1
  have h₁ := h.2.2.2.1
  have hk₁ : 0 < k := Nat.pos_of_ne_zero fun h₀ => by rw [hk, h₀, mul_zero] at hp; omega
  have hk₂ : k < 7 := by
    by_contra! hge
    have ht := Nat.mul_le_mul_left d hge
    omega
  exact ⟨k, g, hk₁, hk₂, hg, hk ▸ h, hk⟩

/-- Residual period for a singleton. -/
theorem single (hs : S = {a}) : Single p a e := by
  have ha : a ∈ S := hs.symm ▸ mem_singleton_self _
  obtain ⟨hp, ha', hn⟩ := C.listed _ ha
  have hd := C.divides
  have hc := C.cutoff
  have h₁ := C.large _ ha
  have h₂ := C.lower _ ha
  rw [hs, prod_singleton, hn] at hd
  rw [hs, lcm_singleton, id_eq, show normalize a = a by simp] at hc
  rw [hn] at h₁
  obtain ⟨k, g, hk, hk', hg, h, he⟩ := multiple C.pos (by omega) h₁ hd hc
  rw [he]
  exact single_table ⟨p, hp⟩ ⟨a, ha'⟩ ((Nat.zero_le _).trans_lt h₁) ⟨k, hk'⟩ hk ⟨g, by omega⟩ h

/-- Residual period and exact lcm for a pair. -/
theorem double (hs : S = {3, b}) (hb : Paired p 3 b) :
    p = 2 ∧ S.lcm id = 3 * b ∧ Double b e := by
  obtain ⟨rfl, _, h⟩ := hb
  have ha : 3 ∈ S := by rw [hs]; simp
  have hb : b ∈ S := by rw [hs]; simp
  have hne : 3 ≠ b := by omega
  have hl : S.lcm id = 3 * b := by
    rw [hs]
    rcases h with rfl | rfl | rfl <;> decide
  have hd := C.divides
  have hc := C.cutoff
  rw [hs, prod_pair hne, (C.listed 3 ha).2.2, (C.listed b hb).2.2,
    show amount 2 3 = 7 by decide] at hd
  rw [hl] at hc
  have h₀ : 3 * b < 7 * amount 2 b := by rcases h with rfl | rfl | rfl <;> decide
  obtain ⟨k, g, hk, hk', hg, ht, he⟩ := multiple C.pos (by omega) h₀ hd hc
  refine ⟨rfl, hl, ?_⟩
  rw [he]
  exact double_table ⟨b, by omega⟩ h ⟨k, hk'⟩ hk ⟨g, by omega⟩ ht

end Candidates

/-- The two short lists for interior prime twists, indexed here by the
undoubled conductor lcm. -/
def Residual (p M e : ℕ) : Prop :=
  Single p M e ∨ (p = 2 ∧ ∃ b : ℕ, M = 3 * b ∧ Double b e)

/-- The complete arithmetic classification of the surviving interior cases. -/
theorem Candidates.residual (C : Candidates p e S n) : Residual p (S.lcm id) e := by
  rcases C.shape with ⟨a, ha⟩ | ⟨b, hb, h⟩
  · exact Or.inl (by rw [ha, lcm_singleton, id_eq, show normalize a = a by simp]; exact C.single ha)
  · obtain ⟨hp, hl, he⟩ := C.double hb h
    exact Or.inr ⟨hp, b, hl, he⟩


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
