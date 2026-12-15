module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveTreeBase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveTree · v0.3.1

A truncated inclusion-exclusion tree with nonnegative branch weights.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : Finset (ι × ι)} {T : Finset (ι → ℤ)}
    {P Q : Finset Nat.Primes} {p : Nat.Primes} {L : ℕ} {a M : ℝ}

/-- Centered discrepancy at a node of the sieve tree. -/
def gap (G : Finset (ι × ι)) (P Q : Finset Nat.Primes) (T : Finset (ι → ℤ)) : ℝ :=
  (node G P Q T).card - prob G Q * good G P * T.card

/-- The discrepancy splits with exactly the same signs as the raw count. -/
theorem gap_split (hp : p ∉ P) (hq : p ∉ Q) :
    gap G (insert p P) Q T = gap G P Q T - gap G P (insert p Q) T := by
  have hn : ((node G (insert p P) Q T).card:ℝ) + (node G P (insert p Q) T).card =
      (node G P Q T).card := by exact_mod_cast node_split G T P Q p
  unfold gap
  rw [good_insert hp,prob_insert hq,← hn]
  ring

/-- The weight accounting for one branch at every prime of the pattern. -/
def charge (G : Finset (ι × ι)) (a : ℝ) (Q : Finset Nat.Primes) : ℝ :=
  prob G Q * (modulus Q:ℝ)^(1-a)

/-- Charges are nonnegative regardless of the exponent. -/
theorem charge_nonneg (G : Finset (ι × ι)) (a : ℝ) (Q : Finset Nat.Primes) :
    0 ≤ charge G a Q := mul_nonneg (prob_nonneg G Q) (by positivity)

/-- Taking a failure branch multiplies the charge by the local weight. -/
theorem charge_insert (hp : p ∉ Q) :
    charge G a (insert p Q) = weight G a p * charge G a Q := by
  unfold charge weight
  rw [prob_insert hp,modulus_insert hp,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  ring

/-- A leaf estimate suffices for all finite sets of primes. The tree
branches only when adjoining a prime stays below the cutoff. The sum
of both child bounds gives a single Euler factor. -/
theorem sieve_tree (ok : Nat.Primes → Prop) (hM : 0 ≤ M)
    (leaf : ∀ P Q : Finset Nat.Primes, (∀ p ∈ P ∪ Q, ok p) →
      Disjoint P Q → modulus Q ≤ L → (∀ p ∈ P, L < p.val * modulus Q) →
      |gap G P Q T| * L ≤ charge G a Q * M)
    (hd : ∀ p ∈ P ∪ Q, ok p) (hdis : Disjoint P Q) (hq : modulus Q ≤ L) :
    |gap G P Q T| * L ≤ charge G a Q * M * ∏ p ∈ P, (1 + weight G a p) := by
  classical
  induction P using Finset.strongInduction generalizing Q with
  | H P ih =>
    by_cases hstop : ∀ p ∈ P, L < p.val * modulus Q
    · refine (leaf P Q hd hdis hq hstop).trans (le_mul_of_one_le_right
        (mul_nonneg (charge_nonneg _ _ _) hM) ?_)
      exact one_le_prod₀ fun p _ => le_add_of_nonneg_right (weight_nonneg _ _ p)
    push Not at hstop
    obtain ⟨p,hp,hp'⟩ := hstop
    let U := P.erase p
    have hu : U ⊂ P := erase_ssubset hp
    have hpn : p ∉ Q := Finset.disjoint_left.mp hdis hp
    have hpu : p ∉ U := notMem_erase _ _
    have he : insert p U = P := insert_erase hp
    have h₁ := ih U hu (Q := Q)
      (fun r hr => hd r (union_subset_union hu.1 (Subset.refl Q) hr))
      (Disjoint.mono_left hu.1 hdis) hq
    have h₂ := ih U hu (Q := insert p Q) (by
      intro r hr
      apply hd
      rcases mem_union.mp hr with h | h
      · exact mem_union_left _ (hu.1 h)
      · rcases mem_insert.mp h with rfl | h
        · exact mem_union_left _ hp
        · exact mem_union_right _ h)
      (by rw [disjoint_insert_right]; exact ⟨hpu,Disjoint.mono_left hu.1 hdis⟩)
      (by rw [modulus_insert hpn]; exact hp')
    rw [← he,gap_split hpu hpn,prod_insert hpu]
    calc
      _ ≤ (|gap G U Q T| + |gap G U (insert p Q) T|) * L :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
      _ ≤ _ := by
        rw [add_mul]
        refine (add_le_add h₁ h₂).trans_eq ?_
        rw [charge_insert hpn]
        ring

/-- Uniform discrepancy for all finite sets of allowed primes once
the first crossing is controlled. -/
theorem sieve_root (ok : Nat.Primes → Prop) (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (ha : 0 < a) (hL : 0 < L) (hM : 0 ≤ M)
    (leaf : ∀ P Q : Finset Nat.Primes, (∀ p ∈ P ∪ Q, ok p) →
      Disjoint P Q → modulus Q ≤ L → (∀ p ∈ P, L < p.val * modulus Q) →
      |gap G P Q T| * L ≤ charge G a Q * M)
    (hd : ∀ p ∈ P, ok p) :
    |((node G P ∅ T).card:ℝ) - good G P * T.card| * L ≤ M * Real.exp (mass G a) := by
  have h := sieve_tree ok hM leaf (P := P) (Q := ∅) (by simpa using hd)
    (by simp) (by rw [modulus_empty]; exact hL)
  simp only [gap,charge,prob,prod_empty,modulus_empty,Nat.cast_one,Real.one_rpow,one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (branch_bound hG ha P) hM)

end OddZeta.GraphSieve
end

#lint+ docBlameThm
