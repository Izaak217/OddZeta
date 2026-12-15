module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveSpan
public import OddZeta.LocalApplications
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.GraphSieveLocal · v0.3.1

One fixed congruence removes finitely many primes and keeps every exact
local part. Outside that fixed set the rectangular generator property
gives a usable minor for each edge.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset

open Asym Curve

variable {S T U : Finset Nat.Primes} {P : ℕ}

/-- Add the extra primes used to protect integer shifts. -/
theorem support_extend (hST : S ⊆ T) (hp : sPart S P = P) :
    sPart T P = P := by
  obtain ⟨h₁,h₂⟩ := (supported_iff S P).mp hp
  exact (supported_iff T P).mpr ⟨h₁,fun p h => hST (h₂ p h)⟩

/-- The mask can be doubled while retaining support, for the parity
prescription that produces the short family. -/
theorem support_double (hT : (⟨2,by decide⟩ : Nat.Primes) ∈ T) (hp : sPart T P = P) :
    sPart T (P*2) = P*2 := by
  have hP := ((supported_iff T P).mp hp).1
  refine (supported_iff T _).mpr ⟨by positivity,?_⟩
  intro p hd
  rcases p.2.dvd_mul.mp hd with h | h
  · exact ((supported_iff T P).mp hp).2 p h
  · have he : p = (⟨2,by decide⟩ : Nat.Primes) :=
      Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 (by decide : Nat.Prime 2)).mp h)
    exact he.symm ▸ hT

/-- The residual factor of the protected seed is a unit at all protected
primes, even when the signed row coordinate is negative. -/
theorem protected_part (hST : S ⊆ T)
    (hT : (⟨2,by decide⟩ : Nat.Primes) ∈ T) (hp : sPart S P = P) {z : ℤ}
    (h : z ≡ (P:ℤ) [ZMOD ↑(P * primeBase T)]) :
    z ≠ 0 ∧ sPart S z.natAbs = P := by
  have hP := ((supported_iff S P).mp hp).1
  obtain ⟨k,hk⟩ := h.symm.dvd
  let a := (1:ℤ) + (primeBase T:ℤ)*k
  have he : z = (P:ℤ)*a := by
    rw [Nat.cast_mul] at hk
    unfold a
    linear_combination hk
  have hu (p : Nat.Primes) (hpt : p ∈ T) : ¬ (p.val:ℤ) ∣ a := by
    intro hd
    have h₁ : p.val ∣ primeBase T := dvd_prod_of_mem _ hpt
    have h₂ : (p.val:ℤ) ∣ (primeBase T:ℤ) := by exact_mod_cast h₁
    have h₃ := dvd_sub hd (dvd_mul_of_dvd_left h₂ k)
    rw [show a - (primeBase T:ℤ)*k = 1 by unfold a; ring] at h₃
    exact p.2.not_dvd_one (by exact_mod_cast h₃)
  have ha : a ≠ 0 := fun ha => hu _ hT (by rw [ha]; exact dvd_zero _)
  rw [he,Int.natAbs_mul,Int.natAbs_natCast,sPart_exact S hp (Int.natAbs_ne_zero.mpr ha)]
  refine ⟨mul_ne_zero (by positivity) ha,?_⟩
  rw [primeBase,Nat.coprime_prod_right_iff]
  intro p hps
  rw [Nat.coprime_comm,p.2.coprime_iff_not_dvd]
  exact fun h' => hu p (hST hps) (Int.natCast_dvd.mpr h')

/-- An obstructing protected prime would already divide the prescribed part. -/
theorem protected_divisor {z : ℤ} (h : z ≡ (P:ℤ) [ZMOD ↑(P * primeBase T)])
    {p : Nat.Primes} (hp : p ∈ T) (hd : (p.val:ℤ) ∣ z) : p.val ∣ P := by
  have h₁ : p.val ∣ P * primeBase T := dvd_mul_of_dvd_right (dvd_prod_of_mem _ hp) _
  have h₂ : (p.val:ℤ) ∣ ↑(P * primeBase T) := by exact_mod_cast h₁
  have h₃ := dvd_add (h₂.trans h.dvd) hd
  rw [sub_add_cancel] at h₃
  exact_mod_cast h₃

/-- All protected row moduli are units at any prime outside T. -/
theorem protected_unit (hST : S ⊆ T) (hp : sPart S P = P)
    {p : Nat.Primes} (ht : p ∉ T) : ¬ p.val ∣ P * primeBase T := by
  intro hd
  rcases p.2.dvd_mul.mp hd with h | h
  · exact ht (hST (((supported_iff S P).mp hp).2 p h))
  · exact p.2.coprime_iff_not_dvd.mp ((Plane.prime_coprime T p).mpr ht) h

variable {ι κ : Type} [Fintype κ] {b : ι → ℤ} {A : κ → ι → ℤ}
    {d : ι → ℕ}

/-- Every integer parameter in a family of masked directions preserves the
prescribed residue of every row component. -/
theorem row_residue (hb : ∀ i, b i ≡ (d i:ℤ) [ZMOD ↑(d i * primeBase T)])
    (hA : ∀ j i, (↑(d i * primeBase T):ℤ) ∣ A j i) (t : κ → ℕ) (i : ι) :
    row b A t i ≡ (d i:ℤ) [ZMOD ↑(d i * primeBase T)] := by
  apply Int.ModEq.trans _ (hb i)
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,row,add_sub_cancel_left]
  exact dvd_sum fun j _ => dvd_mul_of_dvd_left (hA j i) _

variable [DecidableEq ι]

/-- This supplies the two number-theoretic hypotheses of the finite sieve:
no protected prime fails and every other prime sees rank two on this edge. -/
theorem row_rank (hST : S ⊆ T) (hU : U ⊆ T) (hd : ∀ i, sPart S (d i) = d i)
    (hb : ∀ i, b i ≡ (d i:ℤ) [ZMOD ↑(d i * primeBase T)])
    (hA : ∀ j i, (↑(d i * primeBase T):ℤ) ∣ A j i)
    (hs : ∀ i, ∃ c : κ → ℤ, ∀ l, ∑ j, c j * A j l =
      if l = i then (↑(d i * primeBase T):ℤ) else 0)
    (t : κ → ℕ) {e : ι × ι} (he : e.1 ≠ e.2) (hc : Nat.Coprime (d e.1) (d e.2))
    (p : Nat.Primes) (hf : fails (row b A t) e p.val) :
    p ∉ U ∧ ∃ j k, ¬ (p.val:ℤ) ∣ det (A j) (A k) e := by
  have hm (i : ι) := row_residue hb hA t i
  have ht : p ∉ T := fun hp => (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p.val,p.2,protected_divisor (hm _) hp hf.1,protected_divisor (hm _) hp hf.2⟩) hc
  refine ⟨fun h => ht (hU h), rank_pair (d := fun i => (↑(d i * primeBase T):ℤ)) hs he ?_⟩
  rw [← Nat.cast_mul,Int.natCast_dvd,Int.natAbs_natCast,p.2.dvd_mul]
  exact not_or.mpr ⟨protected_unit hST (hd _) ht,protected_unit hST (hd _) ht⟩

end OddZeta.GraphSieve
end

#lint+ docBlameThm
