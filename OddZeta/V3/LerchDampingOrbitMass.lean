module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingDeletion
public import OddZeta.V3.LerchDampingDegreeTwo
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform primitive mass from an orbit norm factorization · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open Polynomial

variable {d m P : ℕ} {A B : ℝ}

/-- The data of a cyclotomic orbit and its deleted prime ideals. All norm and
local-ring identities refer to the orbit factor itself, before any estimate. -/
structure OrbitMass (d m P : ℕ) (A : ℝ) where
  /-- Common orbit size. -/
  size : ℕ
  /-- Images of the base at all embeddings of K. -/
  base : Fin d → ℂ
  /-- Lower bound on every conjugate modulus. -/
  large : ∀ i, A ≤ ‖base i‖
  /-- The orbit in the chosen extensions of each embedding. -/
  roots : Fin d → Finset ℂ
  /-- All the conjugate orbits have the same size. -/
  size_eq : ∀ i, (roots i).card = size
  /-- Every orbit member is an m-th root. -/
  torsion : ∀ i, ∀ z ∈ roots i, z ^ m = 1
  /-- Every primitive m-th root occurs at some embedding. -/
  cover : ∀ z : ℂ, IsPrimitiveRoot z m → ∃ i, z ∈ roots i
  /-- Ideals deleted because their residue characteristic divides m. -/
  deleted : Ideals d
  /-- The affected rational primes, each listed only once. -/
  bad : Finset ℕ
  /-- These are primes. -/
  prime : ∀ p ∈ bad, p.Prime
  /-- Dyadic places were excluded at the start. -/
  odd : ∀ p ∈ bad, Odd p
  /-- Only primes dividing m are lost. -/
  divides : ∀ p ∈ bad, p ∣ m
  /-- All deleted ideals lie over the listed rational primes. -/
  below : ∀ i ∈ deleted.places, deleted.base i ∈ bad
  /-- The rational prime generates the maximal ideal of the local ring.
  The orbit factor divides the cyclotomic value in that ring. -/
  localRing : ∀ i ∈ deleted.places, ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R),
      Prime (deleted.base i : R) ∧ ∃ z C : R, (∀ n : ℕ, 0 < n → z ^ n ≠ 1) ∧
        C ∣ (cyclotomic m R).eval z ∧ emultiplicity (deleted.base i : R) C = deleted.count i
  /-- Exact norm factorization, with P the retained primitive part. -/
  norm_eq : (∏ i, ‖∏ z ∈ roots i, (base i - z)‖) = ((P * deleted.mass : ℕ) : ℝ)

namespace OrbitMass

variable (D : OrbitMass d m P A)

/-- The distinct rational primes in the denominator of the mass bound. -/
def loss : ℕ := ∏ p ∈ D.bad, p

/-- The loss is bounded by m via divisibility. -/
theorem loss_dvd : D.loss ∣ m :=
  prod_primes_dvd m (fun p hp => Nat.prime_iff.mp (D.prime p hp)) D.divides

/-- The loss is positive, even if no prime was deleted. -/
theorem loss_pos : 0 < D.loss := prod_pos fun p hp => (D.prime p hp).pos

/-- The totient lower bound on the orbit size follows from the union of all
conjugate orbits, even when some are repeated. -/
theorem size_bound (hm : 0 < m) : m.totient ≤ d * D.size := by
  have hs : primitiveRoots m ℂ ⊆ univ.biUnion D.roots := by
    intro z hz
    obtain ⟨i, hi⟩ := D.cover z ((mem_primitiveRoots hm).mp hz)
    exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
  have he := (card_le_card hs).trans card_biUnion_le
  simpa only [Complex.card_primitiveRoots, D.size_eq, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] using he

/-- The reverse triangle inequality controls every conjugate norm factor. -/
theorem norm_lower (hm : 0 < m) (hA : 1 ≤ A) :
    (A - 1) ^ (d * D.size) ≤ ((P * D.deleted.mass : ℕ) : ℝ) := by
  rw [← D.norm_eq, Nat.mul_comm, pow_mul]
  have he : ((A - 1) ^ D.size) ^ d = ∏ _ : Fin d, (A - 1) ^ D.size := by simp
  rw [he]
  apply prod_le_prod₀ (fun i _ => pow_nonneg (sub_nonneg.mpr hA) _)
  intro i _
  rw [norm_prod, ← D.size_eq i, ← prod_const]
  apply prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hA)
  intro z hz
  have ht := norm_sub_norm_le (D.base i) z
  rw [Complex.norm_eq_one_of_pow_eq_one (D.torsion i z hz) hm.ne'] at ht
  exact (sub_le_sub (D.large i) le_rfl).trans ht

/-- The mass estimate keeps the multiplier B arbitrary for later applications. -/
theorem lower (hm : 0 < m) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hb : B * m ≤ (A - 1) ^ D.size / D.loss) : (B * m) ^ d ≤ (P : ℝ) :=
  primitive_mass D.loss_pos hB (D.norm_lower hm hA)
    (deleted_norm D.deleted D.bad D.below hm D.odd D.divides D.localRing) hb

include D in
/-- The uniform large-field threshold. -/
theorem general (hm : 0 < m) (hA : 1 + (16 : ℝ) ^ d ≤ A) : (3 * (m : ℝ)) ^ d ≤ P := by
  have h16 : (0 : ℝ) < 16 ^ d := by positivity
  exact D.lower hm (by linarith) (by norm_num)
    (large_orbit hm D.loss_pos (Nat.le_of_dvd hm D.loss_dvd) (D.size_bound hm) hA)

/-- The exceptional singleton orbits at three and six have no deletion at
three by ramification. Four needs no additional hypothesis. -/
theorem short_loss (h3 : m = 3 ∨ m = 6 → 3 ∉ D.bad)
    (h : m ∈ ({3, 4, 6} : Finset ℕ)) : D.loss = 1 := by
  have he : D.bad = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have h₁ := D.divides p hp
    have h₂ := (D.prime p hp).two_le
    obtain ⟨k, hk⟩ := D.odd p hp
    simp only [mem_insert, mem_singleton] at h
    have hl : p ≤ m := Nat.le_of_dvd (by omega) h₁
    have hp3 : p = 3 := by
      by_contra hne
      have he : p = 5 ∧ m = 6 := by omega
      rw [he.1, he.2] at h₁
      exact (by decide : ¬5 ∣ 6) h₁
    subst hp3
    apply h3 _ hp
    by_contra hne
    have hf : m = 4 := by omega
    rw [hf] at h₁
    exact (by decide : ¬3 ∣ 4) h₁
  rw [loss, he, prod_empty]

/-- The uniform threshold for quadratic fields. -/
theorem quadratic (D : OrbitMass 2 m P A) (hm : 0 < m) (hA : 22 ≤ A)
    (hs : D.size = 1 → m = 3 ∨ m = 6 → 3 ∉ D.bad) : (3 * (m : ℝ)) ^ 2 ≤ P :=
  D.lower hm (by linarith) (by norm_num)
    (quadratic_orbit hm D.loss_pos (Nat.le_of_dvd hm D.loss_dvd) (D.size_bound hm)
      (fun h => D.short_loss (hs h)) hA)

end OrbitMass


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
