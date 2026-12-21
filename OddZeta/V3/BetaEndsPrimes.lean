module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsPrimes · v3.0.0

One sparse choice of endpoint primes across every level in the
family. Congruence is optional and is not used in the separation argument.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


/-- The fresh-prime condition for a family of labels at possibly
different odd levels. -/
structure Spaced (q l : A → ℕ) : Prop where
  /-- Only odd positive levels are used. -/
  odd : ∀ i, Odd (q i)
  /-- The denominators are primes. -/
  prime : ∀ i, (l i).Prime
  /-- They exceed the level by more than three. -/
  large : ∀ i, q i + 3 < l i
  /-- Distinct indices use distinct primes. -/
  inj : Function.Injective l
  /-- Every later prime avoids all earlier numerator and denominator factors. -/
  gap : ∀ i j, l i < l j → l i ^ q i < l j

/-- Sparse primes for a countable sequence of arbitrary positive odd
levels, with each prime congruent to one modulo its own level. -/
theorem sequence (q : ℕ → ℕ) (ho : ∀ i, Odd (q i)) :
    ∃ l, Spaced q l ∧ ∀ i, l i ≡ 1 [MOD q i] := by
  have hq (i : ℕ) : 0 < q i := by obtain ⟨k,hk⟩ := ho i; omega
  choose f hprime hlarge hmod using fun i n : ℕ =>
    Nat.exists_prime_gt_modEq_one (max (q i + 3) n) (hq i).ne'
  let l : ℕ → ℕ := Nat.rec (f 0 0) (fun i a => f (i+1) (a^q i))
  have he : ∀ i, ∃ n, l i = f i n := by
    rintro (_|i)
    · exact ⟨0,rfl⟩
    exact ⟨l i ^ q i,rfl⟩
  have hp (i : ℕ) : (l i).Prime := by
    obtain ⟨n,hn⟩ := he i
    rw [hn]
    exact hprime _ _
  have hs (i : ℕ) : l i ^ q i < l (i+1) :=
    lt_of_le_of_lt (le_max_right ..) (hlarge (i+1) (l i ^ q i))
  have hm : StrictMono l := strictMono_nat_of_lt_succ fun i =>
    lt_of_le_of_lt (Nat.le_self_pow (hq i).ne' (l i)) (hs i)
  refine ⟨l,⟨ho,hp,?_,hm.injective,?_⟩,?_⟩
  · intro i
    obtain ⟨n,hn⟩ := he i
    rw [hn]
    exact lt_of_le_of_lt (le_max_left ..) (hlarge i n)
  · intro i j hij
    exact lt_of_lt_of_le (hs i) (hm.monotone (hm.lt_iff_lt.mp hij))
  intro i
  obtain ⟨n,hn⟩ := he i
  rw [hn]
  exact hmod _ _

variable {Q D : A → ℕ}

/-- Restrict the family to all labels lying over one divisor. -/
theorem Spaced.comp (H : Spaced Q D) {C : Type*} (f : C → A) (hf : Function.Injective f) :
    Spaced (Q ∘ f) (D ∘ f) :=
  ⟨fun i => H.odd (f i),fun i => H.prime (f i),fun i => H.large (f i),H.inj.comp hf,
    fun i j => H.gap (f i) (f j)⟩

/-- Simultaneous primes exist for every finite list. -/
theorem finite_primes [Finite A] (Q : A → ℕ) (ho : ∀ i, Odd (Q i)) :
    ∃ D, Spaced Q D ∧ ∀ i, D i ≡ 1 [MOD Q i] := by
  classical
  let := Fintype.ofFinite A
  let f : A → ℕ := fun i => (Fintype.equivFin A i).val
  have hf : Function.Injective f := Fin.val_injective.comp (Fintype.equivFin A).injective
  let q := Function.extend f Q (fun _ => 3)
  have hq (i : A) : q (f i) = Q i := hf.extend_apply _ _ _
  have hodd (n : ℕ) : Odd (q n) := by
    by_cases hn : ∃ i, f i = n
    · obtain ⟨i,rfl⟩ := hn
      rw [hq]
      exact ho _
    simp [q,hn]
    exact ⟨1,rfl⟩
  obtain ⟨l,hl,hc⟩ := sequence q hodd
  refine ⟨l ∘ f,?_,fun i => ?_⟩
  · have hh := hl.comp f hf
    rwa [show q ∘ f = Q from funext hq] at hh
  exact (hq i) ▸ hc (f i)


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
