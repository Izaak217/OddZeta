module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchSecondRank
import Mathlib.Tactic.Ring

/-! # Isolation by the last tensor letter in every order at least three · v3.0.0

One normalized place over a requested prime is enough in the final letter. The
complementary classes at that prime need only be independent modulo its prime line.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped Classical
open Symbols

variable {V P I O : Type} [AddCommGroup V] [Module ℂ V] [Fintype I] [Fintype O]

/-- The damping prime with its primality proof. -/
def Index.prime (i : Index) : Nat.Primes := ⟨i.p, i.hp⟩

namespace Places

variable (D : Places V P)

/-- Evaluation at one fixed normalized place over q. -/
def gauge (q : Nat.Primes) : Module.Dual ℂ V := D.valuation (D.ref q)

/-- The normalized evaluations distinguish the prime lines exactly. -/
theorem gauge_prime (q p : Nat.Primes) :
    D.gauge q (D.v (p.val : ℂ)) = if q = p then 1 else 0 := by
  rw [gauge, D.normalized, D.ref_below]

/-- Project the complementary class to the kernel of the chosen prime functional.
This chooses one representative modulo the corresponding rational prime line. -/
def complementary (i : Index) : V :=
  i.firstClass D.v - D.gauge i.prime (i.firstClass D.v) • D.v (i.p : ℂ)

/-- The first functional tests the complementary class. The second and all later
letters are the same prime functional. -/
def primeTest (r : ℕ) (q : Nat.Primes) (f : Module.Dual ℂ V) : Test V ℂ (r - 2) where
  a := f
  b := D.gauge q
  ls := List.replicate (r - 2) (D.gauge q)
  size := List.length_replicate

/-- The explicit scale of the step in the ordinary presentation. -/
def scaling (i : Index) (r : ℕ) : ℂ :=
  -((i.level : ℂ)⁻¹) * (-((i.level : ℂ)⁻¹)) ^ (r - 2)

/-- No positive denominator level is lost under the rescaling. -/
theorem scaling_ne_zero (i : Index) (r : ℕ) : scaling i r ≠ 0 := by
  have h := neg_ne_zero.mpr (inv_ne_zero (NeZero.ne (i.level : ℂ)))
  exact mul_ne_zero h (pow_ne_zero _ h)

/-- At the indicated prime the tested symbol is a nonzero multiple of the requested
scalar coordinate modulo the prime line. -/
theorem prime_hit (i : Index) (hi : ¬i.Special) (r : ℕ) (f : Module.Dual ℂ V) :
    regularSymbol D.v i (D.primeTest r i.prime f) =
      scaling i r * f (D.complementary i) := by
  have hp : D.gauge i.prime (D.v (i.p : ℂ)) = 1 := by
    exact (D.gauge_prime i.prime i.prime).trans (ite_eq_left rfl)
  rw [regularSymbol, i.sample_symbol D.bracket, Index.step, ite_eq_right hi]
  simp only [symbol, primeTest, List.map_replicate, List.prod_replicate,
    map_neg, map_smul, smul_eq_mul, hp, scaling, complementary, map_sub]
  ring

/-- With at least one final tensor letter, every other prime contributes zero. -/
theorem prime_miss (i : Index) (hi : ¬i.Special) (r : ℕ) (hr : 3 ≤ r)
    (q : Nat.Primes) (hq : q ≠ i.prime) (f : Module.Dual ℂ V) :
    regularSymbol D.v i (D.primeTest r q f) = 0 := by
  have hp : D.gauge q (D.v (i.p : ℂ)) = 0 := by
    exact (D.gauge_prime q i.prime).trans (ite_eq_right hq)
  rw [regularSymbol, i.sample_symbol D.bracket, Index.step, ite_eq_right hi]
  simp only [symbol, primeTest, List.map_replicate, List.prod_replicate,
    map_neg, map_smul, smul_eq_mul, hp, mul_zero, neg_zero,
    zero_pow (show r - 2 ≠ 0 by omega)]

/-- Only one damping prime and the chosen grade occur in this test. -/
abbrev AtPrime (x : I → Index) (r : ℕ) (q : Nat.Primes) :=
  {i : Unmarked x r // (x i.val.val).prime = q}

/-- The remaining arithmetic rank test at each prime, expressed on the complementary
classes before tensoring with the logarithmic steps. -/
def PrimeRanks (x : I → Index) (r : ℕ) : Prop :=
  ∀ q : Nat.Primes, LinearIndependent ℂ
    (fun i : AtPrime x r q => D.complementary (x i.val.val.val))

omit [Fintype I] in
/-- For a fixed observed index, one test sees only that entry, regardless of the number
of other damping primes at the same weight. -/
theorem isolate (x : I → Index) {r : ℕ} (hr : 3 ≤ r) (rank : D.PrimeRanks x r)
    (i : Unmarked x r) :
    ∃ f : Module.Dual ℂ V, ∀ j : Unmarked x r,
      regularRows D.v x r j (D.primeTest r (x i.val.val).prime f) =
        if j = i then scaling (x i.val.val) r else 0 := by
  let q := (x i.val.val).prime
  let key : AtPrime x r q := ⟨i, rfl⟩
  obtain ⟨f, hf⟩ := firstMotion_surjective (rank q) (fun _ => 0) (Pi.single key 1)
  have h (j : AtPrime x r q) :
      f (D.complementary (x j.val.val.val)) = if j = key then 1 else 0 := by
    simpa only [firstMotion, zero_add, Pi.single_apply] using congrFun hf j
  refine ⟨f, fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    have he := h key
    rw [ite_eq_left rfl] at he
    rw [regularRows, D.prime_hit _ i.property, ite_eq_left rfl]
    exact (congrArg (fun b => scaling (x i.val.val) r * b) he).trans (mul_one _)
  rw [ite_eq_right hj, regularRows]
  by_cases hp : (x j.val.val).prime = q
  · have hn : (⟨j, hp⟩ : AtPrime x r q) ≠ key := fun he => hj (congrArg Subtype.val he)
    have he := h ⟨j, hp⟩
    rw [ite_eq_right hn] at he
    change regularSymbol D.v _ (D.primeTest r q f) = 0
    rw [← hp, D.prime_hit _ j.property]
    exact (congrArg (fun b => scaling (x j.val.val) r * b) he).trans (mul_zero _)
  · exact D.prime_miss _ j.property r hr q (Ne.symm hp) f

/-- Prime-by-prime complementary ranks imply the full ordinary bracket rank modulo
any previously fixed rows annihilated by the displayed tests. -/
theorem high_free (x : I → Index) {r : ℕ} (hr : 3 ≤ r) (rank : D.PrimeRanks x r)
    (old : O → Test V ℂ (r - 2) → ℂ)
    (zero : ∀ o q f, old o (D.primeTest r q f) = 0) :
    FreeMod (regularRows D.v x r) old := by
  intro c d h i
  obtain ⟨f, hf⟩ := D.isolate x hr rank i
  have he := h (D.primeTest r (x i.val.val).prime f)
  simp only [zero, hf, mul_zero, Finset.sum_const_zero, add_zero, mul_ite,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  exact (mul_eq_zero.mp he).resolve_right (scaling_ne_zero _ _)

end Places

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
