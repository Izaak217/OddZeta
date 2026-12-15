module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowPair
/-! # OddZeta.SingleRowChainPool · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- Pairs of upper digits on the free-start strip above the cutoff.
The pair is ordered as (m,ℓ). -/
def digitChain (n N M : ℕ) : Finset (ℕ × ℕ) :=
  (((N+n).primesLE).filter fun p => 2*(N+n)/M<p).image fun p => (n/p,N/p)

/-- Smaller-row supports for all the actual pairs, at a given start. -/
noncomputable def chainPool (k n N M : ℕ) : Finset ℕ :=
  (digitChain n N M).biUnion fun j => smallPrimes k j.1 j.2

/-- Increasing the prime decreases both upper digits. -/
theorem quotient_anti {p q : ℕ} (hp : 0<p) (h : p≤q) (n : ℕ) : n/q ≤ n/p := by
  rw [Nat.le_div_iff_mul_le hp]
  exact (Nat.mul_le_mul_left _ h).trans (Nat.div_mul_le_self n q)

/-- The actual pairs form a chain, so the sum of their digits separates them. -/
theorem chain_inj (n N M : ℕ) :
    Set.InjOn (fun j : ℕ × ℕ => j.1+j.2) (digitChain n N M) := by
  intro x hx y hy he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  have h₁ := (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos
  have h₂ := (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).pos
  dsimp only at he
  rcases le_total p q with h | h
  · have hn := quotient_anti h₁ h n
    have hN := quotient_anti h₁ h N
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · have hn := quotient_anti h₂ h n
    have hN := quotient_anti h₂ h N
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- Every digit sum is below 2M. -/
theorem chain_size {n N M : ℕ} (hl : n≤N) (hm : 0<M)
    {j : ℕ × ℕ} (hj : j ∈ digitChain n N M) :
    j.1 ≤ j.2 ∧ j.1+j.2 < 2*M := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  have h := (Nat.div_lt_iff_lt_mul hm).mp ht
  have hp' := (Nat.prime_of_mem_primesLE hp).pos
  refine ⟨Nat.div_le_div_right hl,?_⟩
  refine (Nat.div_add_div_le_add_div).trans_lt ?_
  rw [Nat.div_lt_iff_lt_mul hp',mul_assoc,mul_comm M p]
  omega

/-- Cardinality of the digit chain for every start. -/
theorem chain_card {n N M : ℕ} (hl : n≤N) (hm : 0<M) :
    (digitChain n N M).card ≤ 2*M := by
  rw [← card_image_iff.mpr (chain_inj n N M)]
  refine (card_le_card (t:=range (2*M)) ?_).trans_eq (card_range _)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (chain_size hl hm hj).2

/-- Subadditivity of the prime weight on a union indexed by digit pairs. -/
theorem mass_chain (I : Finset (ℕ × ℕ)) (S : ℕ × ℕ → Finset ℕ) :
    mass (I.biUnion S) ≤ ∑ i ∈ I, mass (S i) := by
  induction I using Finset.induction_on with
  | empty => simp [mass]
  | @insert m I hm ih =>
    rw [biUnion_insert,sum_insert hm]
    exact (mass_union_le (Subset.refl _)).trans (add_le_add le_rfl ih)

/-- The total logarithmic cost of both kinds of numerator and
denominator exclusions on the chain is quadratic in the cutoff parameter. -/
theorem chain_weight {n N M k : ℕ} (hk : 0<k) (hl : n≤N) (hm : 0<M) :
    mass (chainPool k n N M) ≤ 4*poolCost k 1*M^2 := by
  refine (mass_chain _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ digitChain n N M, poolCost k 1*(2*M) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨h₁,h₂⟩ := chain_size hl hm hj
      refine (mass_union_le (Subset.refl _)).trans
        ((add_le_add (seed_weight k j.2 j.1) (row_weight hk h₁)).trans ?_)
      have hz := zetaReal_pos (by omega : 1 < k+3)
      have hr : (j.2:ℝ)+j.1+1 ≤ 2*M := by
        exact_mod_cast (show j.2+j.1+1 ≤ 2*M by omega)
      have ht : (j.1:ℝ)+1 ≤ 2*M := by linarith [Nat.cast_nonneg (α:=ℝ) j.2]
      have hv : (1:ℝ) ≤ 2*M := by linarith [Nat.cast_nonneg (α:=ℝ) j.1]
      rw [poolCost,Nat.cast_one]
      linarith only [mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ 14*(2*k+5)),
        mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ)≤4*k),
        mul_le_mul_of_nonneg_left hv (by positivity :
          (0:ℝ)≤zetaReal (k+3)+1+2*orderScale k),
        show 0 ≤ 14*(2*(k:ℝ)+5)*(2*M) by positivity]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hp := poolCost_pos k 1
      have h := Nat.cast_le (α:=ℝ) |>.mpr (chain_card hl hm)
      rw [Nat.cast_mul,Nat.cast_ofNat] at h
      refine (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ)≤poolCost k 1*(2*M))).trans_eq ?_
      ring

end OddZeta.SingleRow

#lint+ docBlameThm

