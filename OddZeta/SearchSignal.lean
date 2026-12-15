module

import Batteries.Tactic.Lint
public import OddZeta.SearchCorner
public import OddZeta.SearchRegular
public import OddZeta.SearchLocal
public import OddZeta.SearchPrimeBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchSignal · v0.3.1

The prime-square identity at the original corner. Coefficient extraction is exact before reduction.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel Kernel.Den PowerSeries

/-- The Cauchy product at degree four, in order of increasing left degree. -/
theorem product_four (P S : ℚ⟦X⟧) :
    coeff 4 (P*S) = coeff 0 P * coeff 4 S + coeff 1 P * coeff 3 S +
      coeff 2 P * coeff 2 S + coeff 3 P * coeff 1 S + coeff 4 P * coeff 0 S := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i P * coeff j S)]
  simp only [sum_range_succ, sum_range_zero, zero_add]

namespace Box

/-- The target after discarding the first two powers of p, minus the
three terms of higher right-hand degree in the fourth Cauchy product. -/
noncomputable def remainder (b : Box) (n N p : ℕ) : ℚ :=
  60 * (p:ℚ)^carry b.lo p * ((p:ℚ)^6 * R7 n N) -
    (kernelInput b.lo b.left p 2 * coeff 2 (b.transfer n N) +
      (p:ℚ) * kernelInput b.lo b.left p 1 * coeff 3 (b.transfer n N) +
      (p:ℚ)^2 * kernelInput b.lo b.left p 0 * coeff 4 (b.transfer n N))

/-- Exact fourth-coefficient identity. There is no modular division by p. -/
theorem signal_eq {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N) (p : ℕ) :
    rowInput b.lo b.left p +
      kernelInput b.lo b.left p 4 * coeff 0 (b.transfer n N) +
      (p:ℚ) * kernelInput b.lo b.left p 3 * coeff 1 (b.transfer n N) =
      (p:ℚ)^2 * b.remainder n N p := by
  have he := transfer_eq hb h 4
  rw [product_four, show scale 4 = 60 by norm_num [scale]] at he
  rw [rowInput, row_eq, remainder, R7, kernelInput_eq _ _ _ (by decide : 4 ≤ 4),
    kernelInput_eq _ _ _ (by decide : 3 ≤ 4), kernelInput_eq _ _ _ (by decide : 2 ≤ 4),
    kernelInput_eq _ _ _ (by decide : 1 ≤ 4), kernelInput_eq _ _ _ (by decide : 0 ≤ 4)]
  simp only [pow_add]
  linear_combination (p:ℚ)^8 * (p:ℚ)^carry b.lo p * he

/-- A selected prime outside the exceptional set leaves denominator order at most six. -/
theorem target_order {b : Box} {n N p : ℕ} (h : b.Inside n N)
    (hp : p ∈ b.primes) (hg : p ∉ heavy n N) : (R7 n N).den.factorization p ≤ 6 := by
  have ht := mem_primes.mp hp
  unfold Inside at h
  by_contra! he
  exact hg (heavy_mem.mpr ⟨⟨by omega,by omega⟩,ht.2.2.1,he⟩)

variable {p : ℕ} [Fact p.Prime]

/-- Every stored kernel coefficient through degree four is integral at p. -/
theorem input_regular {b : Box} (hb : b.Valid) (hp : p ∈ b.primes) (hl : 2 < p)
    {i : ℕ} (hi : i ≤ 4) : Agree p (kernelInput b.lo b.left p i)
      (kernelInput b.lo b.left p i) := by
  have ht := mem_primes.mp hp
  unfold Valid at hb
  exact (input_reduction hl (by omega : b.lo < p) (by omega : b.left < p)
    (by omega) (by omega) hi).left

/-- The remainder has invertible denominator at every good prime. -/
theorem remainder_regular {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N)
    (hp : p ∈ b.primes) (hl : 7 < p) (hg : p ∉ heavy n N) :
    Agree p (b.remainder n N p) (b.remainder n N p) := by
  have hh := transfer_regular hp (by omega) h
  have hk := fun i (hi : i ≤ 4) => input_regular hb hp (by omega) hi
  have hm := Agree.nat (p := p) p
  exact (((Good.sixty hl).refl.mul (hm.pow _)).mul
    (scaled_regular (target_order h hp hg))).sub
      ((((hk 2 (by decide)).mul (hh 2)).add ((hm.mul (hk 1 (by decide))).mul (hh 3))).add
        (((hm.pow 2).mul (hk 0 (by decide))).mul (hh 4)))

/-- The same good set suffices to make the corner row integral. This
also follows from the exact identity, without any denominator estimate
on the corner itself. -/
theorem rowInput_regular {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N)
    (hp : p ∈ b.primes) (hl : 7 < p) (hg : p ∉ heavy n N) :
    Agree p (rowInput b.lo b.left p) (rowInput b.lo b.left p) := by
  have hs := signal_eq hb h p
  have he := eq_sub_of_add_eq (eq_sub_of_add_eq hs)
  have ht := transfer_regular hp (by omega) h
  have hk := fun i (hi : i ≤ 4) => input_regular hb hp (by omega) hi
  rw [he]
  exact ((((Agree.nat p).pow 2).mul (remainder_regular hb h hp hl hg)).sub
    (((Agree.nat p).mul (hk 3 (by decide))).mul (ht 1))).sub
      ((hk 4 (by decide)).mul (ht 0))

end Box

end OddZeta.Search

#lint+ docBlameThm
