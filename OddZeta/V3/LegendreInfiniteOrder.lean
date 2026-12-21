module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreAffineDouble
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreInfiniteOrder · v3.0.0

The doubling iterates on the genuine elliptic curve group are infinite.
The proof uses only rational archimedean and 2-adic arithmetic.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {x : ℚ}

/-- Every power-of-two multiple starting at a point with negative valuation
is finite, with an explicit strictly decreasing valuation of its abscissa. -/
theorem HasX.iterate (hp : 1 < p) (ho : Odd p) {P : Points K p}
    (h : HasX P x) (hx : padicValRat 2 x < 0) (k : ℕ) :
    ∃ u : ℚ, HasX ((2^k:ℕ) • P) u ∧
      padicValRat 2 u = padicValRat 2 x - 2*k := by
  induction k with
  | zero => exact ⟨x,by simpa using h,by simp⟩
  | succ k ih =>
    obtain ⟨u,hu,hv⟩ := ih
    obtain ⟨hn,he⟩ := negative_step hp ho (x := u) (by omega)
    refine ⟨twiceX p u,?_,?_⟩
    · rw [pow_succ',mul_smul]
      exact hu.double hn
    omega

/-- Valuations separate all these multiples. -/
theorem HasX.doubles_injective (hp : 1 < p) (ho : Odd p) {P : Points K p}
    (h : HasX P x) (hx : padicValRat 2 x < 0) :
    Function.Injective (fun k : ℕ => (2^k:ℕ) • P) := by
  intro i j he
  obtain ⟨u,hu,hvu⟩ := h.iterate hp ho hx i
  obtain ⟨v,hv,hvv⟩ := h.iterate hp ho hx j
  change (2^i:ℕ) • P = (2^j:ℕ) • P at he
  rw [he] at hu
  rw [hu.unique hv] at hvu
  omega

/-- Distinct doubling iterates exclude finite order in any additive group. -/
theorem infinite_of_doubles {A : Type*} [AddCommGroup A] {P : A}
    (hi : Function.Injective (fun k : ℕ => (2^k:ℕ) • P)) :
    ¬IsOfFinAddOrder P := by
  intro ht
  apply Set.infinite_range_of_injective hi
  apply ht.finite_multiples.subset
  rintro y ⟨k,rfl⟩
  exact ⟨_,rfl⟩

/-- The first double already lies in the region of strict descent. -/
theorem point_double_negative (hp : 1 < p) (hl : 1 < l) (ho : Odd l)
    (hc : l ≡ 1 [MOD p-1]) {v : K} (hv : v^2 = (radicand p l:K)) :
    ∃ x, HasX ((2:ℕ) • point hp hl hv) x ∧ padicValRat 2 x < 0 := by
  have h : HasX (point hp hl hv) (abscissa p l) := ⟨_,_,rfl⟩
  have hn : cubic p (abscissa p l) ≠ 0 := by
    rw [cubic_abscissa (Nat.zero_lt_of_lt hp) (Nat.zero_lt_of_lt hl)]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr
      (Nat.zero_lt_of_lt hp).ne'))) (radicand_pos hp hl).ne'
  exact ⟨_,h.double hn, lt_of_le_of_lt (first_negative hp hl ho hc) (by decide)⟩

/-- No theorem on local torsion or formal groups is required. Every
point with the stated congruence and either choice of sign has infinite order. -/
theorem point_infinite (hp : 1 < p) (hl : 1 < l) (hop : Odd p) (hol : Odd l)
    (hc : l ≡ 1 [MOD p-1]) {v : K} (hv : v^2 = (radicand p l:K)) :
    ¬IsOfFinAddOrder (point hp hl hv) := by
  obtain ⟨x,hx,hn⟩ := point_double_negative hp hl hol hc hv
  have hi := infinite_of_doubles (hx.doubles_injective hp hop hn)
  rintro ht
  obtain ⟨n,hn,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  apply hi
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,?_⟩
  rw [← mul_smul,mul_comm,mul_smul,hz,smul_zero]


end OddZeta.V3.Legendre

#lint+ docBlameThm
