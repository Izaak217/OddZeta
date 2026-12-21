module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientFiniteness
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientSelectorGrid · v3.0.0

Application of the finite selector theorem to the original forward
filter. Each occurrence of an interior factor has its own index during
the proof. The final statements use the original multiplicity function.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s : ℕ}

/-- Indexing each copy of a repeated interior factor. -/
abbrev Copies (S : Finset ι) (d : ι → ℕ) := Σ i : S, Fin (d i.val)

/-- The polynomial of the forward filter in the original coefficient ring. -/
theorem copies_filter (S : Finset ι) (r d : ι → ℕ) (x : ι → F) (h : ℕ) :
    product (fun i : Copies S d => r i.1.val) (fun i => x i.1.val ^ h) =
      (gridWeights S r d x h).reverse := by
  rw [product, grid_forward, Fintype.prod_sigma]
  simp only [prod_const, card_univ, Fintype.card_fin]
  exact S.prod_attach (fun i => (1 - C (x i ^ h) * X ^ r i) ^ d i)

/-- Finiteness stated at the original indices (b,h), allowing b=0. -/
theorem selectors_grid (D : Source ℂ) (hs : 4 ≤ s)
    (hx : ∀ i ∈ S, 0 < x i) (hx' : ∀ i ∈ S, x i < 1)
    (hsep : Separating s (fun i : Copies S d => x i.1.val) (fun i => r i.1.val)) :
    Set.Finite {p : ℕ × ℕ | Odd p.2 ∧ Selects D s (p.1 + 1) p.2
      (gridWeights S r d (fun i => (x i : ℂ)) p.2).reverse} := by
  have hf := selectors_finite D hs (fun i => hx _ i.1.property)
    (fun i => hx' _ i.1.property) hsep
  apply (hf.image (fun p => (p.1 - 1, p.2))).subset
  rintro ⟨b,h⟩ ⟨ho, he⟩
  refine ⟨(b + 1, h), ⟨ho, ?_⟩, rfl⟩
  rw [← copies_filter] at he
  exact he

/-- Arbitrary positive rational points need only a nonempty interior list. -/
theorem selectors_points (D : Source ℂ) (hs : 4 ≤ s) (hne : S.Nonempty)
    (hx : ∀ i ∈ S, 0 < x i) (hx' : ∀ i ∈ S, x i < 1) (hd : ∀ i ∈ S, 0 < d i) :
    Set.Finite {p : ℕ × ℕ | Odd p.2 ∧ Selects D s (p.1 + 1) p.2
      (gridWeights S (fun _ => 1) d (fun i => (x i : ℂ)) p.2).reverse} := by
  obtain ⟨i, hi⟩ := hne
  have : Nonempty (Copies S d) := ⟨⟨⟨i, hi⟩, ⟨0, hd i hi⟩⟩⟩
  apply selectors_grid D hs hx hx'
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun j : Copies S d => x j.1.val) univ_nonempty
  exact .inl ⟨k, odd_one, rational_triangular (fun i => hx _ i.1.property)
    (hx' _ k.1.property) (fun i => hk i (mem_univ _))⟩

/-- A positive reciprocal prime power lies in the open unit interval. -/
theorem prime_interval {N : ℕ → ℕ} {p : ℕ} (hp : Nat.Prime p) (hn : 0 < N p) :
    0 < primePoint ℚ N p ∧ primePoint ℚ N p < 1 := by
  have hq : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hx : (1 : ℚ) < (p : ℚ) ^ N p := one_lt_pow₀ hq hn.ne'
  exact ⟨inv_pos.mpr (zero_lt_one.trans hx), inv_lt_one_of_one_lt₀ hx⟩

/-- Full grids of prime orbits have the required separating mode for
every choice of positive lengths and multiplicities. -/
theorem prime_separating {S : Finset ℕ} {r d N : ℕ → ℕ} (hne : S.Nonempty)
    (hp : ∀ i ∈ S, Nat.Prime i) (hn : ∀ i ∈ S, 0 < N i)
    (hr : ∀ i ∈ S, 0 < r i) (hd : ∀ i ∈ S, 0 < d i) (s : ℕ) :
    Separating s (fun i : Copies S d => primePoint ℚ N i.1.val) (fun i => r i.1.val) := by
  have ht : ∀ m (k : Copies S d), Triangular m (fun i : Copies S d =>
      primePoint ℚ N i.1.val) (fun i => r i.1.val) k :=
    fun _ k => prime_triangular (p := fun i : Copies S d => i.1.val)
      (fun i => hp _ i.1.property) (fun i => hn _ i.1.property) k
  by_cases ho : ∃ k : Copies S d, Odd (r k.1.val)
  · obtain ⟨k, hk⟩ := ho
    exact .inl ⟨k, hk, ht _ k⟩
  obtain ⟨p, hP⟩ := hne
  let k : Copies S d := ⟨⟨p, hP⟩, ⟨0, hd p hP⟩⟩
  exact .inr ⟨fun i => Nat.not_odd_iff_even.mp (fun h => ho ⟨i, h⟩), k, hr p hP, ht _ k⟩

/-- Finiteness for the actual forward prime-grid polynomial, without
excluding mixtures of even and odd orbit lengths. -/
theorem selectors_primes {S : Finset ℕ} {r d N : ℕ → ℕ} (D : Source ℂ) (hs : 4 ≤ s)
    (hne : S.Nonempty) (hp : ∀ i ∈ S, Nat.Prime i) (hn : ∀ i ∈ S, 0 < N i)
    (hr : ∀ i ∈ S, 0 < r i) (hd : ∀ i ∈ S, 0 < d i) :
    Set.Finite {p : ℕ × ℕ | Odd p.2 ∧ Selects D s (p.1 + 1) p.2
      (gridWeights S r d (primePoint ℂ N) p.2).reverse} := by
  have he := selectors_grid D hs (x := primePoint ℚ N)
    (fun i hi => (prime_interval (hp i hi) (hn i hi)).1)
    (fun i hi => (prime_interval (hp i hi) (hn i hi)).2)
    (prime_separating hne hp hn hr hd s)
  have hx : (fun i => (primePoint ℚ N i : ℂ)) = primePoint ℂ N := by
    funext i
    simp [primePoint]
  rwa [hx] at he

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
