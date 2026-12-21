module

import Batteries.Tactic.Lint
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Module.PID
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The finite-generation deduction in weights above one · v3.0.0

This file isolates the input from the motivic spectral sequence. A term
of degree (i,n) denotes the integral motivic group in cohomological
degree i and twist n. The rational and finite-coefficient comparisons,
the cycle range, convergence and finite generation of the abutment
are external. Survival of the required term and finite generation of
that term follow below.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Motivic

/-- An abelian group in one of the page entries. -/
structure GroupData where
  /-- Underlying group. -/
  carrier : Type
  /-- Additive law. -/
  [group : AddCommGroup carrier]

attribute [instance] GroupData.group

instance : CoeSort GroupData Type := ⟨GroupData.carrier⟩

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- A quotient of a submodule. -/
def Subquotient (M N : Type) [AddCommGroup M] [AddCommGroup N] : Prop :=
  ∃ U : Submodule ℤ M, ∃ q : U →ₗ[ℤ] N, Function.Surjective q

/-- Subquotients inherit finite generation over the integers. -/
theorem Subquotient.finite (h : Subquotient M N) [Module.Finite ℤ M] : Module.Finite ℤ N := by
  obtain ⟨U, q, hq⟩ := h
  exact Module.Finite.of_surjective q hq

/-- Every subquotient of a zero group is zero. -/
theorem Subquotient.vanish (h : Subquotient M N) [Subsingleton M] : Subsingleton N := by
  obtain ⟨U, q, hq⟩ := h
  constructor
  intro x y
  obtain ⟨u, rfl⟩ := hq x
  obtain ⟨v, rfl⟩ := hq y
  rw [Subsingleton.elim u v]

/-- A torsion element must vanish if there is no prime torsion. -/
theorem all_primes (h : ∀ p : ℕ, p.Prime → ∀ x : M, p • x = 0 → x = 0)
    (x : M) (n : ℕ) (hn : 0 < n) (he : n • x = 0) : x = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn' : n = 1
    · simpa only [hn', one_smul] using he
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd hn'
    have hk' : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hk; omega)
    have hlt : k < n := by
      rw [hk]
      exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hk')
    rw [hk, mul_smul] at he
    exact ih k hlt hk' (h p hp _ he)

/-- Input for the coefficient sequence at one integral term. The group
in cohomological degree i−1 with finite coefficients maps to this term
by the connecting homomorphism. -/
structure Term (i n : ℤ) where
  /-- The integral group. -/
  B : GroupData
  /-- Cycle range and weight zero. -/
  range : n < 0 ∨ n < i ∨ (n = 0 ∧ i ≠ 0) → Subsingleton B
  /-- Vanishing after rationalization in positive even K-degree. -/
  rational : 0 < n → i ≤ n → 0 < 2*n-i → Even (2*n-i) →
    ∀ x : B, ∃ d : ℕ, 0 < d ∧ d • x = 0
  /-- The finite-coefficient group one degree lower. -/
  C : ∀ p : ℕ, p.Prime → GroupData
  /-- The connecting map. -/
  delta : ∀ p hp, C p hp →ₗ[ℤ] B
  /-- Exactness at the integral term for multiplication by p. -/
  exact : ∀ p hp, ∀ x : B, p • x = 0 → ∃ y, delta p hp y = x
  /-- Finite comparison and the cohomological dimension bound over
  a totally imaginary number field. -/
  dimension : 0 < n → i-1 ≤ n → (i-1 < 0 ∨ 3 ≤ i-1) →
    ∀ p hp, Subsingleton (C p hp)

namespace Term

/-- The off-diagonal groups met by the two differentials vanish. -/
theorem vanish {i n : ℤ} (D : Term i n) (hi : i ≤ -2 ∨ 4 ≤ i)
    (hp : 0 < 2*n-i) (he : Even (2*n-i)) : Subsingleton D.B := by
  by_cases h : n < 0 ∨ n < i ∨ (n = 0 ∧ i ≠ 0)
  · exact D.range h
  have hn : 0 < n := by omega
  have hin : i ≤ n := by omega
  have ht (p : ℕ) (hpr : p.Prime) (x : D.B) (hx : p • x = 0) : x = 0 := by
    obtain ⟨y, hy⟩ := D.exact p hpr x hx
    have hs := D.dimension hn (by omega) (by omega) p hpr
    rw [← hy, Subsingleton.elim y 0, map_zero]
  have hz (x : D.B) : x = 0 := by
    obtain ⟨d, hd, hdx⟩ := D.rational hn hin hp he x
    exact all_primes ht x d hd hdx
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Term

/-- At the distinguished bidegree (1−w,−w) the incoming and outgoing
differentials on page r have the following source and target terms. -/
structure Page (w r : ℕ) (M N : Type) [AddCommGroup M] [AddCommGroup N] where
  /-- Source on the second page. -/
  left : Term (2-2*(r : ℤ)) ((w : ℤ)-r+1)
  /-- Target on the second page. -/
  right : Term (2*(r : ℤ)) ((w : ℤ)+r-1)
  /-- Actual source on page r. -/
  L : GroupData
  /-- Actual target on page r. -/
  R : GroupData
  /-- Earlier pages compute a subquotient at the source. -/
  subL : Subquotient left.B L
  /-- Earlier pages compute a subquotient at the target. -/
  subR : Subquotient right.B R
  /-- Incoming differential. -/
  incoming : L →ₗ[ℤ] M
  /-- Outgoing differential. -/
  outgoing : M →ₗ[ℤ] R
  /-- Passing from cycles to their classes on the next page. -/
  classes : outgoing.ker →ₗ[ℤ] N
  /-- Every class comes from a cycle. -/
  onto : Function.Surjective classes
  /-- Zero classes are boundaries. -/
  exact : ∀ x, classes x = 0 → ∃ y, incoming y = x.val

variable {w r : ℕ}

namespace Page

variable (D : Page w r M N)

/-- Both differentials vanish on every page from the second onwards. -/
theorem sides (hw : 1 < w) (hr : 2 ≤ r) : Subsingleton D.L ∧ Subsingleton D.R := by
  have hl := D.left.vanish (Or.inl (by omega)) (by omega) ⟨w, by ring⟩
  have hr' := D.right.vanish (Or.inr (by omega)) (by omega) ⟨(w : ℤ)-1, by ring⟩
  exact ⟨D.subL.vanish, D.subR.vanish⟩

/-- The distinguished entry survives each page without a quotient loss. -/
def next (hw : 1 < w) (hr : 2 ≤ r) : M ≃ₗ[ℤ] N := by
  obtain ⟨hl, hr'⟩ := D.sides hw hr
  let f : M →ₗ[ℤ] D.outgoing.ker :=
    LinearMap.id.codRestrict _ (fun x => LinearMap.mem_ker.mpr (Subsingleton.elim _ _))
  refine LinearEquiv.ofBijective (D.classes.comp f) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y, hy⟩ := D.exact (f x) hx
    rw [Subsingleton.elim y 0, map_zero] at hy
    exact hy.symm
  · intro y
    obtain ⟨x, hx⟩ := D.onto y
    exact ⟨x.val, hx⟩

end Page

/-- External page structure and convergence at one motivic degree. -/
structure Sequence (w : ℕ) (B : Type) [AddCommGroup B] where
  /-- Groups in bidegree (1−w,−w). -/
  page : ℕ → GroupData
  /-- The integral motivic H¹ group occurs on the second page. -/
  initial : B ≃ₗ[ℤ] page 2
  /-- The actual page differentials and their homology. -/
  step : ∀ r, 2 ≤ r → Page w r (page r) (page (r+1))
  /-- The odd algebraic K-group in degree 2w−1. -/
  abutment : GroupData
  /-- Finite generation of the K-group over the number field for w>1. -/
  finiteK : 1 < w → Module.Finite ℤ abutment
  /-- The stabilized term is a subquotient of the abutment. -/
  converges : ∃ r, 2 ≤ r ∧ Subquotient abutment (page r)

namespace Sequence

variable (D : Sequence w M)

/-- Transport of the integral group to any page in its stable range. -/
theorem toPage (hw : 1 < w) (r : ℕ) (hr : 2 ≤ r) : Nonempty (M ≃ₗ[ℤ] D.page r) := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨D.initial⟩
  | succ r hr ih =>
    obtain ⟨e⟩ := ih
    exact ⟨e.trans ((D.step r hr).next hw hr)⟩

include D in
/-- Finite generation at twist w>1 follows from the page data. -/
theorem finite (hw : 1 < w) : Module.Finite ℤ M := by
  obtain ⟨r, hr, h⟩ := D.converges
  have hK := D.finiteK hw
  have hp := h.finite
  obtain ⟨e⟩ := D.toPage hw r hr
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

end Sequence

end OddZeta.V3.Character.Motivic

#lint+ docBlameThm

