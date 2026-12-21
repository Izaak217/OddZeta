module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerOrbits
public import OddZeta.V3.BetaEulerChoice
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerPairs · v3.0.0

Odd orbit blocks indexed by unordered pairs of endpoints in even
degree. The distinguished omission is the orbit of label one.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion.Selection

open Beta Set
open scoped Classical




variable {n : ℕ} {D : Type} [LinearOrder D]
variable {I : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

open Beta.Euler

/-- One ordered representative of each unordered pair at an even
level, diagonals included. -/
abbrev EvenPair (q : I → ℕ) (J : I → Type) [∀ i, LinearOrder (J i)] :=
  Σ i, {z : J i × J i // z.1 ≤ z.2 ∧ Even (q i)}

/-- An ordered array entry for this pair. -/
def entry (m : EvenPair q J) (k : Slot (q m.1)) : ArrayPole q J :=
  ⟨m.1,m.2.val.1,m.2.val.2,k⟩

/-- The complete list of odd-index orbits for the pair. -/
def oddBlock (m : EvenPair q J) : Set (Orbit q J) :=
  {r | ∃ k ∈ oddRotations (q m.1), canonical (entry m k) = r}

/-- Distinct pairs have disjoint lists, even for the fixed orbits. -/
theorem block_unique (m n : EvenPair q J) (r : Orbit q J)
    (hm : r ∈ oddBlock m) (hn : r ∈ oddBlock n) : m = n := by
  rcases m with ⟨i,⟨⟨a,b⟩,h₁,h₂⟩⟩
  rcases n with ⟨j,⟨⟨c,d⟩,h₃,h₄⟩⟩
  obtain ⟨k,_,hk⟩ := hm
  obtain ⟨l,_,hl⟩ := hn
  have h := (canonical_eq_iff _ _).mp (hk.trans hl.symm)
  dsimp only [entry,transpose,Beta.reverse] at h
  rcases h with h|h
  · cases h
    rfl
  cases h
  have he := le_antisymm h₁ h₃
  cases he
  rfl

/-- The first nontrivial rotation. -/
def firstLabel (hn : 3 ≤ n) : Slot n := ⟨0,by omega⟩

/-- The one unrecorded orbit in each even pair. -/
def missing (hq : ∀ i, 3 ≤ q i) (m : EvenPair q J) : Orbit q J :=
  canonical (entry m (firstLabel (hq m.1)))

/-- Each omitted orbit belongs to the corresponding odd block. -/
theorem missing_mem (hq : ∀ i, 3 ≤ q i) (m : EvenPair q J) :
    missing hq m ∈ oddBlock m :=
  ⟨firstLabel (hq m.1),mem_odd.mpr odd_one,rfl⟩

/-- Every orbit other than these omitted ones occurs in the retained
basis of the full algebraic independence theorem. -/
theorem outside_valid (hq : ∀ i, 3 ≤ q i) (r : Orbit q J)
    (hr : r ∉ Set.range (missing hq)) : Valid (q r.val.1) r.val.2 := by
  have h := r.property
  rcases r with ⟨⟨i,a,b,k⟩,h'⟩
  dsimp only [Preferred] at h
  change Valid (q i) (a,b,k)
  rcases h with h|⟨rfl,h⟩
  · refine .inl ⟨h,?_⟩
    change Odd (q i) ∨ 2 ≤ index k
    rcases Nat.even_or_odd (q i) with he|ho
    · right
      by_contra! hk
      have hi : firstLabel (hq i) = k := by
        apply index_inj
        change 1 = index k
        have := index_bounds k
        omega
      apply hr
      refine ⟨⟨i,⟨(a,b),h.le,he⟩⟩,?_⟩
      unfold missing
      dsimp only [entry]
      rw [hi]
      exact canonical_self (⟨⟨i,a,b,k⟩,h'⟩ : Orbit q J)
    exact .inl ho
  refine .inr ⟨rfl,?_⟩
  rcases h with h|⟨he,h⟩
  · exact .inl h
  refine .inr ⟨he,h,?_⟩
  change index k + 1 < q i
  by_contra! hk
  have hi : firstLabel (hq i) = Beta.opposite k := by
    apply index_inj
    change 1 = index (Beta.opposite k)
    have := index_bounds k
    have := Beta.index_opposite k
    omega
  apply hr
  refine ⟨⟨i,⟨(a,a),le_rfl,he⟩⟩,?_⟩
  unfold missing
  dsimp only [entry]
  rw [hi]
  exact (canonical_transpose (⟨i,a,a,k⟩ : ArrayPole q J)).trans (canonical_self (⟨⟨i,a,a,k⟩,h'⟩ : Orbit q J))


end OddZeta.V3.LevelMotion.Selection

#lint+ docBlameThm
