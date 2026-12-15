module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveLeaf
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveEuler · v0.3.1

Pass from finite sets of primes to all edges and the Euler product.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Filter
open scoped Topology

variable {ι ξ : Type} {G : Finset (ι × ι)} {S : Finset Nat.Primes}
    {T : Finset (ι → ℤ)}

/-- The graph restrictions on a signed row. -/
def accepted (G : Finset (ι × ι)) (z : ι → ℤ) : Prop :=
  ∀ e ∈ G, Nat.Coprime (z e.1).natAbs (z e.2).natAbs

/-- The actual finite set of graph-admissible rows. -/
def survivors (G : Finset (ι × ι)) (T : Finset (ι → ℤ)) : Finset (ι → ℤ) := by
  classical
  exact T.filter (accepted G)

/-- Membership in the sifted set. -/
theorem mem_survivors {z : ι → ℤ} : z ∈ survivors G T ↔ z ∈ T ∧ accepted G z := by
  classical
  exact mem_filter

/-- Coprimality is equivalent to having no bad prime. -/
theorem accepted_iff {z : ι → ℤ} : accepted G z ↔ ∀ p, ¬ marked G p z := by
  constructor
  · rintro h p ⟨e,he,h₁,h₂⟩
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p.val,p.2, Int.natCast_dvd.mp h₁,
      Int.natCast_dvd.mp h₂⟩) (h e he)
  · intro h e he
    by_contra hc
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact h ⟨p,hp⟩ ⟨e,he,Int.natCast_dvd.mpr h₁, Int.natCast_dvd.mpr h₂⟩

/-- Finite sieves over the complement of S eventually give the same
row set as the full graph. Only finitely many rows are tested here. -/
theorem eventually_survivors (h : ∀ z ∈ T, ∀ p ∈ S, ¬ marked G p z) :
    ∀ᶠ P : Finset {p : Nat.Primes // p ∉ S} in atTop,
      node G (P.image Subtype.val) ∅ T = survivors G T := by
  classical
  have he : ∀ᶠ P : Finset {p : Nat.Primes // p ∉ S} in atTop,
      ∀ z ∈ T, (∀ p ∈ P.image Subtype.val, ¬ marked G p z) → accepted G z := by
    rw [eventually_all_finset]
    intro z hz
    by_cases ha : accepted G z
    · exact Eventually.of_forall fun _ _ => ha
    have hm : ∃ p, marked G p z := by
      by_contra! hn
      exact ha (accepted_iff.mpr hn)
    obtain ⟨p,hp⟩ := hm
    let r : {p : Nat.Primes // p ∉ S} := ⟨p,fun hs => h z hz p hs hp⟩
    filter_upwards [eventually_ge_atTop ({r} : Finset {p : Nat.Primes // p ∉ S})] with P hP
    exact fun hu => (hu p (mem_image.mpr ⟨r,hP (mem_singleton_self _),rfl⟩) hp).elim
  filter_upwards [he] with P hP
  ext z
  rw [mem_node,events_empty,mem_survivors]
  exact ⟨fun hz => ⟨hz.1,hP z hz.1 hz.2⟩,
    fun hz => ⟨hz.1,fun p _ => accepted_iff.mp hz.2 p⟩⟩

variable [Fintype ι] [DecidableEq ι]

/-- The Euler factor from the primes outside S. -/
def graphFactor (G : Finset (ι × ι)) (S : Finset Nat.Primes) : ℝ :=
  ∏' p : {p : Nat.Primes // p ∉ S}, (1 - delta G p.val)

/-- The finite products of good proportions converge to the coefficient. -/
theorem good_tendsto (hG : ∀ e ∈ G, e.1 ≠ e.2) (S : Finset Nat.Primes) :
    Tendsto (fun P : Finset {p : Nat.Primes // p ∉ S} => good G (P.image Subtype.val))
      atTop (𝓝 (graphFactor G S)) := by
  classical
  have he := (euler_product hG {p : Nat.Primes | p ∉ S}).1.hasProd
  refine (show Tendsto (fun P : Finset {p : Nat.Primes // p ∉ S} =>
    ∏ p ∈ P, (1-delta G p.val)) atTop (𝓝 (graphFactor G S)) from he).congr ?_
  intro P
  unfold good
  rw [prod_image (Subtype.val_injective.injOn)]

/-- The limiting graph factor lies in the unit interval and is nonzero. -/
theorem graphFactor_bounds (hG : ∀ e ∈ G, e.1 ≠ e.2) (S : Finset Nat.Primes) :
    0 < graphFactor G S ∧ graphFactor G S ≤ 1 :=
  ⟨(euler_product hG {p : Nat.Primes | p ∉ S}).2,
    le_of_tendsto (good_tendsto hG S) (Eventually.of_forall fun _ => good_le _ _)⟩

variable [Fintype ξ] [DecidableEq ξ] {A : ξ → ι → ℤ}
    {d : ι → ℕ} {L K : ℕ} {a V : ℝ}

/-- The infinite-prime estimate after imposing the graph on every row. -/
theorem all_primes (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (ha : 0 < a) (ha' : a ≤ 1) (hL : 0 < L)
    (h : LatticeBounds G T A d L K V)
    (hd : ∀ p : Nat.Primes, p ∉ S → ∀ i, ¬ p.val ∣ d i)
    (hl : ∀ z ∈ T, ∀ p ∈ S, ¬ marked G p z) :
    |((survivors G T).card:ℝ) - graphFactor G S * T.card| * L ≤
      V * (L:ℝ)^a * (1 + 2*(tailCost G.card (Fintype.card ξ) K:ℝ) + mass G a) *
        Real.exp (mass G a) := by
  have ht := ((tendsto_const_nhds (x := ((survivors G T).card:ℝ))).sub
    ((good_tendsto hG S).mul_const (T.card:ℝ))).abs.mul_const (L:ℝ)
  apply le_of_tendsto ht
  filter_upwards [eventually_survivors hl] with P hP
  rw [← hP]
  refine finite_sieve hG ha ha' hL h ?_
  intro p hp
  obtain ⟨r,_,rfl⟩ := mem_image.mp hp
  exact hd _ r.2

end OddZeta.GraphSieve
end

#lint+ docBlameThm
