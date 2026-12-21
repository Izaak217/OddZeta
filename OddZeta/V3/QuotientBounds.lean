module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientTransfer
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientBounds · v3.0.0

Lower bounds for finite recovery from genuine coefficients.
All targets and the coefficient field may be arbitrary. Only the
theorems on sharpness use algebraic independence.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {ι τ F : Type} [Field F] [CharZero F] [Algebra F ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s n b h : ℕ}


open IntermediateField

variable {A B : F[X]} {z : τ → ℂ}

/-- Arithmetic admissibility for arbitrary finite index sets. -/
theorem step_iff (S : Finset ι) (r : ι → ℕ) (h : ℕ) :
    h.Coprime (2 * ∏ i ∈ S, r i) ↔ Odd h ∧ ∀ i ∈ S, h.Coprime (r i) := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.coprime_prod_right_iff]

/-- Every progression of actual coefficients has a limit at every
index, even before imposing any admissibility on the step. -/
theorem Regular.limits (g : Regular s S r d x) (A B : F[X]) (b h : ℕ) :
    ∃ V : ℕ → ℂ, InfiniteSamples s S r d (fun i => (x i : F)) A B b h V := by
  obtain ⟨U,T,he⟩ := split_multiplier (g.cast_disk F) s r d B
  choose L R _ _ ht using fun j => prefix_measure g.lengths (g.cast_nonzero F)
    (g.cast_original F) g.depth (g.cast_disk F) g.order he A (b + j*h)
  exact ⟨_,ht⟩

/-- Any observed finite window is the corresponding initial segment
of the full sequence of coefficient limits. -/
theorem Observed.extend {v : Fin n → ℂ} (hv : Observed s S r d x A B b h v)
    (g : Regular s S r d x) :
    ∃ V : ℕ → ℂ, InfiniteSamples s S r d (fun i => (x i : F)) A B b h V ∧
      ∀ j, v j = V j.val := by
  obtain ⟨V,hV⟩ := g.limits A B b h
  refine ⟨V,hV,?_⟩
  unfold InfiniteSamples at hV
  rw [cast_grid] at hV
  exact fun j => tendsto_nhds_unique (hv j) (hV j.val)

/-- Rational recovery from finitely many samples passes to the entire
progression, without taking any extra limits of rational functions. -/
theorem Recovers.extend (hrec : Recovers s S r d x A B z b h n)
    (g : Regular s S r d x) :
    ∃ V : ℕ → ℂ, InfiniteSamples s S r d (fun i => (x i : F)) A B b h V ∧
      ∀ i, z i ∈ adjoin F (Set.range V) := by
  obtain ⟨v,hv,hm⟩ := hrec
  obtain ⟨V,hV,he⟩ := hv.extend g
  have hle : adjoin F (Set.range v) ≤ adjoin F (Set.range V) := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    exact subset_adjoin F _ ⟨j.val,(he j).symm⟩
  exact ⟨V,hV,fun i => hle (hm i)⟩

variable [Fintype τ]

/-- The sharp condition on a step remains necessary even when the
entire infinite progression is granted to the decoder. -/
theorem Listed.necessary (l : Listed s S r d x z) (g : Regular s S r d x)
    (hz : AlgebraicIndependent F z) {V : ℕ → ℂ}
    (hV : InfiniteSamples s S r d (fun i => (x i : F)) A B b h V)
    (hm : ∀ i, z i ∈ adjoin F (Set.range V)) :
    h.Coprime (2 * ∏ i ∈ S, r i) := by
  obtain ⟨i,hi⟩ := l.pi
  apply (step_iff S r h).mpr
  refine necessary_step g.lengths (g.cast_nonzero F) (g.cast_original F)
    g.depth g.positive (g.cast_disk F) g.order hV hz l.card hm ?_
  rw [← hi]
  exact hm i

/-- A finite successful window must have admissible step and at
least R entries. This counts generators, not a linear rank. -/
theorem Recovers.lower (hrec : Recovers s S r d x A B z b h n)
    (g : Regular s S r d x) (l : Listed s S r d x z)
    (hz : AlgebraicIndependent F z) :
    h.Coprime (2 * ∏ i ∈ S, r i) ∧ Width s S r d ≤ n := by
  obtain ⟨_,hV,hm⟩ := hrec.extend g
  refine ⟨l.necessary g hz hV hm,?_⟩
  obtain ⟨v,_,hv⟩ := hrec
  simpa only [Fintype.card_fin, l.card] using WindowField.count hz v hv

/-- Equality at R implies the exact optimality test used by both the
finite-origin and the moving-step obstructions. -/
theorem Recovers.optimal (hrec : Recovers s S r d x A B z b h (Width s S r d))
    (g : Regular s S r d x) (l : Listed s S r d x z)
    (hz : AlgebraicIndependent F z) :
    (b,h) ∈ EulerWindow.optimal s S r d (fun i => (x i : F)) A B := by
  have hh := ((step_iff S r h).mp (hrec.lower g l hz).1).1
  obtain ⟨v,hv,hm⟩ := hrec
  let e := (Fintype.equivFinOfCardEq l.card).symm
  refine ⟨hh,v,z ∘ e,?_,hz.comp e e.injective,fun j => hm (e j),?_⟩
  · unfold Samples
    rw [cast_grid]
    exact hv
  obtain ⟨i,hi⟩ := l.pi
  rw [← hi]
  exact hm i

/-- At every step there is a failure in each short block of origins,
independent of the algebraic size of the chosen fixed multipliers. -/
theorem Listed.block_failure (l : Listed s S r d x z) (g : Regular s S r d x)
    (hz : AlgebraicIndependent F z) (A B : F[X]) (a h : ℕ) :
    ∃ i : Fin s, ∃ t : Fin 3,
      ¬Recovers s S r d x A B z (a+(4*i.val+t.val)) h (Width s S r d) := by
  obtain ⟨i,t,ht⟩ := Origins.not_all_optimal g.lengths (g.cast_nonzero F)
    (g.cast_original F) g.depth (g.cast_disk F) g.order A B a h
  exact ⟨i,t,fun hrec => ht (hrec.optimal g l hz)⟩


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
