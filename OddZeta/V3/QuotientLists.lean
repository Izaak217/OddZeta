module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientUniformAll
public import OddZeta.V3.QuotientFiniteOrigins
public import OddZeta.V3.WindowNecessary
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientLists · v3.0.0

Canonical lists of exactly R targets. The algebraic-independence
hypothesis will refer to these lists themselves, without including the
redundant critical entries at powers of pi.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {ι τ F : Type} [Field F] [CharZero F] [Algebra F ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s n b h : ℕ}


/-- Admissible data for a grid of rational points. Separation is allowed
to depend on the step. The examples below have it at every positive step. -/
structure Regular (s : ℕ) (S : Finset ι) (r d : ι → ℕ) (x : ι → ℚ) : Prop where
  /-- The pole order exceeds one. -/
  order : 1 < s
  /-- At least one interior orbit is present. -/
  nonempty : S.Nonempty
  /-- Positive orbit lengths. -/
  lengths : ∀ i ∈ S, 0 < r i
  /-- No trivial interior factors. -/
  positive : ∀ i ∈ S, 0 < d i
  /-- The required weights stay positive. -/
  depth : ∀ i ∈ S, d i ≤ s
  /-- All interior orbits avoid zero. -/
  nonzero : ∀ i ∈ S, x i ≠ 0
  /-- Every point lies strictly inside the unit disk. -/
  disk : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1
  /-- Distinct orbits do not collide under any admissible step. -/
  separate : ∀ h, h.Coprime (2 * ∏ i ∈ S, r i) → Separated S r x h

/-- Exact natural number of interior coordinates is positive. -/
theorem Regular.total (g : Regular s S r d x) : 0 < ∑ i ∈ S, r i * d i :=
  sum_pos (fun i hi => Nat.mul_pos (g.lengths i hi) (g.positive i hi)) g.nonempty

/-- Original separation is included because one is always admissible. -/
theorem Regular.original (g : Regular s S r d x) : Separated S r x 1 :=
  g.separate 1 (Nat.coprime_one_left _)

/-- One index for pi, one for each noncritical circle value, and all
residues and layers of every interior orbit. -/
abbrev Index (s : ℕ) (S : Finset ι) (r d : ι → ℕ) :=
  Option (Fin s ⊕ Interior S r d)

/-- The concrete index type has exactly R members. -/
theorem index_card (s : ℕ) (S : Finset ι) (r d : ι → ℕ) :
    Fintype.card (Index s S r d) = Width s S r d := by
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, interior_card]

/-- The noncritical circle value of positive weight k. -/
def conductor (k : ℕ) : ℂ :=
  if k = 1 then (Real.log 2 : ℂ) else if Even k then (beta k : ℂ) else riemannZeta k

/-- Canonical list for complete rational shift grids. The extra index
stands for pi, the left indices for C₁ through Cₛ. -/
def shiftList (s : ℕ) (S : Finset ι) (r d : ι → ℕ) (x : ι → ℚ) :
    Index s S r d → ℂ
  | none => (Real.pi : ℂ)
  | some (.inl j) => conductor (j.val+1)
  | some (.inr ⟨i,t,j⟩) => Lerch.phi (x i : ℂ) (s-j.val) (((t.val : ℝ)+1)/r i)

/-- Canonical list at rational points, with unscaled polylogarithms. -/
def pointList (s : ℕ) (I : Finset ℚ) (d : ℚ → ℕ) :
    Index s I (fun _ => 1) d → ℂ
  | none => (Real.pi : ℂ)
  | some (.inl j) => conductor (j.val+1)
  | some (.inr ⟨i,_,j⟩) => Lerch.li (i.val : ℂ) (s-j.val)

/-- A list of the correct length containing pi whose values are among
the outputs of the explicit rational construction. -/
structure Listed [Fintype τ] (s : ℕ) (S : Finset ι) (r d : ι → ℕ) (x : ι → ℚ)
    (z : τ → ℂ) : Prop where
  /-- Number of independent entries when the list is independent. -/
  card : Fintype.card τ = Width s S r d
  /-- The list includes pi itself. -/
  pi : (Real.pi : ℂ) ∈ Set.range z
  /-- Passage from the complete list to the prescribed coordinates. -/
  extract : ∀ E, Targets E S r d x s → ∀ i, z i ∈ E

/-- Both parities give the desired noncritical coordinate. -/
theorem CircleTargets.conductor_mem {E : Subfield ℂ} (ht : CircleTargets E s) (j : Fin s) :
    conductor (j.val + 1) ∈ E := by
  unfold conductor
  split
  · exact ht.2.1
  split
  · exact ht.2.2.1 _ (Nat.succ_pos _) j.isLt
  exact ht.2.2.2 _ (by omega) j.isLt

/-- The explicit reconstruction supplies the complete shift list. -/
theorem listed_shifts (s : ℕ) (S : Finset ι) (r d : ι → ℕ) (x : ι → ℚ) :
    Listed s S r d x (shiftList s S r d x) := by
  refine ⟨index_card ..,⟨none,rfl⟩,?_⟩
  rintro E ht (_|j)
  · exact ht.1.1
  rcases j with j|⟨i,t,j⟩
  · exact ht.1.conductor_mem j
  exact ht.2 i i.property t.val t.isLt j.val j.isLt

/-- The explicit reconstruction supplies the complete point list. -/
theorem listed_points (s : ℕ) (I : Finset ℚ) (d : ℚ → ℕ) :
    Listed s I (fun _ => 1) d id (pointList s I d) := by
  refine ⟨index_card ..,⟨none,rfl⟩,?_⟩
  rintro E ht (_|j)
  · exact ht.1.1
  rcases j with j|⟨i,t,j⟩
  · exact ht.1.conductor_mem j
  exact ht.points.2 i i.property j.val j.isLt


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
