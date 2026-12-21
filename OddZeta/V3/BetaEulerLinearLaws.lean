module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerDimension
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerLinearLaws · v3.0.0

Elementary linear relations and an independent sublist of actual
observations modulo constants.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta Beta.Euler Finset

variable {n : ℕ} {D : Type} [LinearOrder D]
variable {R W : Type*} [Field R] [CharZero R] [AddCommGroup W] [Module R W]


open scoped Classical
variable {ι : Type} {q : ι → ℕ} {J : ι → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

/-- The smaller list obtained by deleting just the middle compact
column and label 1 in each even oriented pair. -/
abbrev LinearSheet (q : ι → ℕ) (J : ι → Type) :=
  (Σ i, J i × Compact (q i)) ⊕
    (Σ i, J i × J i × {k : Slot (q i) // outer k})

/-- Its inclusion in the observed array. -/
def select (q : ι → ℕ) (J : ι → Type) : LinearSheet q J → Sheet q J :=
  Sum.map (fun a => ⟨a.1,a.2.1,a.2.2.val⟩)
    (fun a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.val⟩)

omit [∀ i, LinearOrder (J i)] in
/-- Count of these columns. -/
theorem card_linear_sheet [Fintype ι] [∀ i, Fintype (J i)] (hn : ∀ i, 3 ≤ q i) :
    Fintype.card (LinearSheet q J) =
      ∑ i, 2*((q i-1)/2)*Fintype.card (J i)*(Fintype.card (J i)+1) := by
  classical
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,card_compact,
    ← Fintype.card_congr (outerEquiv (hn i)),Fintype.card_fin,genus]
  ring

/-- The residual linear laws on a sheet. In the quotient by constants
there is no scalar term. -/
inductive LinearLaw {V : Type*} [AddCommGroup V] (x : Sheet q J → V) : V → Prop
  /-- The omitted compact column. -/
  | middle (i : ι) (j : J i) (a : Slot (q i)) (ha : 2*index a = q i) :
      LinearLaw x (firstAt x i j a)
  /-- One equation per ordered pair at each even level. -/
  | oddSum (i : ι) (j l : J i) (he : Even (q i)) :
      LinearLaw x (∑ k ∈ oddRotations (q i), poleAt x i j l k)

omit [∀ i, LinearOrder (J i)] [CharZero R] in
/-- Recovery in any linear space from the selected sublist and the
linear laws, without any reciprocity equation. -/
theorem linear_recover {x : Sheet q J → W} {M : Submodule R W}
    (hr : ∀ u, x (select q J u) ∈ M) (he : ∀ z, LinearLaw x z → z ∈ M)
    (u : Sheet q J) : x u ∈ M := by
  rcases u with ⟨i,j,a⟩|⟨i,j,l,k⟩
  · by_cases ha : 2*index a = q i
    · exact he _ (.middle i j a ha)
    exact hr (.inl ⟨i,j,⟨a,ha⟩⟩)
  by_cases hk : outer k
  · exact hr (.inr ⟨i,j,l,⟨k,hk⟩⟩)
  unfold outer at hk
  have hev := Nat.not_odd_iff_even.mp (fun h => hk (.inl h))
  have hone : index k = 1 := by have := index_bounds k; omega
  refine sum_last (f := poleAt x i j l)
    (mem_odd.mpr (by rw [hone]; exact odd_one)) (he _ (.oddSum i j l hev)) ?_
  intro b _ hb
  have : index b ≠ index k := fun h => hb (index_inj h)
  have := index_bounds b
  exact hr (.inr ⟨i,j,l,⟨b,.inr (by omega)⟩⟩)

omit [∀ i, LinearOrder (J i)] in
/-- The displayed linear laws hold for the array modulo constants. -/
theorem linear_law_zero (H : Ground B q t) {z : ℂ ⧸ constants B}
    (h : LinearLaw (coset B ∘ readAll q t) z) : z = 0 := by
  cases h with
  | middle i j a ha => exact coset_zero.mpr ⟨H.middle i j a ha,rfl⟩
  | oddSum i j l he =>
    change ∑ k ∈ oddRotations (q i), coset B (poleAt (readAll q t) i j l k) = 0
    rw [← map_sum]
    exact coset_zero.mpr ⟨H.oddSum i j l he,rfl⟩

omit [∀ i, LinearOrder (J i)] in
/-- Deleting one entry per linear law preserves the quotient span. -/
theorem linear_selection_span (H : Ground B q t) :
    Submodule.span B (Set.range ((coset B ∘ readAll q t) ∘ select q J)) =
      Submodule.span B (Set.range (coset B ∘ readAll q t)) := by
  apply le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ _))
  rw [Submodule.span_le]
  rintro _ ⟨u,rfl⟩
  refine linear_recover (x := coset B ∘ readAll q t) ?_ ?_ u
  · intro v
    exact Submodule.subset_span ⟨v,rfl⟩
  intro z hz
  rw [linear_law_zero H hz]
  exact Submodule.zero_mem _

/-- The remaining observed entries are themselves linearly independent
modulo constants. -/
theorem linear_selection_independent [Fintype ι] [∀ i, Fintype (J i)]
    (H : Ground B q t) (h : AlgebraicIndependent B (readValues q t)) :
    LinearIndependent B ((coset B ∘ readAll q t) ∘ select q J) := by
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,linear_selection_span H,
    card_linear_sheet H.level,linear_dimension H h]


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
