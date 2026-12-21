module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodMotion
public import OddZeta.V3.PeriodSlice
public import OddZeta.V3.PeriodClearing
public import OddZeta.V3.EllipticLombardo



/-! # From arithmetic markings to the joint period table · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Elliptic
open scoped Classical

variable {Γ K I : Type} [Group Γ] [Field K] [Fintype I]
    {J : I → Type} [∀ i, LinearOrder (J i)] [∀ i, Fintype (J i)]

/-- The orbit on a compact tensor and an affine symmetric power. -/
def geometricRow (ρ : Action Γ K I) (c : Γ → Block K J) (z : Γ → Centre K J)
    (N : ℕ) (g : Γ) (j : Slice I (Affine J) N) : K :=
  table (fun i => point (ρ i g)) (readAffine (c g) (z g)) (code j)

/-- Spanning on every finite restriction and with every solvable
coefficient image held fixed. -/
theorem geometric_orbit [CharZero K] [Infinite K] {ρ : Action Γ K I}
    {c : Γ → Block K J} {z : Γ → Centre K J}
    (hc : Crossed ρ c) (hz : Lifted ρ c z)
    (ho : OpenImage ρ) (hi : KummerIndependent ρ c) (N : ℕ) :
    RelativeOrbit (geometricRow ρ c z N) := by
  intro S _ _ σ H hH
  obtain ⟨he,ht⟩ := motions hc ho hi σ H hH
  exact cyclic_cut (H := σ.ker ⊓ H)
    (v := fun g (j : Box I (Affine J) N) =>
      table (fun i => point (ρ i g)) (readAffine (c g) (z g)) (embed j))
    (orbit_total hc hz he ht N) (fun j => ∑ a, (j.2 a).val ≤ N)

variable {F : Type} [Field F] [Algebra F ℂ]

/-- A finite geometric input for one list. The ground field may be
enlarged separately for each test. No independence of periods appears
in these data. -/
structure GeometricTest (M : I → Mat ℂ) (x : Affine J → ℂ) (N : ℕ)
    (d : Slice I (Affine J) N → F) where
  /-- Arithmetic group over the common field of definition. -/
  G : Type
  /-- Group structure. -/
  [group : Group G]
  /-- Realization and presentation theory for this field. -/
  R : RowTheory G ℚ_[2]
  /-- Closure under binary tensor products. -/
  pair : PairClosed R
  /-- Cleared old coefficients. -/
  old : Clearing R d
  /-- Marked compact actions. -/
  ρ : Action G ℚ_[2] I
  /-- Compact displacement of each marked path. -/
  c : G → Block ℚ_[2] J
  /-- Normalized central displacements. -/
  z : G → Centre ℚ_[2] J
  /-- Lombardo's finite-index input. -/
  absolute : Lombardo ρ
  /-- Compatible division-point markings. -/
  marked : Markings ρ c
  /-- The pairing law in the marked puncture basis. -/
  lift : Lifted ρ c z
  /-- Arithmetic frame on the selected symmetric power. -/
  tr : Transport (geometricRow ρ c z N)
  /-- The finite row and its actual period entries occur together. -/
  comparison : R.presented (Slice I (Affine J) N)
    (geometricRow ρ c z N) (table M x ∘ code)
  /-- The only numerical independence test. -/
  fixed : R.FixedLine

/-- Use compatible marked tests at all finite levels. -/
theorem joint_table (M : I → Mat ℂ) (x : Affine J → ℂ)
    (data : ∀ N (d : Slice I (Affine J) N → F), Nonempty (GeometricTest M x N d)) :
    LinearIndependent F (table M x) := by
  apply of_slices
  intro N
  rw [Fintype.linearIndependent_iff]
  intro d hd
  obtain ⟨D⟩ := data N d
  let := D.group
  exact zero_by_clearing D.fixed D.pair D.comparison D.tr
    (geometric_orbit D.marked.crossed D.lift D.absolute.openImage D.marked.independent N) D.old hd

end OddZeta.V3.Period

#lint+ docBlameThm
