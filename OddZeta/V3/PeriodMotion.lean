module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodRegular



/-! # The full row orbit from the elliptic displacement argument · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Elliptic Finset

variable {K I : Type} [Field K] {J : I → Type} [∀ i, LinearOrder (J i)]

/-- Two initial entries per path followed by the upper triangular pole entries. -/
abbrev Affine (J : I → Type) [∀ i, LinearOrder (J i)] :=
  (Σ i, J i) ⊕ (Σ i, J i) ⊕ (Σ i, Triangle (J i))

/-- Read both path vectors and normalized central coordinates. -/
def readAffine (x : Block K J) (z : Centre K J) : Affine J → K :=
  Sum.elim (fun j => (x j.1 j.2).1)
    (Sum.elim (fun j => (x j.1 j.2).2) (fun j => z j.1 j.2))

omit [Field K] in
/-- Every list of path and central entries occurs. -/
theorem read_surjective (y : Affine J → K) :
    ∃ x : Block K J, ∃ z : Centre K J, readAffine x z = y := by
  refine ⟨(fun i j => (y (.inl ⟨i,j⟩), y (.inr (.inl ⟨i,j⟩)))),
    (fun i j => y (.inr (.inr ⟨i,j⟩))), ?_⟩
  funext a
  rcases a with j | j | j <;> rfl

/-- Vary the path vectors on an affine line. -/
theorem block_line (z : Centre K J) (j : Affine J) :
    LineTest K (fun x => readAffine x z j) := by
  rcases j with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · exact LineTest.first i j
  · exact LineTest.second i j
  · exact LineTest.const _

/-- Vary the pole entries on an affine line. -/
theorem centre_line (x : Block K J) (j : Affine J) :
    LineTest K (fun z => readAffine x z j) := by
  rcases j with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · exact LineTest.const _
  · exact LineTest.const _
  · exact LineTest.entry (J := fun k => Triangle (J k)) i j

variable [Fintype I] [∀ i, Fintype (J i)] [CharZero K] [Infinite K]

/-- A tested identity on the arithmetic orbit extends to the entire
finite table. The conclusion includes the empty family of paths. -/
theorem orbit_total {Γ : Type} [Group Γ] {ρ : Action Γ K I}
    {c : Γ → Block K J} {z : Γ → Centre K J} {L : Subgroup Γ}
    (hc : Crossed ρ c) (hz : Lifted ρ c z) (he : Elementary ρ L)
    (ht : translations ρ c L = ⊤) (N : ℕ) :
    Submodule.span K (Set.range fun g : L => fun j : Box I (Affine J) N =>
      table (fun i => point (ρ i g.val)) (readAffine (c g.val) (z g.val)) (embed j)) = ⊤ := by
  classical
  rw [total_iff]
  intro d h
  let f := fun (M : I → Mat K) (x : Block K J) (u : Centre K J) =>
    ∑ j, d j * table M (readAffine x u) (embed j)
  have hM (x u) : Regular (fun M => f M x u) :=
    Regular.sum univ (fun j M => d j * table M (readAffine x u) (embed j))
      (fun j _ => (Regular.const _).mul (table_regular (embed j) _))
  have hX (M u) : LineTest K (fun x => f M x u) :=
    LineTest.sum univ (fun j x => d j * table M (readAffine x u) (embed j))
      (fun j _ => (LineTest.const _).mul
        (table_line (embed j) M (fun x => readAffine x u) (block_line u)))
  have hU (M x) : LineTest K (f M x) :=
    LineTest.sum univ (fun j u => d j * table M (readAffine x u) (embed j))
      (fun j _ => (LineTest.const _).mul (table_line (embed j) M (readAffine x) (centre_line x)))
  apply (total_iff _).mp (full_box (K := K) N) d
  rintro ⟨M,y⟩
  obtain ⟨x,u,rfl⟩ := read_surjective y
  exact joint_density hc hz he ht hM hX hU (fun g hg => h ⟨g,hg⟩)
    (fun i => (M i).val) (fun i => (M i).property) x u

end OddZeta.V3.Period

#lint+ docBlameThm
