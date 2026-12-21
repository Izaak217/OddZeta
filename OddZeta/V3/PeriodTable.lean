module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodPencils
public import OddZeta.V3.PeriodTensor

import Mathlib.Tactic.Convert

/-! # Compact and path entries in a common table · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Elliptic Finset
variable {F K I A T : Type} [Field F] [Field K] [Algebra F K] [Fintype I] [Fintype A]

/-- An unbounded degree with the indices of the two chosen rows. -/
abbrev Index := Σ n : ℕ, Fin (n+1) × Fin (n+1)

/-- All compact and affine degrees in a finite test. -/
abbrev Mark (I A : Type) := (I → Index) × (A → ℕ)

/-- The value of one compact matrix entry, with dependent indices. -/
def entry (M : Mat K) (i : Index) : K :=
  harmonic i.1 i.2.1.val i.2.2.val M

/-- The products on which the fixed line test will be used. -/
def table (M : I → Mat K) (x : A → K) (a : Mark I A) : K :=
  (∏ i, entry (M i) (a.1 i)) * ∏ j, x j ^ a.2 j

/-- Functions of the marked systems spanned by their homogeneous tests. -/
def entries (F : Type) [Field F] [Algebra F K]
    (M : T → I → Mat K) (x : T → A → K) : Submodule F (T → K) :=
  Submodule.span F (Set.range fun a => fun t => table (M t) (x t) a)

/-- One table entry is always in the span. -/
theorem in_entries (M : T → I → Mat K) (x : T → A → K) (a : Mark I A) :
    (fun t => table (M t) (x t) a) ∈ entries F M x :=
  Submodule.subset_span ⟨a, rfl⟩

/-- Inserting the degree-zero row into every factor yields the unit. -/
theorem unit_entry (M : T → I → Mat K) (x : T → A → K) :
    (1 : T → K) ∈ entries F M x := by
  let a : Mark I A := (fun _ => ⟨0,0,0⟩,fun _ => 0)
  simpa [a, table, entry, harmonic, component, Pi.one_def] using
    (in_entries (F := F) M x a)

/-- All but one of the compact factors. -/
def rest [DecidableEq I] (M : I → Mat K) (x : A → K) (a : Mark I A) (i : I) : K :=
  (∏ j ∈ univ.erase i, entry (M j) (a.1 j)) * ∏ j, x j ^ a.2 j

/-- Splitting out a marked compact column. -/
theorem table_split [DecidableEq I] (M : I → Mat K) (x : A → K) (a : Mark I A) (i : I) :
    table M x a = entry (M i) (a.1 i) * rest M x a i := by
  unfold table rest
  rw [← mul_assoc, mul_prod_erase _ (fun j => entry (M j) (a.1 j)) (mem_univ i)]

/-- The compact degree at a chosen factor varies independently. -/
theorem complete_rest [DecidableEq I] (M : T → I → Mat K) (x : T → A → K)
    (a : Mark I A) (i : I) :
    Complete (entries F M x) (fun t => M t i) (fun t => rest (M t) (x t) a i) := by
  refine complete_of_columns fun N b => ?_
  let z : Index := ⟨b.1.val,b.2⟩
  let a' : Mark I A := (Function.update a.1 i z,a.2)
  convert in_entries (F := F) M x a' using 1
  funext t
  rw [table_split _ _ a' i]
  have he : a'.1 i = z := Function.update_self ..
  rw [he]
  change entry (M t i) z * _ = _
  congr 1
  unfold rest
  congr 1
  refine prod_congr rfl fun j hj => ?_
  simp only [a', Function.update_of_ne (mem_erase.mp hj).1]

/-- Extract one of the permitted components after varying another factor. -/
theorem Complete.extract {W : Submodule F (T → K)} {M : T → Mat K} {u : T → K}
    (h : Complete W M u) (a : Index) :
    (fun t => entry (M t) a * u t) ∈ W := by
  exact h (a.1-a.2.2.val) a.2.2.val (a.1-a.2.1.val)

end OddZeta.V3.Period

#lint+ docBlameThm
