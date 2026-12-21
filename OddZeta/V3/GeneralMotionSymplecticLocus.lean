module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticBasis
public import OddZeta.V3.GeneralMotionSymplecticEnumeration
public import OddZeta.V3.GeneralMotionSymplecticRepresentation

/-! # The full similitude locus and its marked words · v3.0.0

Products of similitudes use one common multiplier. The same family
of words works on every compact eigenspace and comparison chart.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp slide Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K V V₀ : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup V₀] [Module ℚ V₀]
    {P₀ : Form ℚ V₀} {P : Form K V}

variable {I : Type} [Fintype I] (b₀ : Basis I ℚ V₀) (b : Basis I K V)

/-- The entire invertible multiplier locus of the fixed form. -/
def Similitudes (P : Form K V) : Set (End K V) :=
  {m | ∃ c : Kˣ, ∀ x y, P.ψ (m x) (m y) = (c : K) * P.ψ x y}

omit [CharZero K] in
/-- The multiplier-one group lies in the full similitude locus. -/
theorem sp_subset (P : Form K V) : Sp P ⊆ Similitudes P := by
  intro m hm
  exact ⟨1,fun x y => by rw [Units.val_one,one_mul,hm]⟩

omit [CharZero K] in
/-- The full similitude locus is closed under composition. -/
theorem sim_mul {m n : End K V} (hm : m ∈ Similitudes P) (hn : n ∈ Similitudes P) :
    m * n ∈ Similitudes P := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨c,hc⟩ := hn
  refine ⟨a*c,fun x y => ?_⟩
  rw [mul_apply_eq_comp,mul_apply_eq_comp,ha,hc,Units.val_mul,mul_assoc]

/-- Label family for all bounded products of matrix entries. -/
abbrev Raw (I : Type) [Fintype I] (N : ℕ) := Period.Powers (I × I) N

/-- The bounded words in the chosen basis with one quadratic multiplier.
The directions x and y are normalized to pairing one when applying the construction. -/
def Form.family [FiniteDimensional K V] (P : Form K V) (b : Basis I K V)
    (x y : V) (N : ℕ) : Words K V (wordDegree (U := I × I) (N := N)) :=
  Words.monomials N (RationalMark.entry b) (P.multiplier x y) (P.regular x y) (P.scale x y)

open scoped Classical

variable [DecidableEq I] [FiniteDimensional K V] [FiniteDimensional ℚ V₀]
    {x₀ y₀ : V₀} {x y : V} {a : K}

omit [CharZero K] in
/-- On the similitude locus right translations by arbitrary compact
matrices are defined on the entire bounded word family. -/
theorem Form.family_shift (h : P.ψ x y = 1) (N : ℕ) (g : End K V) :
    (P.family b x y N).Shift (Similitudes P) g := by
  have sim : ∀ m ∈ Similitudes P, ∃ c : K, ∀ u v, P.ψ (m u) (m v) = c * P.ψ u v := by
    intro m hm
    obtain ⟨c,hc⟩ := hm
    exact ⟨c,hc⟩
  exact P.shift_enum h N (RationalMark.entry b) (RationalMark.separates b) sim g
    (_fin := inferInstance)

namespace RationalMark

/-- Equality of the Gram matrices up to scale supplies the complete
word comparison on all rational symplectic matrices. -/
theorem matches_family (ha : a ≠ 0)
    (gram : ∀ i j, P.ψ (b i) (b j) = a * (P₀.ψ (b₀ i) (b₀ j) : K))
    (h₀ : P₀.ψ x₀ y₀ = 1) (h : P.ψ x y = 1) (N : ℕ)
    (m : End ℚ V₀) (hm : m ∈ Sp P₀) (d : Raw I N) :
    (P.family b x y N).padded d ((ofBasis b₀ b a ha gram).op m) =
      ((P₀.family b₀ x₀ y₀ N).padded d m : K) := by
  let M := ofBasis b₀ b a ha gram
  have hu : P.multiplier x y (operator b₀ b m) = (P₀.multiplier x₀ y₀ m : K) := by
    change P.ψ (M.op m x) (M.op m y) = (P₀.ψ (m x₀) (m y₀) : K)
    rw [M.isometry hm,hm,h₀,h,Rat.cast_one]
  exact Words.match_enum (P₀.regular x₀ y₀) (P₀.scale x₀ y₀) (P.regular x y)
    (P.scale x y) (operator_entry b₀ b m) hu d (_fin := inferInstance)

end RationalMark
end OddZeta.V3.Symplectic

#lint+ docBlameThm
