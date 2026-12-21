module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionFinite
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat

/-! # Regrouping the endpoint vectors by reduced fraction · v3.0.0

Every compact coordinate is indexed by a level, an endpoint, and
a nonzero residue. Its character label is the actual rational number
represented by that residue divided by the level. Thus repeated
fractions, including those coming from different levels, form one
block with all their original endpoint columns.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {Γ K I S : Type} [Group Γ] [Field K] [CommGroup S] {q : I → ℕ} {J : I → Type}

/-- A compact coordinate before regrouping. -/
abbrev Address (q : I → ℕ) (J : I → Type) := Σ i, J i × Slot (q i)

/-- The rational rotation label, allowing imprimitive residues. -/
def ratio {n : ℕ} (r : Slot n) : ℚ := (index r : ℚ) / n

/-- Equal labels at a fixed level have equal residues. -/
theorem ratio_injective {n : ℕ} : Function.Injective (@ratio n) := by
  intro a b h
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (((index_bounds a).1.trans (index_bounds a).2).ne')
  have he : index a = index b := Nat.cast_injective (R := ℚ) (div_left_inj₀ hn |>.mp h)
  exact Fin.ext (Nat.add_right_cancel he)

/-- The reduced denominator always divides the original level. -/
theorem ratio_den {n : ℕ} (a : Slot n) : (ratio a).den ∣ n := by
  have he : ratio a = Rat.divInt (index a : ℤ) (n : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]
    rfl
  rw [he]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

/-- The fraction associated to an actual endpoint coordinate. -/
def fraction (u : Address q J) : ℚ := ratio u.2.2

/-- Distinct reduced fractions in the selected rows. -/
abbrev Fractions (q : I → ℕ) (J : I → Type) := Set.range (fraction (q := q) (J := J))

/-- The reduced label of an actual column. -/
def label (u : Address q J) : Fractions q J := ⟨fraction u,u,rfl⟩

/-- All endpoint columns belonging to precisely one reduced fraction. -/
abbrev Copies (a : Fractions q J) := {u : Address q J // label u = a}

/-- The regrouping is a linear equivalence, with no change of any entry. -/
def regroup (K : Type) [Field K] (q : I → ℕ) (J : I → Type) :
    First K q J ≃ₗ[K] (∀ a : Fractions q J, Copies a → K) where
  toFun v _ u := v u.val.1 u.val.2.1 u.val.2.2
  invFun f i j k := f (label ⟨i,j,k⟩) ⟨⟨i,j,k⟩,rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext a u
    rcases u with ⟨u,rfl⟩
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The line-character input, stated on the concrete endpoint columns.
Equality and distinction are both at the level of reduced fractions. -/
structure Characters (π : Γ →* S) (τ : Γ →* Kˣ) (p : Γ → First K q J) where
  /-- The pure character of one marked rotation eigenline. -/
  line : ∀ i, Slot (q i) → Γ →* Kˣ
  /-- All these lines are in the chosen pure image. -/
  pure : ∀ g ∈ π.ker, ∀ i r, line i r g = 1
  /-- Character equality agrees exactly with equality of the rational labels. -/
  same : ∀ i r j s, line i r = line j s ↔ ratio r = ratio s
  /-- Arithmetic distinction from every Tate power, including the unit. -/
  nonTate : ∀ i r, ∀ k : ℤ, ∃ g, line i r g ≠ τ g ^ k
  /-- The linear action in the marked compact coordinates. -/
  motion : ∀ g h i j r, p (g*h) i j r = p g i j r + line i r g * p h i j r

namespace Characters

variable {π : Γ →* S} {τ : Γ →* Kˣ} {p : Γ → First K q J} (D : Characters π τ p)

/-- Pick any actual column to evaluate the common character of a fraction. -/
def χ (a : Fractions q J) : Γ →* Kˣ :=
  let u := Classical.choose a.property
  D.line u.1 u.2.2

/-- The compact character is independent of the occurrence chosen. -/
theorem χ_eq (a : Fractions q J) (u : Copies a) :
    D.χ a = D.line u.val.1 u.val.2.2 := by
  apply (D.same _ _ _ _).mpr
  exact (Classical.choose_spec a.property).trans (congrArg Subtype.val u.property).symm

/-- The actual compact action in equal-character blocks. -/
def split : Split π τ p (Copies (q := q) (J := J)) where
  E := regroup K q J
  χ := D.χ
  pure g hg a := D.pure g hg _ _
  unequal a k := D.nonTate _ _ k
  distinct a b hab := by
    by_contra hn
    apply hab
    apply Subtype.ext
    have he : D.χ a = D.χ b := by
      apply MonoidHom.ext
      intro g
      exact of_not_not (fun h => hn ⟨g,h⟩)
    exact (Classical.choose_spec a.property).symm.trans
      (((D.same _ _ _ _).mp he).trans (Classical.choose_spec b.property))
  crossed g h a j := by
    rw [D.χ_eq a j]
    exact D.motion g h _ _ _

end Characters

end OddZeta.V3.Beta

#lint+ docBlameThm
