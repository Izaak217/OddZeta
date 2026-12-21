module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionProjection

/-! # From primitive point independence to all first displacements · v3.0.0

The arithmetic input uses one compact marking for each level and
one primitive point module for each occurring denominator. A norm
with push-pull connects each occurrence to its selected primitive
line. Only separation in the forward direction is an input from
the character test. The reverse direction follows from the norms.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open scoped Classical

variable {Γ K I S : Type} [Group Γ] [Field K] [Algebra ℚ_[2] K] [CommGroup S]
    {q : I → ℕ} {J : I → Type} {π : Γ →* S} {τ : Γ →* Kˣ}
    {P : ∀ i, Polarization K (q i)} {p : Γ → First K q J}

/-- The projection data and the individual line tests, before assuming
any independence of the projected points or their Kummer displacements. -/
structure Arithmetic (π : Γ →* S) (τ : Γ →* Kˣ)
    (P : ∀ i, Polarization K (q i)) (p : Γ → First K q J) where
  /-- The selected levels are positive. -/
  positive : ∀ i, 0 < q i
  /-- The original compact systems and endpoint division markings. -/
  M : ∀ i, Compact Γ (P i) (fun g => p g i)
  /-- The projected point list for every primitive denominator. -/
  A : Factors Γ K q J
  /-- The embedding of the primitive factor corresponding to a reduced label. -/
  selected : ∀ a, Fin (A (denominator a)).n
  /-- Each occurrence projects to this line under the covering norm. -/
  proj : ∀ a (u : Copies a),
    Projection (M u.val.1) (A (denominator a)) u.val.2.1
      (copiesEquiv positive a u) u.val.2.2 (selected a)
  /-- Compact characters belong to the chosen pure image. -/
  pure : ∀ g ∈ π.ker, ∀ i r, (M i).B.χ r g = 1
  /-- The binary character test excludes equal characters at unequal fractions. -/
  separate : ∀ i r j s, (M i).B.χ r = (M j).B.χ s → ratio r = ratio s
  /-- The same lines are distinct from every integral Tate power. -/
  nonTate : ∀ i r, ∀ k : ℤ, ∃ g, (M i).B.χ r g ≠ τ g ^ k

namespace Arithmetic

variable (D : Arithmetic π τ P p)

/-- The primitive character indexed by a reduced fraction. -/
def χ (a : Fractions q J) : Γ →* Kˣ :=
  (D.A (denominator a)).B.χ (D.selected a)

/-- Every occurrence has this same primitive character by push-pull. -/
theorem same (a : Fractions q J) (u : Copies a) :
    D.χ a = (D.M u.val.1).B.χ u.val.2.2 := (D.proj a u).N.same

/-- Equality of the characters on actual path columns is equivalent
to equality of their reduced fractions, including repeated levels. -/
theorem same_iff (u v : Address q J) :
    (D.M u.1).B.χ u.2.2 = (D.M v.1).B.χ v.2.2 ↔ fraction u = fraction v := by
  refine ⟨D.separate _ _ _ _,fun h => ?_⟩
  have hv : label v = label u := Subtype.ext h.symm
  exact (D.same (label u) ⟨u,rfl⟩).symm.trans (D.same (label u) ⟨v,hv⟩)

/-- One representative used only to read the scalar of a character. -/
def occurrence (a : Fractions q J) : Copies a :=
  ⟨Classical.choose a.property,Subtype.ext (Classical.choose_spec a.property)⟩

/-- The character decomposition with the actual column ordering restored. -/
def split : Split π τ p (Copies (q := q) (J := J)) where
  E := regroup K q J
  χ := D.χ
  pure g hg a := by
    rw [D.same a (occurrence a)]
    exact D.pure g hg _ _
  unequal a k := by
    rw [D.same a (occurrence a)]
    exact D.nonTate _ _ k
  distinct a b hab := by
    by_contra hn
    have he : D.χ a = D.χ b := by
      apply MonoidHom.ext
      intro g
      exact of_not_not (fun h => hn ⟨g,h⟩)
    apply hab
    have hh := (D.same a (occurrence a)).symm.trans (he.trans (D.same b (occurrence b)))
    have hp : label (occurrence a).val = label (occurrence b).val :=
      Subtype.ext (D.separate _ _ _ _ hh)
    exact (occurrence a).property.symm.trans (hp.trans (occurrence b).property)
  crossed g h a u := by
    rw [D.same a u]
    exact (D.M _).crossed g h _ _

/-- All endpoint columns on a single primitive eigenline with their
geometric division lifts and their determined changes of origin. -/
def comparison (a : Fractions q J) :
    (D.A (denominator a)).Comparison (copiesEquiv D.positive a) (D.χ a)
      (fun g => regroup K q J (p g) a) where
  z g u := (D.proj a u).z g
  lifts k u := (D.proj a u).lift k
  i := D.selected a
  same := rfl
  scale u := (D.proj a u).N.scale
  nz u := (D.proj a u).N.scale_ne
  shift u := -((D.proj a u).N.scale * (D.M u.val.1).shift u.val.2.1 u.val.2.2)
  read g u := (D.proj a u).read g

variable [Fintype I] [∀ i, Fintype (J i)] [CharZero K]

/-- The actual endpoint displacements are independent modulo
coboundaries within every character block. -/
theorem independent (hA : ∀ d, (D.A d).Independent) : D.split.Independent := by
  intro a b u h
  exact (D.A (denominator a)).nonsplit (hA _) (copiesEquiv D.positive a).injective
    (D.comparison a) b u h

/-- All first directions survive on the full pure kernel. -/
theorem span (hA : ∀ d, (D.A d).Independent) : Split.firstSpan K π p = ⊤ :=
  D.split.kernel_top (D.independent hA)

end Arithmetic
end OddZeta.V3.Beta

#lint+ docBlameThm
