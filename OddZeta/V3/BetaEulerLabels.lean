module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerSheet
public import OddZeta.V3.LevelMotionCounts
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerLabels · v3.0.0

An ordered pair of endpoints and a low exponent label each
quadratic product exactly once, even on the diagonal.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta Beta.Euler Finset

variable {n : ℕ} {D : Type} [LinearOrder D]
variable {R W : Type*} [Field R] [CharZero R] [AddCommGroup W] [Module R W]

variable {ι : Type} {q : ι → ℕ} {J : ι → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

/-- A product with its high exponent on the first endpoint and its low
exponent on the second. There is no ordering restriction on the endpoints. -/
abbrev Quadratic (q : ι → ℕ) (J : ι → Type) :=
  Σ i, J i × J i × Fin (genus (q i))

/-- Indices for a basis modulo constants. -/
abbrev LinearList (q : ι → ℕ) (J : ι → Type) [∀ i, LinearOrder (J i)] :=
  Affine q J ⊕ Quadratic q J

/-- Upper-half address of a product. -/
def upper (u : Quadratic q J) : Affine q J :=
  .inl ⟨u.1,u.2.1,opposite (low u.2.2.2)⟩

/-- Lower-half address of a product. -/
def lower (u : Quadratic q J) : Affine q J :=
  .inl ⟨u.1,u.2.2.1,low u.2.2.2⟩

/-- The two compact halves are disjoint even across levels and endpoints. -/
theorem upper_ne_lower (u v : Quadratic q J) : upper u ≠ lower v := by
  rcases u with ⟨i,j,l,a⟩
  rcases v with ⟨i',j',l',a'⟩
  intro h
  obtain ⟨rfl,h⟩ := Sigma.mk.inj (Sum.inl.inj h)
  have he : opposite (low a) = low a' := congrArg Prod.snd (eq_of_heq h)
  have hu : (Sum.inr a : Fin (genus (q i)) ⊕ Fin (genus (q i))) = Sum.inl a' :=
    (twoHalves (q i)).injective he
  cases hu

/-- Two addresses together uniquely identify the product. -/
theorem pair_injective : Function.Injective
    (fun u : Quadratic q J => (upper u,lower u)) := by
  rintro ⟨i,j,l,a⟩ ⟨i',j',l',a'⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨rfl,h₁⟩ := Sigma.mk.inj (Sum.inl.inj h₁)
  obtain ⟨_,h₂⟩ := Sigma.mk.inj (Sum.inl.inj h₂)
  obtain ⟨rfl,_⟩ := Prod.mk.inj (eq_of_heq h₁)
  obtain ⟨rfl,he⟩ := Prod.mk.inj (eq_of_heq h₂)
  have he' : a = a' := Fin.ext (congrArg (fun b => b.val.val) he)
  subst a'
  rfl

/-- Read linear and quadratic entries from the same retained array. -/
def linearValues (q : ι → ℕ) (t : ∀ i, J i → ℝ) :
    LinearList q J → ℂ :=
  Sum.elim (readValues q t) (fun u => readValues q t (upper u) * readValues q t (lower u))

/-- Exact length of the proposed basis. -/
theorem card_linear [Fintype ι] [∀ i, Fintype (J i)] (hn : ∀ i, 3 ≤ q i) :
    Fintype.card (LinearList q J) =
      ∑ i, 2*((q i-1)/2)*Fintype.card (J i)*(Fintype.card (J i)+1) := by
  rw [Fintype.card_sum,card_affine hn,Fintype.card_sigma,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,genus]
  ring


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
