module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerLabels
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerMonomials · v3.0.0

Linear independence of the retained variables, the complementary
products and one. No zero-frequency duplicates are counted.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta Beta.Euler Finset

variable {n : ℕ} {D : Type} [LinearOrder D]
variable {R W : Type*} [Field R] [CharZero R] [AddCommGroup W] [Module R W]

variable {ι : Type} {q : ι → ℕ} {J : ι → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

open MvPolynomial

/-- Exponents of one, all retained linear entries and all complementary
quadratic products in the polynomial ring. -/
def exponents : Option (LinearList q J) → (Affine q J →₀ ℕ)
  | none => 0
  | some (.inl a) => Finsupp.single a 1
  | some (.inr u) => Finsupp.single (upper u) 1 + Finsupp.single (lower u) 1

/-- Distinct ordered-pair labels give distinct quadratic monomials. -/
theorem products_injective (u v : Quadratic q J)
    (h : exponents (some (.inr u)) = exponents (some (.inr v))) : u = v := by
  classical
  have he : upper u = upper v := by
    by_contra hn
    have hv := congrArg (fun f : Affine q J →₀ ℕ => f (upper u)) h
    simp [exponents,Ne.symm hn,
      Ne.symm (upper_ne_lower u u),Ne.symm (upper_ne_lower u v)] at hv
  simp only [exponents,he,add_right_inj] at h
  exact pair_injective (Prod.ext he (Finsupp.single_left_injective one_ne_zero h))

/-- Constants, linear terms and quadratic terms have distinct degree,
and no two entries of the same degree collide. -/
theorem exponents_injective :
    Function.Injective (exponents (q := q) (J := J)) := by
  rintro (_|(a|u)) (_|(b|v)) h
  all_goals have he := congrArg Finsupp.degree h
  all_goals simp [exponents] at he
  · rfl
  · exact congrArg (fun s => some (Sum.inl s)) (Finsupp.single_left_injective one_ne_zero h)
  exact congrArg (fun s => some (Sum.inr s)) (products_injective _ _ h)

/-- Values of the same monomials in an augmented list containing one. -/
def augmented (q : ι → ℕ) (t : ∀ i, J i → ℝ) : Option (LinearList q J) → ℂ
  | none => 1
  | some l => linearValues q t l

/-- Ordinary evaluation of each monomial agrees with the augmented list. -/
theorem exponents_eval (B : IntermediateField ℚ ℂ) (u : Option (LinearList q J)) :
    aeval (readValues q t) (monomial (exponents u) (1:B)) = augmented q t u := by
  rcases u with _|(a|u)
  · rw [exponents,monomial_zero',map_one,map_one]
    rfl
  · exact aeval_X _ a
  rw [exponents,monomial_add_single,pow_one,map_mul,aeval_X]
  change aeval (readValues q t) (X (upper u) : MvPolynomial (Affine q J) B) *
    readValues q t (lower u) = _
  rw [aeval_X]
  rfl

/-- The displayed monomials and the constant are independent. -/
theorem augmented_independent (h : AlgebraicIndependent B (readValues q t)) :
    LinearIndependent B (augmented q t) := by
  let f : MvPolynomial (Affine q J) B →ₐ[B] ℂ := aeval (readValues q t)
  have hi := ((basisMonomials (Affine q J) B).linearIndependent.comp
    exponents exponents_injective).map' f.toLinearMap
      (LinearMap.ker_eq_bot.mpr h)
  convert hi using 1
  ext u
  exact (exponents_eval B u).symm


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
