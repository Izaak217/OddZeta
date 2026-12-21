module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreQuinticResidue
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Tactic.NormNum

/-! # OddZeta.V3.LegendreQuinticFrobenius · v3.0.4

Lift the transposition detected in characteristic two to a Galois
automorphism using a prime above two in the ring of integers.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Quintic

open Polynomial Equiv NumberField

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

/-- A cube of arithmetic Frobenius acts by eighth powers modulo a prime
over two, simultaneously for every algebraic integer of the field. -/
theorem exists_eighth :
    ∃ (P : Ideal (𝓞 K)) (σ : Gal(K/ℚ)), P.IsMaximal ∧ CharP (𝓞 K ⧸ P) 2 ∧
      ∀ x : 𝓞 K, Ideal.Quotient.mk P (σ • x) = (Ideal.Quotient.mk P x)^8 := by
  let q := Ideal.span {((2:ℕ):ℤ)}
  obtain ⟨P, hP, hq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) q
  have hc : Nat.card (ℤ ⧸ P.under ℤ) = 2 := by
    rw [← hq.over]
    exact Int.card_ideal_quot 2
  have hchar : CharP (𝓞 K ⧸ P) 2 := by
    apply ringChar.of_eq
    rw [Ideal.ringChar_quot, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact hc
  have hPne : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := q) (by simp [q]) P
  have := Ideal.finiteQuotientOfFreeOfNeBot P hPne
  have hg := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  have := hg.commutes
  have := hg.isInvariant
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) P
  have hs (x : 𝓞 K) : Ideal.Quotient.mk P (σ • x) = (Ideal.Quotient.mk P x)^2 := by
    have h := hσ.mk_apply x
    rw [hc] at h
    exact h
  refine ⟨P, σ^3, hP, hchar, fun x ↦ ?_⟩
  rw [pow_succ, pow_two, mul_smul, mul_smul, hs, hs, hs, ← pow_mul, ← pow_mul]

variable {K}

omit [NumberField K] [IsGalois ℚ K] in
/-- Every root of the specified polynomial is an algebraic integer. -/
theorem integral_of_quintic {x : K} (hx : x^5 - x - 1 = 0) : IsIntegral ℤ x := by
  refine ⟨X^5 - X - 1, ?_, ?_⟩
  · rw [sub_sub]
    apply monic_X_pow_sub
    rw [degree_add_eq_left_of_degree_lt (by simp), degree_X]
    norm_num
  · simpa using hx

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- In any Galois number field containing the five roots, the Galois
action on those roots contains a transposition. -/
theorem exists_swap (hc : Fintype.card T = 5) (r : T → K) (hr : Function.Injective r)
    (hp : ∀ i, (r i)^5 - r i - 1 = 0) (ρ : Gal(K/ℚ) →* Perm T)
    (ha : ∀ σ i, r (ρ σ i) = σ (r i)) : ∃ σ : Gal(K/ℚ), (ρ σ).IsSwap := by
  obtain ⟨P, σ, hP, hchar, hσ⟩ := exists_eighth K
  let v (i : T) : 𝓞 K := ⟨r i, integral_of_quintic (hp i)⟩
  have hv (i : T) : (v i)^5 - v i - 1 = 0 := by
    apply RingOfIntegers.ext
    simp only [map_sub, map_pow, map_one, map_zero]
    exact hp i
  let f := Ideal.Quotient.mk P
  refine ⟨σ, eighth_isSwap hc (ρ σ) (fun i ↦ f (v i)) ?_ ?_ ?_⟩
  · intro i j hij
    have h := reduce_injective f (hv i) (hv j) hij
    exact hr (congrArg (algebraMap (𝓞 K) K) h)
  · intro i
    simpa only [map_sub, map_pow, map_one, map_zero] using congrArg f (hv i)
  · intro i
    have h : v (ρ σ i) = σ • v i := by
      apply RingOfIntegers.ext
      exact ha σ i
    rw [h]
    exact hσ _

end OddZeta.V3.Legendre.Quintic

#lint+ docBlameThm
