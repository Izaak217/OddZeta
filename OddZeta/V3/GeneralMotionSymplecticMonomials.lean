module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticWords
public import OddZeta.V3.GeneralMotionSymplecticSpace
import Mathlib.Tactic.Ring
public import OddZeta.V3.PeriodFibre
public import OddZeta.V3.FrobeniusParity

/-! # The raw bounded matrix word family · v3.0.0

A single chosen family of linear matrix coordinates and one
quadratic multiplier give the exact homogeneous word data for
both parity groups.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic


open Module
open scoped Classical
open GeneralMotion (Regular PolynomialMap)
open Period (Powers moments)

variable {K V U : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype U]
    {N : ℕ}

/-- Degree of a bounded raw word before homogenization. -/
def wordDegree (j : Powers U N) := ∑ a, (j.val a).val

/-- All bounded products of the given matrix coefficients. -/
def Words.monomials (N : ℕ) (entry : U → End K V →ₗ[K] K)
    (mu : End K V → K) (reg : Regular mu)
    (scale : ∀ (a : K) m, mu (a • m) = a^2 * mu m) :
    Words K V (wordDegree (U := U) (N := N)) where
  word j m := moments N (fun i => entry i m) j
  mu := mu
  regular j := by
    apply Regular.prod Finset.univ (fun i (m : End K V) => entry i m ^ (j.val i).val)
    intro i _
    exact (Regular.linear (entry i)).pow _
  scale j a m := by
    simp only [moments,map_smul,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,wordDegree]
  mu_regular := reg
  mu_scale := scale

/-- A linear marking of matrix entries transports bounded products as well. -/
theorem moment_cast [CharZero K] (x : U → ℚ) (j : Powers U N) :
    moments N (fun i => (x i : K)) j = (moments (K := ℚ) N x j : K) := by
  change (∏ i, (algebraMap ℚ K (x i)) ^ (j.val i).val) =
    algebraMap ℚ K (∏ i, x i ^ (j.val i).val)
  rw [map_prod]
  exact Finset.prod_congr rfl fun _ _ => (map_pow _ _ _).symm

namespace Form

variable (P : Form K V)

/-- The multiplier polynomial in one normalized pair of compact directions. -/
def multiplier (x y : V) (m : End K V) : K := P.ψ (m x) (m y)

/-- The pairing provides normalized directions whenever it is nonzero. -/
theorem unit_pair : ∃ x y, P.ψ x y = 1 := by
  obtain ⟨x,y,h⟩ := P.nonzero
  exact ⟨x,(P.ψ x y)⁻¹ • y,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h]⟩

/-- The quadratic formula reads the prescribed multiplier on every similitude. -/
theorem multiplier_eq {x y : V} (h : P.ψ x y = 1) {m : End K V} {a : K}
    (hm : ∀ u v, P.ψ (m u) (m v) = a * P.ψ u v) : P.multiplier x y m = a := by
  rw [multiplier,hm,h,mul_one]

/-- The multiplier is regular in every linear marking. -/
theorem regular [FiniteDimensional K V] (x y : V) : Regular (P.multiplier x y) := by
  let eval (v : V) : End K V →ₗ[K] V :=
    { toFun m := m v
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact ((PolynomialMap.linear (eval x)).pair (PolynomialMap.linear (eval y)) P.ψ) LinearMap.id

/-- Scaling the matrix scales the multiplier quadratically. -/
theorem scale (x y : V) (a : K) (m : End K V) :
    P.multiplier x y (a • m) = a^2 * P.multiplier x y m := by
  simp only [multiplier,LinearMap.smul_apply,map_smul,smul_eq_mul]
  ring

end Form

/-- The same matrix entries and multiplier determine the padded comparison
on every bounded word, as required in both marked realizations. -/
theorem Words.monomials_match [CharZero K] {V₀ : Type} [AddCommGroup V₀] [Module ℚ V₀]
    {e₀ : U → End ℚ V₀ →ₗ[ℚ] ℚ} {e : U → End K V →ₗ[K] K}
    {μ₀ : End ℚ V₀ → ℚ} {μ : End K V → K}
    (h₀ : Regular μ₀) (s₀ : ∀ (a : ℚ) m, μ₀ (a • m) = a^2 * μ₀ m)
    (h : Regular μ) (s : ∀ (a : K) m, μ (a • m) = a^2 * μ m)
    {m₀ : End ℚ V₀} {m : End K V} (he : ∀ i, e i m = (e₀ i m₀ : K))
    (hμ : μ m = (μ₀ m₀ : K)) (j : Powers U N) :
    (Words.monomials N e μ h s).padded j m =
      ((Words.monomials N e₀ μ₀ h₀ s₀).padded j m₀ : K) := by
  simp only [Words.padded,Words.monomials,he,hμ,moment_cast,Rat.cast_mul]
  exact congrArg (fun t => t * _) (map_pow (algebraMap ℚ K) _ _).symm
end OddZeta.V3.Symplectic

#lint+ docBlameThm
