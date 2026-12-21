module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionPowers
import Mathlib.Tactic.Abel

/-! # The Tate filtration on old coefficient increments · v3.0.0

Each layer in the endomorphism algebra is stable under conjugation.
On its quotient by the next layer the conjugation character is a
single Tate power. A strictly triangular filtration may be refined
one entry at a time to supply this structure.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {Γ K A : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]

/-- Conjugation by a group representation in the old algebra. -/
def adjoint (K : Type) [Field K] {A : Type} [Ring A] [Algebra K A]
    (σ : Γ →* A) (g : Γ) : A →ₐ[K] A where
  toFun a := σ g * a * σ g⁻¹
  map_zero' := by rw [mul_zero, zero_mul]
  map_one' := by rw [mul_one, ← map_mul, mul_inv_cancel, map_one]
  map_add' a b := by rw [mul_add, add_mul]
  map_mul' a b := by
    have hi : σ g⁻¹ * σ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    simp only [mul_assoc]
    rw [← mul_assoc (σ g⁻¹) (σ g), hi, one_mul]
  commutes' t := by
    rw [← Algebra.commutes (R := K), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- Composition of conjugations. -/
theorem adjoint_mul (σ : Γ →* A) (g h : Γ) (a : A) :
    adjoint K σ g (adjoint K σ h a) = adjoint K σ (g*h) a := by
  change σ g * (σ h * a * σ h⁻¹) * σ g⁻¹ = σ (g*h) * a * σ (g*h)⁻¹
  rw [mul_inv_rev, map_mul, map_mul]
  simp only [mul_assoc]

/-- Conjugation by the identity. -/
theorem adjoint_one (σ : Γ →* A) (a : A) : adjoint K σ 1 a = a := by
  change σ 1 * a * σ (1 : Γ)⁻¹ = a
  rw [inv_one, map_one, one_mul, mul_one]

/-- The old coefficient filtration used in the simultaneous closure argument. -/
structure TateLayers (N : Subgroup Γ) (σ : Γ →* A) (τ : Γ →* Kˣ) where
  /-- Number of steps. -/
  depth : ℕ
  /-- The linear spaces of matrix increments. -/
  layer : ℕ → Submodule K A
  /-- These spaces decrease. -/
  down : ∀ d, layer (d+1) ≤ layer d
  /-- No increment remains after the final step. -/
  final : layer depth = ⊥
  /-- On the pure kernel the old action is unipotent. -/
  initial : ∀ h ∈ N, σ h - 1 ∈ layer 0
  /-- Products of positive increments lower the filtration. -/
  mul : ∀ d, ∀ a ∈ layer d, ∀ b ∈ layer 0, a*b ∈ layer (d+1)
  /-- Tate exponent of each successive quotient. -/
  weight : ℕ → ℤ
  /-- The conjugation character modulo the next layer. -/
  graded : ∀ d g, ∀ a ∈ layer d,
    adjoint K σ g a - ((τ g ^ weight d : Kˣ) : K) • a ∈ layer (d+1)

namespace TateLayers

variable {N : Subgroup Γ} {σ : Γ →* A} {τ : Γ →* Kˣ} (T : TateLayers N σ τ)
    {a : A} {d : ℕ}

/-- The filtration is decreasing at arbitrary distances. -/
theorem antitone : Antitone T.layer := antitone_nat_of_succ_le T.down

/-- Every increment lives in the nilpotent space. -/
theorem start (ha : a ∈ T.layer d) : a ∈ T.layer 0 := T.antitone (Nat.zero_le _) ha

/-- Conjugation preserves each layer before reduction to its quotient. -/
theorem stable (ha : a ∈ T.layer d) (g : Γ) : adjoint K σ g a ∈ T.layer d := by
  have h := T.down d (T.graded d g a ha)
  exact (T.layer d).sub_mem_iff_left ((T.layer d).smul_mem _ ha) |>.mp h

/-- Multiplication moves powers strictly deeper. -/
theorem power (ha : a ∈ T.layer d) (k : ℕ) : a^(k+1) ∈ T.layer (d+k) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [pow_succ]
    exact T.mul (d+k) _ ih _ (T.start ha)

/-- Uniform nilpotence of the first layer. -/
theorem nilpotent (ha : a ∈ T.layer d) : a^(T.depth+1) = 0 := by
  have h := T.power (T.start ha) T.depth
  rwa [zero_add, T.final, Submodule.mem_bot] at h

/-- Scalar interpolation acts by the parameter on the graded quotient. -/
theorem rise_mod (ha : a ∈ T.layer d) (t : K) :
    rise T.depth a t - t • a ∈ T.layer (d+1) := by
  rw [rise_split, add_sub_cancel_right]
  apply Submodule.sum_mem
  intro k _
  exact (T.layer (d+1)).smul_mem _ (T.antitone (Nat.add_le_add_left (Nat.succ_pos k) d)
    (T.power ha (k+1)))

/-- Interpolating powers keeps the increment within the same layer. -/
theorem rise_mem (ha : a ∈ T.layer d) (t : K) : rise T.depth a t ∈ T.layer d :=
  ((T.layer d).sub_mem_iff_left ((T.layer d).smul_mem t ha)).mp
    (T.down d (T.rise_mod ha t))

/-- An interpolated inverse scalar cancels the leading conjugation term. -/
theorem cancel (ha : a ∈ T.layer d) (g : Γ) :
    let b := rise T.depth a (-((τ g ^ T.weight d : Kˣ) : K))
    adjoint K σ g a + b + adjoint K σ g a * b ∈ T.layer (d+1) := by
  intro b
  apply (T.layer (d+1)).add_mem _ (T.mul d _ (T.stable ha g) _ (T.start (T.rise_mem ha _)))
  have he := T.rise_mod ha (-((τ g ^ T.weight d : Kˣ) : K))
  rw [neg_smul, sub_neg_eq_add] at he
  have hh := (T.layer (d+1)).add_mem (T.graded d g a ha) he
  rw [sub_eq_add_neg, add_assoc, add_comm (rise _ _ _), ← add_assoc (-_),
    neg_add_cancel, zero_add] at hh
  exact hh

end TateLayers

end OddZeta.V3.Beta

#lint+ docBlameThm
