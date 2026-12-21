module

import Batteries.Tactic.Lint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Ring

/-! # Multiplication of generalized Frobenius sequences · v3.0.0

The shift on all sequences has independent generalized eigenspaces.
The product of two generalized eigenvectors has eigenvalue the
product of the eigenvalues. This replaces any choice of Jordan
basis in the extraction of the parity element.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Frobenius

variable {K : Type} [Field K]

/-- Shift a scalar sequence by one step. -/
def shift (K : Type) [Field K] : Module.End K (ℕ → K) where
  toFun x n := x (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The shift minus the scalar of an eigenvalue. -/
def delta (a : K) : Module.End K (ℕ → K) := shift K - a • 1

/-- The sequences annihilated by some power of the shift minus a. -/
abbrev waves (a : K) := (shift K).maxGenEigenspace a

/-- Membership in this generalized eigenspace by finite differences. -/
theorem mem_waves {a : K} {x : ℕ → K} :
    x ∈ waves a ↔ ∃ m : ℕ, (delta a ^ m) x = 0 :=
  Module.End.mem_maxGenEigenspace _ _ _

/-- One difference may always be put back. -/
theorem of_delta {a : K} {x : ℕ → K} (hx : delta a x ∈ waves a) : x ∈ waves a := by
  obtain ⟨m,hm⟩ := mem_waves.mp hx
  exact mem_waves.mpr ⟨m+1,by rw [pow_succ,mul_apply_eq_comp,hm]⟩

/-- Product rule for the difference operators at distinct eigenvalues. -/
theorem delta_mul (a b : K) (x y : ℕ → K) :
    delta (a*b) (x*y) = delta a x * delta b y +
      b • (delta a x * y) + a • (x * delta b y) := by
  funext n
  change x (n+1) * y (n+1) - a*b*(x n*y n) =
    (x (n+1)-a*x n)*(y (n+1)-b*y n) +
    b*((x (n+1)-a*x n)*y n) + a*(x n*(y (n+1)-b*y n))
  ring

/-- Induction on the two generalized eigenvector orders. -/
theorem product_aux (a b : K) (x y : ℕ → K) (m n : ℕ)
    (hx : (delta a ^ m) x = 0) (hy : (delta b ^ n) y = 0) : x*y ∈ waves (a*b) := by
  induction m generalizing x n y with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hx
    rw [hx,zero_mul]
    exact Submodule.zero_mem _
  | succ m im =>
    rw [pow_succ,mul_apply_eq_comp] at hx
    induction n generalizing y with
    | zero =>
      rw [pow_zero,one_apply_eq_self] at hy
      rw [hy,mul_zero]
      exact Submodule.zero_mem _
    | succ n ih =>
      have hd : (delta b ^ n) (delta b y) = 0 := by
        rw [pow_succ,mul_apply_eq_comp] at hy
        exact hy
      apply of_delta
      rw [delta_mul]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (im _ _ n hx hd) (Submodule.smul_mem _ b (im _ _ _ hx hy)))
        (Submodule.smul_mem _ a (ih _ hd))

/-- Products of generalized scalar waves preserve the product eigenvalue. -/
theorem product {a b : K} {x y : ℕ → K} (hx : x ∈ waves a) (hy : y ∈ waves b) :
    x*y ∈ waves (a*b) := by
  obtain ⟨m,hm⟩ := mem_waves.mp hx
  obtain ⟨n,hn⟩ := mem_waves.mp hy
  exact product_aux a b x y m n hm hn

end Frobenius
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
