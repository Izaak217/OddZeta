module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticRegular
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Roots

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The two marked rows of each symmetric power · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period

open Elliptic Polynomial Finset

variable {K : Type} [Field K]

/-- Evaluation of a two-entry column against the row (1,t). -/
def pencil (c : K × K) : K[X] := C c.1 + X * C c.2

/-- A matrix coefficient of the symmetric power, indexed by the column
multiplicities and the exponent of the row parameter. -/
def component (r s k : ℕ) (A : Mat K) : K :=
  ((pencil A.1)^r * (pencil A.2)^s).coeff k

/-- Uniform indexing by degree, the number of top-row selections, and
the number of second-column selections. -/
def harmonic (n b j : ℕ) (A : Mat K) : K :=
  component (n-j) j (n-b) A

/-- Multiplying by one marked column, at constant order. -/
theorem pencil_zero (c : K × K) (p : K[X]) :
    (pencil c * p).coeff 0 = c.1 * p.coeff 0 := by
  simp [pencil, add_mul, mul_assoc]

/-- Multiplying by one marked column at positive order. -/
theorem pencil_succ (c : K × K) (p : K[X]) (k : ℕ) :
    (pencil c * p).coeff (k+1) = c.1 * p.coeff (k+1) + c.2 * p.coeff k := by
  simp [pencil, add_mul, mul_assoc]

/-- A change of scale on the matrix multiplies the homogeneous coefficient
by the corresponding power of that scale. -/
theorem component_scale (a : K) (A : Mat K) (r s k : ℕ) :
    component r s k (a • A) = a^(r+s) * component r s k A := by
  have hl : ∀ v : K × K, pencil (a • v) = C a * pencil v := by
    intro v
    simp [pencil]
    ring
  change ((pencil (a • A.1))^r * (pencil (a • A.2))^s).coeff k = _
  rw [hl, hl, mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, ← map_pow, coeff_C_mul]
  rfl

/-- Scaling in the indexing of the simultaneous test. -/
theorem harmonic_scale {n j : ℕ} (hj : j ≤ n) (b : ℕ) (a : K) (A : Mat K) :
    harmonic n b j (a • A) = a^n * harmonic n b j A := by
  rw [harmonic, component_scale, Nat.sub_add_cancel hj, harmonic]

/-- A polynomial arc with determinant equal to the square of the parameter. -/
def arc (u v t : K) : Mat K := ((u,1), (u*v - t^2,v))

/-- All nonzero points on the rescaled arc have determinant one. -/
theorem arc_unit (u v : K) {t : K} (ht : t ≠ 0) : det (t⁻¹ • arc u v t) = 1 := by
  simp [det, arc]
  field_simp
  ring

/-- On its rank-one limit, this arc distinguishes all the coefficients
at each fixed degree by the two exponents. -/
theorem harmonic_limit {n b j : ℕ} (hb : b ≤ n) (hj : j ≤ n) (u v : K) :
    harmonic n b j (arc u v 0) = (n.choose (n-b) : K) * u^b * v^j := by
  have h₁ : pencil (arc u v 0).1 = X + C u := by simp [pencil, arc, add_comm]
  have h₂ : pencil (arc u v 0).2 = C v * (X + C u) := by simp [pencil, arc]; ring
  rw [harmonic, component, h₁, h₂, mul_pow, mul_left_comm, ← pow_add,
    Nat.sub_add_cancel hj, ← map_pow, coeff_C_mul, coeff_X_add_C_pow, Nat.sub_sub_self hb]
  ring

end OddZeta.V3.Period

#lint+ docBlameThm
