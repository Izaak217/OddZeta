module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsTangent
public import OddZeta.V3.BetaEndsFormal
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsProjection · v3.0.0

Precise geometric chart inputs and the resulting nontorsion test.
All valuations, differential orders and kernel arguments are explicit.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


open WithZero PowerSeries TensorProduct

variable {K G E W : Type*} [Field K] [AddCommGroup G] [Field E]
    [AddCommGroup W] [Module E W] {v : Valuation K ℤᵐ⁰} {r : K} {w : W}

/-- Nonzero rationalization of a point of infinite order. -/
theorem rationalize {P : G} (hP : ∀ n : ℕ, 0 < n → n • P ≠ 0) :
    (1:ℚ) ⊗ₜ[ℤ] P ≠ 0 := by
  intro h
  obtain ⟨n,hn⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ G 1) (m := P)).mp h
  exact hP n.val.natAbs (Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero n))
    (natAbs_nsmul_eq_zero.mpr hn)

/-- Integral chart and pullback data at the marked point. -/
structure Coordinates {N : ℕ} (v : Valuation K ℤᵐ⁰) (d : ℕ) (r : K)
    (kernel : FormalKernel v G N) (point : G) where
  /-- Reciprocal abscissa in the parameter T. -/
  u : PowerSeries K
  /-- The curve equation on this chart. -/
  chart : (u^d-1) * X^2 = u
  /-- Coordinate series of the integral Abel map followed by d times
  the primitive projector. -/
  z : Fin N → PowerSeries K
  /-- Vanishing at the origin. -/
  origin : ∀ i, coeff 0 (z i) = 0
  /-- Integral coefficients. -/
  integral : ∀ i n, v (coeff n (z i)) ≤ 1

  /-- The series compute the coordinates of the actual marked image. -/
  evaluates : ∀ i, Evaluates v (z i) r (kernel.z point i)
  /-- Coefficients of the corresponding integral invariant form along
  the formal parameter. -/
  b : Fin N → PowerSeries K
  /-- The coefficients are integral at the origin. -/
  regular : ∀ i, v (constantCoeff (b i)) ≤ 1
  /-- Pullback of the differential with primitive eigenindex. -/
  pull : Nat.Coprime ((d-1)/2) d →
    (∑ i, b i * derivative (z i))*u = C (-(d:K)) * derivative u * X

/-- Geometric data of the primitive projected Abel map at infinity.
The map is recorded on the integral curve chart, with its pullback
on the top holomorphic differential. The target is a genuine local
reduction kernel and an embedding of its rationalization into the
geometric point space. -/
structure Projection (v : Valuation K ℤᵐ⁰) (d : ℕ) (r : K)
    (E : Type*) [Field E] [Module E W] (w : W) where
  /-- Actual reduction kernel used for this marking. -/
  G : Type
  /-- Its additive law. -/
  [group : AddCommGroup G]
  /-- Number of formal coordinates. -/
  N : ℕ
  /-- Integral formal coordinates and multiplication laws. -/
  kernel : FormalKernel v G N
  /-- Image of the marked point under d times the primitive projection. -/
  point : G
  /-- Rationalized inclusion in the geometric point space. -/
  embed : (ℚ ⊗[ℤ] G) →+ W
  /-- The geometric inclusion is injective. -/
  inj : Function.Injective embed
  /-- Compatibility with the geometric marking up to a scalar. -/
  marking : ∃ c : E, embed ((1:ℚ) ⊗ₜ[ℤ] point) = c • w
  /-- Chart and differential data on the primitive factor. -/
  coords : Coordinates v d r kernel point

attribute [instance] Projection.group

/-- The chart data force nontorsion and hence a nonzero geometric
point in the rationalized primitive factor. -/
theorem Projection.nonzero (T : Projection v d r E w) (ho : Odd d)
    (hp : 3 < p) (hd : d < p) (hv : v p = exp (-2:ℤ))
    (hu : ∀ n : ℕ, ¬p ∣ n → v n = 1) (hr : 0 < v r) (hlt : v r < 1) : w ≠ 0 := by
  have hd0 : 0 < d := by obtain ⟨a,ha⟩ := ho; omega
  have h2 : v (2:K) = 1 := by
    simpa using hu 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hd' := hu d (Nat.not_dvd_of_pos_of_lt hd0 hd)
  obtain ⟨j,hj⟩ := unit_coordinate v hd0 hd' h2 T.coords.chart.symm T.coords.z T.coords.b T.coords.regular
    (fun i => T.coords.integral i 1) (T.coords.pull (primitive_index ho))
  have hy : 0 < v (T.kernel.z T.point j) := by
    rw [unit_rate (T.coords.evaluates j) (T.coords.origin j) hj hr hlt]
    exact hr
  have hn := rationalize (P := T.point)
    (fun _ hn => T.kernel.nontorsion ⟨j,hy⟩ hp hv hu hn)
  obtain ⟨c,hc⟩ := T.marking
  intro h
  have hz : c • w = 0 := by rw [h,smul_zero]
  exact hn (T.inj (hc.trans (hz.trans (map_zero T.embed).symm)))


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
