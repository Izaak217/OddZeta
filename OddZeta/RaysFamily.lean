module

import Batteries.Tactic.Lint
public import OddZeta.RaysTail
public import OddZeta.FreeStartsWitness
public import OddZeta.RaysIndependence
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysFamily · v0.3.1

The actual free-start lower bound for the coordinates of Theorem 1.1.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Kernel Witness FreeStarts Approx PrimeLogs

variable {ι : Type} [Fintype ι] {T : RowTheory Gamma ℚ_[2]}

/-- The original signed ray supplies all data needed by the affine count.
No irrationality input is used here. -/
theorem initial_phase {A k : ℕ} (hA : 0 < A) (hk : 0 < k) :
    PhaseData (fun n => ray k A n 0) (slope A k) (lambda A 0 k) (rho A 0 k) := by
  refine ⟨slope_transcendental hA hk,slope_mem hA k,?_,?_,Approx.Expansion.of_err ?_⟩
  · rw [← data_offset hA hk]
    exact (data hA hk).offset_mem _
  · rw [← data_corr hA hk]
    exact (data hA hk).corr_mem _
  · simpa only [multiplier,Nat.cast_zero,zero_mul,Real.exp_zero,one_mul]
      using (expansion hA hk 0).initial

/-- The special case of one fixed base, even a composite base, uses only
the coordinate subspace input. -/
theorem uniform_fixed (C : CoordinateSubspace) {A : ℕ} (hA : 0 < A) {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) (hi : Function.Injective k) (S : Finset Nat.Primes) :
    FreeProduct S (fun n i => ray (k i) A n) :=
  free_product (y := fun n i => ray (k i) A n) C (fun i => actual hA (hk i)) (single_base hA hk hi) S

/-- The original phase of a prime-base grid or an ordinary odd zeta value.
The order of a grid is the stored positive integer plus three. -/
def value : Label → ℕ → ℕ → ℝ
  | .inl (p,k) => ray k.val (p.val-1)
  | .inr s => fun n _ => (n:ℝ) * zetaReal s.val

/-- Initial offset on a labelled coordinate. -/
def intercept : Label → ℝ
  | .inl (p,k) => lambda (p.val-1) 0 k.val
  | .inr _ => 0

/-- Initial inverse-linear term on a labelled coordinate. -/
def reciprocal : Label → ℝ
  | .inl (p,k) => rho (p.val-1) 0 k.val
  | .inr _ => 0

/-- All coordinate families have the requisite jet at every active start. -/
def family (E : GeometricInput T) (test : T.FixedLine) :
    ∀ i : Label, FreeStarts.Ray (value i)
  | .inl (p,k) => actual (prev_pos p) k.property
  | .inr s => ordinary (zeta_mem s.property.1)
      ((E.joint_real test).transcendental (some (.inr s)))

/-- The data are constructed with the slopes appearing in the arithmetic
independence theorem. -/
theorem family_leading (E : GeometricInput T) (test : T.FixedLine) (i : Label) :
    (family E test i).jet.a = leading i := by
  rcases i with (⟨p,k⟩ | s) <;> rfl

/-- The initial affine data are consequences of the explicit expansion
or the exact ordinary phase. -/
theorem family_phase (E : GeometricInput T) (test : T.FixedLine) (i : Label) :
    PhaseData (fun n => value i n 0) (leading i) (intercept i) (reciprocal i) := by
  rcases i with (⟨p,k⟩ | s)
  · exact initial_phase (prev_pos p) k.property
  · refine ⟨(E.joint_real test).transcendental (some (.inr s)), zeta_mem s.property.1,
      by simp [intercept],by simp [reciprocal],Approx.Expansion.of_err ?_⟩
    apply (Err.zero 2).eq
    intro n _
    simp [value,leading,intercept,reciprocal,mul_comm]

/-- The mixed family, with all prime bases allowed, has a uniform lower
bound on all delays and all nonzero signed integer corrections. -/
theorem uniform_mixed (C : CoordinateSubspace) (E : GeometricInput T) (test : T.FixedLine)
    {l : ι → Label} (hl : Function.Injective l) (S : Finset Nat.Primes) :
    FreeProduct S (fun n i => value (l i) n) := by
  apply free_product (y := fun n i => value (l i) n) C (fun i => family E test (l i)) _ S
  simp only [family_leading]
  exact joint_slopes E test hl

/-- Theorem 6.5 on the genuine phases in the notation of Theorem 1.1. -/
theorem free_starts (C : CoordinateSubspace) (E : GeometricInput T) (test : T.FixedLine)
    {l : ι → Label} (hl : Function.Injective l) (S : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (e : ι → ℕ) (a : ι → ℤ), (∀ i, a i ≠ 0) →
      (n:ℝ)^(-1-ε) * (sPart S n:ℝ) * (∏ i, (sPart S (a i).natAbs:ℝ)) <
        ∏ i, |value (l i) n (e i) - a i| :=
  uniform_mixed C E test hl S ε hε

/-- The mixed seventh-order example uses the ordinary coordinate and
the original diagonal grid, with no remaining analytic assumption. -/
theorem seventh_free (C : CoordinateSubspace) (E : GeometricInput T) (test : T.FixedLine)
    (S : Finset Nat.Primes) : FreeProduct S FreeStarts.seventh := by
  have h : ∃ R : FreeStarts.Ray (ray 4 1), R.jet.a = kappa7 :=
    ⟨actual one_pos (by decide : 0 < 4),(slope_one 4).trans kappa_seven⟩
  rw [show ray 4 1 = (fun n e => gridPhase 4 e n) by funext n e; exact ray_one 4 n e] at h
  obtain ⟨R,hR⟩ := h
  exact seventh_free_of_polynomial C E test S R hR

/-- Proposition 4.3 with the stated multiplier and a positive majorant of
degree at least four, uniformly for all natural delays in the window. -/
theorem ray_phase {A k : ℕ} (hA : 0 < A) (hk : 0 < k) (L : ℝ) :
    ∃ (K : ℝ) (b : ℕ), 0 < K ∧ 4 ≤ b ∧ ∀ᶠ n : ℕ in atTop, ∀ e : ℕ,
      (e:ℝ) ≤ L * Real.log n →
        |(((A:ℝ)+1)/A)^(4*e) * ray k A n e -
          (slope A k*n + lambda A e k + rho A e k/(n:ℝ))| ≤
        K*(1+(e:ℝ))^b/(n:ℝ)^2 := by
  obtain ⟨K,b,h⟩ := expansion_log hA hk L
  refine ⟨|K|+1,b+4,by positivity,by omega,?_⟩
  filter_upwards [h] with n hn
  intro e he
  have hm : (((A:ℝ)+1)/A)^(4*e) = multiplier A e := by
    rw [pow_mul,div_pow,multiplier_eq hA]
    push_cast
    rfl
  rw [hm]
  apply (hn e he).trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
      (pow_le_pow_right₀ (by simp) (by omega)) (by positivity) (by positivity)) (by positivity)

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
