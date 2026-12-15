module

import Batteries.Tactic.Lint
public import OddZeta.PrimitiveFamily
public import OddZeta.IntegralRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.SharedDenominator · v0.3.1

The simultaneous part of Corollary 9.3 with actual rational errors, exact
prime parts, real block endpoints and both coprimality conventions.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Primitive

open Filter Finset Curve Approx
open scoped Topology

open PrimeLogs
variable {ι : Type} [Fintype ι] [Nonempty ι] {α : ι → ℝ}

/-- Absolute error of the nearest fraction of denominator n. -/
def fractionError (a : ℝ) (n : ℕ) : ℝ := |a - (↑(round (a*n)) : ℝ)/n|

/-- Normalising a fractional approximation multiplies its error by n. -/
theorem fraction_error {a : ℝ} {n : ℕ} (hn : (0:ℝ) < n) :
    fractionError a n = distZ (a*n)/n := by
  unfold fractionError distZ
  rw [show a - (↑(round (a*n)) : ℝ)/n = (a*n - ↑(round (a*n)))/n by field_simp,
    abs_div, abs_of_pos hn]

/-- Pointwise lower and both existential upper estimates for the minimum
of the largest error. The first upper bound uses the gcd of the entire
vector. The second requires each fraction to be reduced. -/
def FractionMinima (S : Finset Nat.Primes) (α : ι → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
      JointlyPrimitive D P → localMass D P ≤ X^(1-δ) →
      let t := X⁻¹ * (localMass D P/X)^(1/(Fintype.card ι:ℝ))
      (∀ n, HasParts S (linRows α) X D P n →
        ∃ i, t * X^(-ε) ≤ fractionError (α i) n) ∧
      (∃ n, content α n = 1 ∧ HasParts S (linRows α) X D P n ∧
        ∀ i, fractionError (α i) n ≤ t * X^ε) ∧
      ((∀ i, D.Coprime (P i)) → ∃ n, HasParts S (linRows α) X D P n ∧
        (∀ i, n.Coprime (round (linRows α n i)).natAbs) ∧
        ∀ i, fractionError (α i) n ≤ t * X^ε)

/-- Passage from the two lattice estimates to errors of fractions. -/
theorem shared (C : CoordinateSubspace) (S : Finset Nat.Primes)
    (hdim : 2 ≤ Fintype.card ι) (hF : ∀ i, (α i : ℂ) ∈ curvePeriodField)
    (hi : AlgebraicIndependent ℚ α) : FractionMinima S α := by
  intro δ hδ ε he
  have he' : 0 < ε/2 := by positivity
  have hp := minima C S hdim hF (linear_with_one hi) δ hδ (ε/2) he'
  filter_upwards [hp, star_upper C S hF hi hδ he, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop he').eventually (eventually_ge_atTop 2)] with X hb hs hx hx2
  intro D hD P hP hprim hm
  obtain ⟨hl,n,hct,hn,_,hu⟩ := hb D hD P hP hprim hm
  have hX := zero_lt_one.trans_le hx
  let b := (localMass D P/X)^(1/(Fintype.card ι:ℝ))
  have hb' : 0 ≤ b := Real.rpow_nonneg (div_nonneg (localMass_nonneg _ _) hX.le) _
  have upper (m : ℕ) (hm' : X ≤ (m:ℝ)) (i : ι) (he' : distZ (linRows α m i) ≤ b * X^ε) :
      fractionError (α i) m ≤ X⁻¹ * b * X^ε := by
    rw [fraction_error (hX.trans_le hm'), mul_assoc, inv_mul_eq_div]
    exact div_le_div₀ (by positivity) he' hX hm'
  refine ⟨?_,⟨n,hct,hn,fun i => upper n hn.1 i ((hu i).trans ?_)⟩,?_⟩
  · intro m hm'
    obtain ⟨i,hi'⟩ := (hl m hm').2
    refine ⟨i,?_⟩
    have hm0 := hX.trans_le hm'.1
    rw [fraction_error hm0, le_div_iff₀ hm0]
    calc
      _ ≤ X⁻¹ * b * X^(-ε) * (2*X) := mul_le_mul_of_nonneg_left hm'.2.1.le (by positivity)
      _ = b * (2 * X^(-ε)) := by field_simp
      _ ≤ b * (X^(ε/2) * X^(-ε)) := by gcongr
      _ = b * X^(-(ε/2)) := by rw [← Real.rpow_add hX, show ε/2 + -ε = -(ε/2) by ring]
      _ ≤ _ := hi'
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hb'
  · intro hp'
    obtain ⟨m,hm',hc,he'⟩ := hs D hD P hP hp' hm
    exact ⟨m,hm',hc,fun i => upper m hm'.1 i (he' i)⟩

/-- Corollary 9.3 from a joint statement, independently of the method used
to prove it. No hypothesis about the individual exponents is needed. -/
theorem for_periods (C : CoordinateSubspace)
    (hi : AlgebraicIndependent ℚ realValues) (S : Finset Nat.Primes)
    (hdim : 2 ≤ Fintype.card ι) {l : ι → Option (Nat.Primes ⊕ Order)}
    (hl : Function.Injective l) : FractionMinima S (fun i => realValues (l i)) :=
  shared C S hdim (fun i => joint_mem (l i)) (hi.comp l hl)

/-- The full corollary for an arbitrary finite selection of the listed periods. -/
theorem periods {T : RowTheory Gamma ℚ_[2]} (C : CoordinateSubspace)
    (E : IntegralExtension.Input T) (test : T.DualTest) (S : Finset Nat.Primes)
    (hdim : 2 ≤ Fintype.card ι) {l : ι → Option (Nat.Primes ⊕ Order)}
    (hl : Function.Injective l) :
    (∀ i, reducedExponent (realValues (l i)) = 2 ∧ irrationalityExponent (realValues (l i)) = 2) ∧
    FractionMinima S (fun i => realValues (l i)) :=
  ⟨fun i => C.joint_exponent E.rows (T.dual_iff.mp test) (l i),
    for_periods C (E.rows.joint_real (T.dual_iff.mp test)) S hdim hl⟩

end OddZeta.Asym.Primitive
end

#lint+ docBlameThm
