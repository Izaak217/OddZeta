module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixProjection · v3.0.0

The common subspace step applies to arbitrary slopes. Rational
projection concerns only the coefficients of the quadratic offsets.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open FreeStarts

variable {v : Ultrafilter ℕ} {ι : Type} [Fintype ι]

/-- Degree-two displacement of the rescaled phase from its line. -/
def offset (b : Fin 3 → ℝ) (e : ℝ) : ℝ :=
  b 0 + b 1*e + b 2*e^2

/-- Simultaneous offsets represented by an independent subfamily of the
original unit, delay and delay-square coordinates. -/
theorem project_offsets (J : ι → Fin 3 → ℝ)
    (hJ : ∀ i t, (J i t:ℂ) ∈ curvePeriodField) (e : ι → ℕ → ℕ) (hu : (v:Filter ℕ) ≤ atTop)
    (he : ∀ i, Slow v (fun n => (e i n:ℝ))) :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → ℕ → ℤ) (B : ι → κ → ℝ),
      Free v (fun n j => (g j n:ℚ)) ∧
      (∀ j, Slow v (fun n => (g j n:ℝ))) ∧ (∀ i j, (B i j:ℂ) ∈ curvePeriodField) ∧
      ∀ᶠ n in (v:Filter ℕ), ∀ i, offset (J i) (e i n) = ∑ j, B i j * (g j n:ℝ) := by
  let a : ι × Fin 3 → ℕ → ℤ := fun t n => (e t.1 n:ℤ)^t.2.val
  obtain ⟨κ,f,b,c,hfree,hc⟩ := projections v a
  let g : κ → ℕ → ℤ := fun j => a (b j)
  let B : ι → κ → ℝ := fun i j => J i 0 * c (i,0) j + J i 1 * c (i,1) j +
    J i 2 * c (i,2) j
  refine ⟨κ,f,g,B,hfree,?_,?_,?_⟩
  · intro j
    simpa only [g,a,Int.cast_pow,Int.cast_natCast] using
      (he (b j).1).pow hu (b j).2.val
  · intro i j
    simp only [B, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ratCast]
    have hm (k : Fin 3) : (J i k:ℂ) * (c (i,k) j:ℂ) ∈ curvePeriodField :=
      curvePeriodField.mul_mem (hJ i k) (SubfieldClass.ratCast_mem _ _)
    exact curvePeriodField.add_mem (curvePeriodField.add_mem (hm 0) (hm 1)) (hm 2)
  filter_upwards [hc] with n hn
  intro i
  have h0 : (1:ℝ) = ∑ j, (c (i,0) j:ℝ) * (g j n:ℝ) := by
    simpa [g,a] using hn (i,0)
  have h1 : (e i n:ℝ) = ∑ j, (c (i,1) j:ℝ) * (g j n:ℝ) := by
    simpa [g,a] using hn (i,1)
  have h2 : (e i n:ℝ)^2 = ∑ j, (c (i,2) j:ℝ) * (g j n:ℝ) := by
    simpa [g,a] using hn (i,2)
  simp only [B, add_mul, sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    ← h0, ← h1, ← h2, mul_one, offset]

/-- Apply (C) after projection. The retained integer coordinates cost a
subpolynomial product. Their finite weights can only improve the estimate. -/
theorem no_affine_saving [Nonempty ι] (C : CoordinateSubspace)
    (hu : (v:Filter ℕ) ≤ atTop) {S : Finset Nat.Primes}
    {m : ι → ℕ → ℚ} (α : ι → ℝ) (ha : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (J : ι → Fin 3 → ℝ) (hJ : ∀ i t, (J i t:ℂ) ∈ curvePeriodField) (e : ι → ℕ → ℕ)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (he : ∀ i, Slow v (fun n => (e i n:ℝ)))
    (hm : ∀ i, Admissible v S (m i))
    (hl : ∀ i, Tendsto (fun n : ℕ => (m i n:ℝ)/n) (v:Filter ℕ) (𝓝 (α i))) :
    ¬ Saving v (fun n => (n:ℝ) * localWeight S n *
      ∏ i, (|(m i n:ℝ) - (α i*n + offset (J i) (e i n))| * localWeight S (m i n))) := by
  classical
  intro hs
  obtain ⟨κ',fk,g',B,hfree,hg,hB,hb⟩ := project_offsets J hJ e hu he
  have hd : 2 ≤ Fintype.card (κ' ⊕ Option ι) := by
    rw [Fintype.card_sum, Fintype.card_option]
    have hp : 0 < Fintype.card ι := Fintype.card_pos
    omega
  have hc : ∀ i, Admissible v S (fun n => vector g' m n i) := by
    rintro (i | (_ | i))
    · exact (hg i).integer hu S
    · exact Admissible.index hu
    · exact hm i
  have hv := vector_free hu hfree hg hi hl
  apply hv.noSaving hu C hd hc (matrix α B)
    (matrix_independent _ _) (matrix_mem ha hB)
  have hw (j : κ') : Slow v (fun n => localWeight S (g' j n)) := by
    apply (Slow.const hu 1).mono
    filter_upwards with n
    rw [abs_of_nonneg (weight_nonneg _ _), abs_one]
    exact weight_int_le S _
  have hg' := Slow.prod (x := fun j n => |(g' j n:ℝ)|) hu (fun j => (hg j).abs) univ
  have hw' := Slow.prod (x := fun j n => localWeight S (g' j n)) hu hw univ
  apply (hs.mul (hg'.mul hw' hu) hu).mono
  filter_upwards [hb] with n hn
  rw [matrix_product g' m n hn, vector_local, prod_mul_distrib]
  apply le_of_eq
  congr 1
  ring

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
