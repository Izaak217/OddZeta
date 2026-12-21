module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixRank · v3.0.0

Full rational column rank criterion for the initial independence test.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Finset

namespace Test

open MvPolynomial

variable {J σ κ : Type} [Fintype J] {K : Type} [Field K] [CharZero K]
    [Algebra K ℝ] {x : σ → ℝ}

/-- Polynomial list obtained by dividing the common denominator product
by each column's own denominator before multiplying its numerator. -/
def cleared (p q : J → MvPolynomial σ K) (j : J) : MvPolynomial σ K := by
  classical
  exact p j * ∏ i ∈ univ.erase j, q i

omit [CharZero K] in
/-- No nonzero formal denominator vanishes on the admitted input. -/
theorem denominator_ne (hx : AlgebraicIndependent K x)
    {q : MvPolynomial σ K} (hq : q ≠ 0) : aeval x q ≠ 0 := by
  intro h
  exact hq ((algebraicIndependent_iff_injective_aeval.mp hx) (h.trans (map_zero _).symm))

omit [CharZero K] in
/-- Exact identity at the specialized common denominator. -/
theorem cleared_eval (hx : AlgebraicIndependent K x)
    (p q : J → MvPolynomial σ K) (hq : ∀ j, q j ≠ 0) (j : J) :
    aeval x (cleared p q j) = (∏ i, aeval x (q i)) * (aeval x (p j) / aeval x (q j)) := by
  classical
  rw [cleared,map_mul,map_prod,← prod_erase_mul univ _ (mem_univ j),mul_assoc,
    mul_div_cancel₀ _ (denominator_ne hx (hq j)),mul_comm]

/-- Given a common denominator, rational linear independence is
equivalent to full column rank after monomial and basis expansion. -/
theorem common_iff (hx : AlgebraicIndependent K x)
    (b : Module.Basis κ ℚ K) (v : J → ℝ) (P : J → MvPolynomial σ K)
    {t : ℝ} (ht : t ≠ 0) (hv : ∀ j, aeval x (P j) = t*v j) :
    LinearIndependent ℚ v ↔ (array b P).rank = Fintype.card J := by
  rw [← polynomial_iff]
  let f : MvPolynomial σ K →ₗ[ℚ] ℝ :=
    (aeval x : MvPolynomial σ K →ₐ[K] ℝ).toLinearMap.restrictScalars ℚ
  let g : ℝ →ₗ[ℚ] ℝ := LinearMap.mul ℚ ℝ t
  have hf : Function.Injective f := algebraicIndependent_iff_injective_aeval.mp hx
  have hg : Function.Injective g := fun _ _ h => mul_left_cancel₀ ht h
  have he : f ∘ P = g ∘ v := funext hv
  constructor
  · intro h
    apply LinearIndependent.of_comp f
    rw [he]
    exact h.map_injOn g hg.injOn
  · intro h
    apply LinearIndependent.of_comp g
    rw [← he]
    exact h.map_injOn f hf.injOn

/-- The finite necessary and sufficient test, with a common denominator
constructed directly from individual nonzero denominators. -/
theorem rational_iff (hx : AlgebraicIndependent K x) (b : Module.Basis κ ℚ K)
    (p q : J → MvPolynomial σ K) (hq : ∀ j, q j ≠ 0) :
    LinearIndependent ℚ (fun j => aeval x (p j) / aeval x (q j)) ↔
      (array b (cleared p q)).rank = Fintype.card J :=
  common_iff hx b _ _ (prod_ne_zero_iff.mpr fun j _ => denominator_ne hx (hq j))
    (cleared_eval hx p q hq)

/-- The exact initial test on a list of coordinates, including the
constant column. The coefficient field is any number field over which
the independent variables stay algebraically independent. -/
theorem initial_iff [FiniteDimensional ℚ K] {ι : Type} [Fintype ι] (l : ι → Coordinate)
    (hx : AlgebraicIndependent K x) (p q : Option ι → MvPolynomial σ K)
    (hq : ∀ j, q j ≠ 0)
    (hv : ∀ j : Option ι, j.elim 1 (fun i => alpha (l i)) =
      aeval x (p j) / aeval x (q j)) :
    InitialLI l ↔
      (array (Module.finBasis ℚ K) (cleared p q)).rank = Fintype.card ι + 1 := by
  unfold InitialLI
  rw [funext hv,rational_iff hx _ p q hq,Fintype.card_option]

end Test

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
