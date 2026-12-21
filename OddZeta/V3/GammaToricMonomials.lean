module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaToricRank
public import OddZeta.V3.GammaWeightMonomials



/-! # Complete signed-product rank over a common triangular field · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric

open GammaWeight Period Beta Finset
open scoped Classical

variable {N : ℕ} [NeZero N] {I J : Type} [Fintype I] [Fintype J]
  {B : IntermediateField ℚ ℂ}

/-- Signed multiplicities applied before clearing denominators. -/
def exponents (a : J → Num N) (e : J → ℤ) (j : Num N) : ℤ :=
  ∑ i, e i * exponent (a i) j

omit [NeZero N] in
/-- Every Laurent monomial, with negative exponents allowed, gives
an actual period expression for its indicated power. -/
theorem value_monomial (a : J → Num N) (e : J → ℤ) :
    period (exponents a e) = monomial a e ^ (2*N) := by
  unfold period exponents monomial
  simp only [GammaWeight.pow_sum (beta_ne_zero _)]
  rw [prod_comm,← prod_pow]
  apply prod_congr rfl
  intro i _
  change ∏ j, beta j ^ (e i * exponent (a i) j) = _
  simp_rw [mul_comm (e i),zpow_mul]
  rw [prod_zpow,beta_monomial,← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,
    mul_comm (e i)]

/-- The complete Laurent table is still read by exactly the same
odd symbol, with no correction at imprimitive numerators. -/
theorem weight_monomial (a : J → Num N) (e : J → ℤ) :
    rational (exponents a e) = (2 : ℚ) • monomialWeight a e := by
  have ev (u : (ZMod N)ˣ) :
      valuation (exponents a e) u = ∑ i, e i * valuation (exponent (a i)) u := by
    simp only [valuation,exponents,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  calc
    _ = ∑ i, (e i : ℚ) • rational (exponent (a i)) := by
      funext u
      simp only [rational,symbol,ev,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
        ← sum_sub_distrib,← mul_sub,Int.cast_sum,Int.cast_mul,Int.cast_sub]
    _ = _ := by
      simp only [gamma_symbol,monomialWeight,Finset.smul_sum,smul_comm (2:ℚ)]

/-- The rank lower bound includes Laurent combinations on the
same coefficient field, with no restriction on overlaps. -/
theorem monomial_lower (hN : 2 ≤ N) (h : Available B N)
    (a : J → Num N) (e : I → J → ℤ)
    (hi : LinearIndependent ℚ (monomialWeight a ∘ e)) :
    AlgebraicIndependent B (monomial a ∘ e) := by
  have hw : LinearIndependent ℚ (fun i => rational (exponents a (e i))) := by
    simp_rw [weight_monomial]
    exact hi.units_smul (fun _ => Units.mk0 (2:ℚ) two_ne_zero)
  refine Legendre.Shared.transfer (independent hN h (fun i => exponents a (e i)) hw) ?_
  intro i
  rw [value_monomial]
  let U := generated B (monomial a ∘ e)
  have he : monomial a (e i) ∈ U := IntermediateField.subset_adjoin B _ ⟨i,rfl⟩
  exact isAlgebraic_algebraMap (A := ℂ) (⟨_,U.pow_mem he (2*N)⟩ : U)

/-- Exact relative degree for signed products of arbitrary sublists. -/
theorem degree_monomial (hN : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B) (h : Available B N)
    (a : J → Num N) (e : I → J → ℤ) :
    Algebra.trdeg B (generated B (monomial a ∘ e)) =
      (Module.finrank ℚ (Submodule.span ℚ (Set.range (monomialWeight a ∘ e))) : Cardinal) := by
  apply le_antisymm (monomial_trdeg_le B hp a e)
  obtain ⟨R,g,hg,hs,hli⟩ := exists_linearIndependent' ℚ (monomialWeight a ∘ e)
  let : Fintype R := Fintype.ofInjective g hg
  let L := generated B (monomial a ∘ e)
  let y : R → L := fun j => ⟨monomial a (e (g j)),IntermediateField.subset_adjoin B
    (Set.range (monomial a ∘ e)) ⟨g j,rfl⟩⟩
  have hy : AlgebraicIndependent B y :=
    AlgebraicIndependent.of_comp L.val (monomial_lower hN h a (e ∘ g) hli)
  rw [← hs,finrank_span_eq_card hli,← Cardinal.mk_fintype]
  exact hy.cardinalMk_le_trdeg

end OddZeta.V3.GammaToric

#lint+ docBlameThm
