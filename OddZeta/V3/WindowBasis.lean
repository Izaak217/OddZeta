module

import Batteries.Tactic.Lint
public import OddZeta.V3.WindowElimination
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Rank at the minimum number of observations · v3.0.0

Append the linear coefficient of the one-parameter channel to the other
columns. The rows form a basis. In particular, a complex vector cannot
escape detection because the observations were originally algebraic.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.WindowField

open IntermediateField Polynomial Finset

variable {K L ι κ τ : Type} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [Fintype κ] [Fintype τ]

/-- Augmented coefficient row. -/
def augment (A : κ → ι → K) (P : κ → K[X]) (j : κ) : Option ι → K :=
  fun i => Option.elim i ((P j).coeff 1) (A j)

/-- The supplemental linear coefficient makes a square basis, since a
nonzero annihilator without this coefficient contradicts degree one. -/
theorem basis_span (A : κ → ι → K) (P : κ → K[X]) (x : L) (t : ι → L)
    (hn : Fintype.card κ = Fintype.card ι + 1)
    {z : τ → L} (hz : AlgebraicIndependent K z)
    (hc : Fintype.card τ = Fintype.card κ)
    (hr : ∀ i, z i ∈ adjoin K (Set.range (observe A P x t)))
    (hx : x ∈ adjoin K (Set.range (observe A P x t))) :
    Submodule.span K (Set.range (augment A P)) = ⊤ := by
  classical
  have hi : LinearIndependent K (augment A P) := by
    by_contra he
    obtain ⟨w, hw, hw'⟩ := Fintype.not_linearIndependent_iff.mp he
    have ha (i : ι) : ∑ j, w j * A j i = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, augment, Option.elim_some,
        Pi.zero_apply] using congrFun hw (some i)
    let p := ∑ j, C (w j) * P j
    have hd : p.natDegree = 1 := row_degree hz hc _ hr hx w hw' (observe_sum A P x t w ha)
    have hne : p ≠ 0 := by intro he'; simp [he'] at hd
    apply leadingCoeff_ne_zero.mpr hne
    rw [← coeff_natDegree, hd]
    simpa only [p, finsetSum_coeff, coeff_C_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, augment,
      Option.elim_none, Pi.zero_apply] using congrFun hw none
  apply hi.span_eq_top_of_card_eq_finrank'
  rw [Module.finrank_pi, Fintype.card_option, hn]

omit [Fintype κ] in
/-- Injectivity of the non-polynomial columns over the full scalar extension. -/
theorem kernel_zero {A : κ → ι → K} {P : κ → K[X]}
    (h : Submodule.span K (Set.range (augment A P)) = ⊤)
    (v : ι → L) (he : ∀ j, ∑ i, algebraMap K L (A j i) * v i = 0) : v = 0 := by
  classical
  have hz (u : Option ι → K) (hu : u ∈ Submodule.span K (Set.range (augment A P))) :
      ∑ i, algebraMap K L (u (some i)) * v i = 0 := by
    induction hu using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨j, rfl⟩ := ha
      exact he j
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib,
        hx, hy, add_zero]
    | smul a x _ hx => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
        ← mul_sum, hx, mul_zero]
  funext i
  have hi := hz (Pi.single (some i) 1) (by rw [h]; exact Submodule.mem_top)
  simpa [Pi.single_apply, apply_ite (algebraMap K L)] using hi

end OddZeta.V3.WindowField

#lint+ docBlameThm
