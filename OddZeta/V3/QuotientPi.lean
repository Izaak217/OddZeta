module

import Batteries.Tactic.Lint
public import OddZeta.LogTwo
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientPi · v3.0.0

Transcendence of π for the final specialization. This uses the project's
Hermite–Lindemann estimate with positive unit coefficients. The constant
term counts all subsets of conjugates whose sum vanishes.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset

variable {ι : Type} [Fintype ι]

/-- A Galois-stable exponential sum with unit weights and a zero exponent
does not vanish. Equal subset sums cause no cancellation. -/
theorem positive_sum (z : ι → AlgNumbers)
    (hs : ∀ σ : Gamma, ∃ e : Equiv.Perm ι, ∀ i, σ (z i) = z (e i))
    (j : ι) (hj : z j = 0) : ∑ i, Complex.exp (z i) ≠ 0 := by
  classical
  let U := {i : ι // z i = 0}
  let V := {i : ι // z i ≠ 0}
  have hU : Nonempty U := ⟨⟨j,hj⟩⟩
  have ha : (Fintype.card U : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hv : ∀ σ : Gamma, ∃ e : Equiv.Perm V,
      (∀ i, σ (z i.val) = z (e i).val) ∧ ∀ _ : V, (1 : ℤ) = 1 := by
    intro σ
    obtain ⟨e,he⟩ := hs σ
    have hp (i : ι) : z i ≠ 0 ↔ z (e i) ≠ 0 := by
      rw [← he i, ne_eq, ne_eq, map_eq_zero_iff _ σ.injective]
    exact ⟨e.subtypeEquiv hp, fun i => he i.val, fun _ => rfl⟩
  have hn := LogTwo.weighted_ne (fun i : V => z i.val) (fun _ => (1 : ℤ))
    (fun i => i.property) hv ha
  have hzero : (∑ i : U, Complex.exp (z i.val)) = (Fintype.card U : ℂ) := by
    have he (i : U) : Complex.exp (z i.val) = 1 := by simp [i.property]
    simp [he]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => z i = 0)
    (fun i => Complex.exp (z i)), hzero]
  simpa only [Int.cast_one, one_mul, Int.cast_natCast] using hn

/-- The product over the conjugates has positive subset weights. -/
theorem positive_product (x : ι → AlgNumbers)
    (hs : ∀ σ : Gamma, ∃ e : Equiv.Perm ι, ∀ i, σ (x i) = x (e i)) :
    (∏ i, (1 + Complex.exp (x i))) ≠ 0 := by
  classical
  let z := fun t : Finset ι => ∑ i ∈ t, x i
  have he (σ : Gamma) : ∃ e : Equiv.Perm (Finset ι), ∀ t, σ (z t) = z (e t) := by
    obtain ⟨e, h⟩ := hs σ
    exact ⟨e.finsetCongr, fun t => by simp [z, Equiv.finsetCongr_apply, sum_map, h]⟩
  have hn := positive_sum z he ∅ (by simp [z])
  rw [Finset.prod_one_add, powerset_univ]
  convert hn using 2
  rename_i t _
  unfold z
  rw [show (↑(∑ i ∈ t, x i) : ℂ) = ∑ i ∈ t, (x i : ℂ) by simp, Complex.exp_sum]

/-- An algebraic exponent cannot have exponential value −1. -/
theorem exp_ne_negative (a : AlgNumbers) : Complex.exp a ≠ -1 := by
  classical
  let U := ((minpoly ℚ a).aroots AlgNumbers).toFinset
  have h₀ : minpoly ℚ a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  have hm (z : AlgNumbers) : z ∈ U ↔ aeval z (minpoly ℚ a) = 0 := by
    unfold U
    rw [Multiset.mem_toFinset]
    exact mem_aroots.trans (and_iff_right h₀)
  have ha : a ∈ U := (hm a).mpr (minpoly.aeval _ _)
  have he (σ : Gamma) : ∃ e : Equiv.Perm U, ∀ i : U, σ i.val = (e i).val := by
    have hv (x : AlgNumbers) : x ∈ U ↔ σ x ∈ U := by
      rw [hm, hm, aeval_algEquiv, AlgHom.comp_apply]
      exact (map_eq_zero_iff _ σ.injective).symm
    exact ⟨σ.toEquiv.subtypeEquiv hv, fun _ => rfl⟩
  intro hx
  apply positive_product (fun i : U => i.val) he
  exact Finset.prod_eq_zero (mem_univ (⟨a,ha⟩ : U)) (by
    change 1 + Complex.exp a = 0
    rw [hx, add_neg_cancel])

/-- The complex specialization of π is transcendental over ℚ. -/
theorem pi_transcendental : Transcendental ℚ (Real.pi : ℂ) := by
  intro hp
  have hi := (Complex.isIntegral_I ℚ).isAlgebraic
  let a : AlgNumbers := ⟨(Real.pi : ℂ)*Complex.I, mem_algebraicClosure_iff.mpr (hp.mul hi)⟩
  exact exp_ne_negative a Complex.exp_pi_mul_I


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
