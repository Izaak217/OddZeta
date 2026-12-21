module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightFermat
public import OddZeta.V3.GammaWeightRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single Fermat level for every finite list of rational Gamma values · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

variable {N : ℕ} {ι : Type} [Fintype ι]

/-- One simultaneous level, with the small denominators included, can
always be taken to have nontrivial odd part. -/
theorem common_level (x : ι → ℚ) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ i, (x i).den ∣ N := by
  let D := ∏ i, (x i).den
  have hp : 0 < D := Finset.prod_pos (fun i _ ↦ Nat.pos_of_ne_zero (x i).den_ne_zero)
  refine ⟨3*D,by omega,fun i ↦ ?_⟩
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i ↦ (x i).den) (mem_univ i)) _

/-- A single smooth Fermat curve and the Tate period supply all Gamma
coefficients in a finite test up to algebraic extension. -/
theorem family (x : ι → ℚ) (hx : ∀ i, Nonpole (x i)) :
    ∃ N : ℕ, 3 ≤ N ∧ (∀ i, (x i).den ∣ N) ∧
      ∀ K : IntermediateField ℚ ℂ, AlgNumbers ≤ K → tau ∈ K →
        (∀ j : Num N, j.val+1 < N → beta j ∈ K) →
          ∀ i, IsAlgebraic K (Complex.Gamma (x i : ℂ)) := by
  obtain ⟨n,hn,h⟩ := common_level x
  have : NeZero n := ⟨by omega⟩
  exact ⟨n,hn,h,fun _ ha ht hb i ↦ algebraic ha ht hb (hx i) (h i)⟩

/-- The same result for the real-valued Gamma convention. -/
theorem real_family (x : ι → ℚ) (hx : ∀ i, Nonpole (x i)) :
    ∃ N : ℕ, 3 ≤ N ∧ (∀ i, (x i).den ∣ N) ∧
      ∀ K : IntermediateField ℚ ℂ, AlgNumbers ≤ K → tau ∈ K →
        (∀ j : Num N, j.val+1 < N → beta j ∈ K) →
          ∀ i, IsAlgebraic K (Real.Gamma (x i : ℝ) : ℂ) := by
  obtain ⟨n,hn,h,hg⟩ := family x hx
  refine ⟨n,hn,h,fun K ha ht hb i ↦ ?_⟩
  rw [← Complex.Gamma_ofReal, Complex.ofReal_ratCast]
  exact hg K ha ht hb i

/-- Conversely the complete beta periods lie in the field generated
by the Gamma periods at the same level, including the terminal slot. -/
theorem beta_of_gamma {K : IntermediateField ℚ ℂ}
    (hg : ∀ a : Num N, gamma a ∈ K) (j : Num N) : beta j ∈ K := by
  have hp := pos j
  have hl := lt j
  have hn : 0 < N := by omega
  have h1 : Complex.Gamma (1 / N) ∈ K := by
    have h := hg ⟨1,mem_Ico.mpr ⟨by omega,by omega⟩⟩
    simpa only [gamma,Nat.cast_one] using h
  change term N j.val ∈ K
  rw [term_eq hn hp]
  apply K.div_mem (K.mul_mem h1 (hg j))
  by_cases he : j.val+1 = N
  · rw [he,div_self (Nat.cast_ne_zero.mpr hn.ne'),Complex.Gamma_one]
    exact K.one_mem
  exact hg ⟨j.val+1,mem_Ico.mpr ⟨by omega,by omega⟩⟩

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
