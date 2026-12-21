module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightSmall
public import OddZeta.V3.GammaWeightLift
public import OddZeta.V3.GammaWeightBeta
public import OddZeta.V3.GammaWeightReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fermat reduction for any finite list of rational Gamma arguments · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

variable {N d : ℕ} [NeZero N] [NeZero d] {x : ℚ}

/-- Passing to a common level leaves the actual Gamma period unchanged. -/
theorem inflate_gamma (h : d ∣ N) (a : Num d) : gamma (inflate h a) = gamma a := by
  have ht : ((N/d : ℕ) : ℂ) * d = N := by
    rw [← Nat.cast_mul,Nat.div_mul_cancel h]
  have hq : ((N/d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) h) (NeZero.pos d)).ne'
  rw [gamma,gamma]
  change Complex.Gamma (((N/d * a.val : ℕ) : ℂ) / N) = _
  rw [Nat.cast_mul,← ht,mul_div_mul_left _ _ hq]

/-- A nonintegral rational argument at any multiple of its denominator. -/
theorem reduce_at (hx : Nonpole x) (hd : x.den ≠ 1) (h : x.den ∣ N) :
    ∃ (a : Num N) (c : ℚ), c ≠ 0 ∧ Complex.Gamma (x : ℂ) = (c : ℂ) * gamma a := by
  have : NeZero x.den := ⟨x.den_ne_zero⟩
  obtain ⟨a,c,hc,he⟩ := reduce hx hd
  exact ⟨inflate h a,c,hc,by rw [inflate_gamma,he]⟩

omit [NeZero N] in
/-- Complete beta slots of the smooth Fermat curve suffice. The slot
with sum of numerators N is supplied by the Tate period. -/
theorem beta_mem {K : IntermediateField ℚ ℂ} (ha : AlgNumbers ≤ K) (ht : tau ∈ K)
    (hb : ∀ j : Num N, j.val+1 < N → beta j ∈ K) (j : Num N) :
    beta j ∈ K := by
  have hp := pos j
  have hl := lt j
  by_cases hj : j.val + 1 < N
  · exact hb j hj
  have hn : 2 ≤ N := by omega
  obtain ⟨c,_,he⟩ := beta_last hn
  have hh : j = last hn := by
    apply Subtype.ext
    change j.val = N-1
    omega
  rw [hh,he]
  exact K.mul_mem (ha c.property) ht

omit [NeZero N] in
/-- The normalized power lies in the field of the geometric beta periods
without adjoining an extra root. -/
theorem Y_mem {K : IntermediateField ℚ ℂ} (ha : AlgNumbers ≤ K) (ht : tau ∈ K)
    (hb : ∀ j : Num N, j.val+1 < N → beta j ∈ K) (a : Num N) :
    Y a ∈ K := by
  rw [Y_eq]
  exact K.div_mem (prod_mem fun j _ ↦ zpow_mem (beta_mem ha ht hb j) _) (pow_mem ht _)

/-- Every rational nonpole with a dividing denominator has its explicit
even power in the Fermat and Tate coefficient field. -/
theorem gamma_power_mem {K : IntermediateField ℚ ℂ} (ha : AlgNumbers ≤ K) (ht : tau ∈ K)
    (hb : ∀ j : Num N, j.val+1 < N → beta j ∈ K) (hx : Nonpole x) (h : x.den ∣ N) :
    Complex.Gamma (x : ℂ) ^ (2 * N) ∈ K := by
  by_cases hd : x.den = 1
  · obtain ⟨c,_,he⟩ := integer hx hd
    rw [he]
    exact pow_mem (show (c : ℂ) ∈ K from K.algebraMap_mem c) _
  obtain ⟨a,c,_,he⟩ := reduce_at hx hd h
  rw [he,mul_pow]
  apply K.mul_mem (pow_mem (show (c : ℂ) ∈ K from K.algebraMap_mem c) _)
  have hv := K.mul_mem (Y_mem ha ht hb a) (pow_mem ht N)
  rwa [Y,div_mul_cancel₀ _ (pow_ne_zero _ tau_ne)] at hv

/-- Consequently every such Gamma value is algebraic over the pure
coefficient field, without assuming any period independence. -/
theorem algebraic {K : IntermediateField ℚ ℂ} (ha : AlgNumbers ≤ K) (ht : tau ∈ K)
    (hb : ∀ j : Num N, j.val+1 < N → beta j ∈ K) (hx : Nonpole x) (h : x.den ∣ N) :
    IsAlgebraic K (Complex.Gamma (x : ℂ)) := by
  apply IsAlgebraic.of_pow (Nat.mul_pos (show 0 < 2 by decide) (NeZero.pos N))
  exact isAlgebraic_algebraMap (⟨_,gamma_power_mem ha ht hb hx h⟩ : K)

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
