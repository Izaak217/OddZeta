module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightDual
public import OddZeta.V3.GammaWeightLogRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full rational annihilator of the conjugate Gamma weights · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Dist

open Character.Distribution


open Submodule

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι]

/-- Every rational weight relation annihilates every odd distribution,
including those that are supported at multiple proper divisors. -/
theorem annihilate (a : ι → Num N) (q : ι → ℚ)
    (hq : ∑ i, q i • weight (a i) = 0) {f : ZMod N → ℂ} (hf : f ∈ space N) :
    ∑ i, (q i : ℂ) * f (a i).val = 0 := by
  let T : (ZMod N → ℂ) →ₗ[ℂ] ℂ := ∑ i, (q i : ℂ) • LinearMap.proj ((a i).val : ZMod N)
  have ht (g : ZMod N → ℂ) : T g = ∑ i, (q i : ℂ) * g (a i).val := by
    simp only [T,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  have hz : space N ≤ LinearMap.ker T := by
    rw [space_eq]
    apply span_le.mpr
    rintro _ ⟨u,rfl⟩
    change T (conjugate u) = 0
    rw [ht]
    have h := congrFun hq u
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
    simp only [conjugate_num,column]
    exact_mod_cast h
  exact (ht f).symm.trans (LinearMap.mem_ker.mp (hz hf))

/-- A real logarithm is old if every rational-linear reading killing the
algebraic logarithms kills it. Linear duals suffice, with no topology. -/
theorem separate {x : ℝ}
    (h : ∀ L : ℝ →ₗ[ℚ] ℂ, logs ≤ LinearMap.ker L → L x = 0) : x ∈ logs := by
  by_contra hx
  have hn : logs.mkQ x ≠ 0 := by
    exact fun he ↦ hx ((Submodule.Quotient.mk_eq_zero logs).mp he)
  obtain ⟨T,hT⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  let L := (Algebra.linearMap ℚ ℂ).comp (T.comp logs.mkQ)
  have hl : logs ≤ LinearMap.ker L := by
    intro y hy
    have he : logs.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero logs).mpr hy
    rw [LinearMap.mem_ker]
    simp only [L,LinearMap.comp_apply,he,map_zero]
  have he := h L hl
  change algebraMap ℚ ℂ (T (logs.mkQ x)) = 0 at he
  exact hT ((map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).mp he)

/-- The Koblitz–Ogus implication for signed logarithms obtained directly
from the distribution relation and the finite Fourier maximum principle. -/
theorem log_relation (a : ι → Num N) (q : ι → ℚ)
    (hq : ∑ i, q i • weight (a i) = 0) :
    (∑ i, q i • centeredLog (((a i).val : ℝ)/N)) ∈ logs := by
  apply separate
  intro L hL
  have h := annihilate a q hq (period_mem L hL)
  simp only [period_num] at h
  rw [map_sum]
  simp only [map_smul]
  simp only [Rat.smul_def]
  exact h

end Dist


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
