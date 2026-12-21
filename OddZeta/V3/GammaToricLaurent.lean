module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaToricPacket
public import OddZeta.V3.GammaWeightBeta



/-! # Independent Laurent monomials of complete beta values · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric


open Finset GammaWeight Period
open scoped Classical

variable {N : ℕ} {I : Type} [Fintype I] {B : IntermediateField ℚ ℂ}

/-- The actual beta Laurent expression, including the terminal Tate slot. -/
def period (d : Num N → ℤ) : ℂ := ∏ j, beta j ^ d j

/-- The common multiplier never vanishes. -/
theorem period_ne (d : Num N → ℤ) : period d ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (beta_ne_zero j)

/-- Clearing the poles multiplies every value by the same scalar. -/
theorem period_add (d e : Num N → ℤ) :
    period (fun j => d j + e j) = period d * period e := by
  simp only [period,zpow_add₀ (beta_ne_zero _),prod_mul_distrib]

/-- The geometric and comparison inputs for the holomorphic column
and its rational orbit. The exponents used for geometry are positive. -/
def Available (B : IntermediateField ℚ ℂ) (N : ℕ) [NeZero N] : Prop :=
  ∀ (J : Type) [Fintype J] (d : J → Num N → ℤ) (M : ℤ),
    (∀ i j, 0 < M + d i j) →
    ∃ v : J × (ZMod N)ˣ → ℂ,
      (∀ i, v (i,1) = period (fun j => M + d i j)) ∧
      ∀ c : J × (ZMod N)ˣ → B, Nonempty (Packet d M v c)

/-- The one common shift can be removed outside the coefficient field. -/
theorem deshift {v : I → ℂ} {z : ℂ}
    (h : LinearIndependent B (fun i => z * v i)) : LinearIndependent B v := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  apply h c
  calc
    _ = z * ∑ i, c i • v i := by
      simp only [Algebra.smul_def,mul_sum,mul_left_comm z]
    _ = 0 := by rw [hc,mul_zero]

variable [NeZero N]

/-- Distinct odd valuation functions give linear independence of beta
Laurent monomials over the mixed Tate coefficient field. -/
theorem laurent (hN : 2 ≤ N) (h : Available B N)
    (d : I → Num N → ℤ) (hi : Function.Injective (fun i => symbol (d i))) :
    LinearIndependent B (fun i => period (d i)) := by
  obtain ⟨M,hp,he,hm⟩ := common_shift d
  obtain ⟨v,ev,hv⟩ := h I d M he
  have f := block hN hi hp hm hv
  let j : I → I × (ZMod N)ˣ := fun i => (i,1)
  have e : v ∘ j = fun i => period (fun _ : Num N => M) * period (d i) := by
    funext i
    exact (ev i).trans (period_add _ _)
  apply deshift (z := period (fun _ : Num N => M))
  rw [← e]
  exact f.comp j (fun _ _ eq => congrArg Prod.fst eq)

end OddZeta.V3.GammaToric

#lint+ docBlameThm
