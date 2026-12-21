module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitExamples
public import OddZeta.V3.GammaWeightRationalValues
public import OddZeta.V3.GammaWeightFourteenRepair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gamma values of exact denominator over the old field · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


open Beta

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I]
  {B : IntermediateField ℚ ℂ}

/-- On any list of coprime numerators the relative Gamma degree is the
rank of the evaluation matrix of exactly the surviving odd characters. -/
theorem degree (hn : 3 ≤ N) (hp : (Real.pi : ℂ) ∈ B) (hv : GammaToric.Available B N)
    (a : I → Num N) (ha : ∀ i, (a i).val.Coprime N) :
    Algebra.trdeg B (generated B (gamma ∘ a)) =
      ((evaluations (fun i ↦ unit (a i) (ha i))).rank : Cardinal) := by
  have he : unitWeight ∘ (fun i ↦ unit (a i) (ha i)) = weight ∘ a :=
    funext fun i ↦ unit_weight _ _
  rw [GammaToric.degree (by omega) hp hv,← he,evaluation_rank hn]

/-- The independence test for any list of Gamma arguments on one level. -/
theorem gamma_iff (hn : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B) (hv : GammaToric.Available B N)
    (a : I → Num N) :
    AlgebraicIndependent B (gamma ∘ a) ↔ LinearIndependent ℚ (weight ∘ a) := by
  rw [independent_iff_trdeg,GammaToric.degree hn hp hv,Cardinal.mk_fintype,
    linearIndependent_iff_card_eq_finrank_span,Set.finrank]
  exact ⟨fun h ↦ (Nat.cast_injective h).symm,fun h ↦ congrArg Nat.cast h.symm⟩

/-- Prime-power levels require only absence of repetitions and opposite
pairs, even if the table is incomplete. -/
theorem prime_power_iff (hn : IsPrimePow N) (hp : (Real.pi : ℂ) ∈ B)
    (hv : GammaToric.Available B N) (a : I → Num N) (ha : ∀ i, (a i).val.Coprime N) :
    AlgebraicIndependent B (gamma ∘ a) ↔
      Function.Injective a ∧ ∀ i j, (a i).val + (a j).val ≠ N :=
  (gamma_iff hn.one_lt hp hv a).trans (numerator_iff hn a ha)

/-- For a complete reduced section the elementary congruence test decides
independence at every level, including composite levels. -/
theorem complete_iff (hn : 3 ≤ N) (hp : (Real.pi : ℂ) ∈ B) (hv : GammaToric.Available B N)
    (a : I → Num N) (ha : ∀ i, (a i).val.Coprime N) (hc : Fintype.card I = N.totient / 2) :
    AlgebraicIndependent B (gamma ∘ a) ↔
      Function.Injective a ∧ (∀ i j, (a i).val + (a j).val ≠ N) ∧ FullTest N :=
  (gamma_iff (by omega) hp hv a).trans (full_numerator_iff hn a ha hc)

/-- Actual relative degree of the exceptional table at fourteen together
with an independent table obtained by allowing the denominator seven. -/
theorem fourteen_degree (hp : (Real.pi : ℂ) ∈ B) (hv : GammaToric.Available B 14) :
    Algebra.trdeg B (generated B (gamma ∘ Fourteen.labels)) = 2 ∧
      AlgebraicIndependent B (gamma ∘ Fourteen.repaired) := by
  refine ⟨?_,GammaToric.gamma_lower (by decide) hv _ Fourteen.repaired_independent⟩
  rw [GammaToric.degree (by decide) hp hv,Fourteen.labels_rank]
  norm_num
end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
