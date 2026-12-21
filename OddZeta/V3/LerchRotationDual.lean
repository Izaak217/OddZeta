module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchOrdinaryRoots
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separation of the rotation lattice by its finite characters · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Rotation

open Finset
open scoped Classical

open ZMod Ordinary


variable {N : ℕ} [NeZero N] {I : Type} [Fintype I]

omit [NeZero N] [Fintype I] in
/-- Every finite character factors on a sum into a product. -/
theorem char_sum (χ : AddChar (I → ZMod N) ℂ)
    (s : Finset I) (x : I → I → ZMod N) :
    χ (∑ i ∈ s, x i) = ∏ i ∈ s, χ (x i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,AddChar.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

/-- Express an arbitrary additive character by a list of ordinary integer exponents. -/
theorem char_expr (χ : AddChar (I → ZMod N) ℂ) :
    ∃ a : I → ZMod N, ∀ x : I → ZMod N, χ x = ∏ i, stdAddChar (x i) ^ (a i).val := by
  let b (i : I) := Pi.single (M := fun _ ↦ ZMod N) i 1
  have hn (i : I) : χ (b i) ^ N = 1 := by
    rw [← AddChar.map_nsmul_eq_pow,show N • b i = 0 from by
      ext j; rw [Pi.smul_apply,nsmul_eq_mul,natCast_self,zero_mul,Pi.zero_apply],
      AddChar.map_zero_eq_one]
  choose a ha _ using fun i ↦ phase_unique (hn i)
  refine ⟨a,fun x ↦ ?_⟩
  have hx : x = ∑ i, (x i).val • b i := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,nsmul_eq_mul,natCast_zmod_val]
    simp [b,Pi.single_apply]
  conv_lhs => rw [hx,char_sum]
  refine prod_congr rfl (fun i _ ↦ ?_)
  rw [AddChar.map_nsmul_eq_pow,← ha,← AddChar.map_nsmul_eq_pow,
    ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,nsmul_eq_mul,natCast_zmod_val,
    natCast_zmod_val,mul_comm]

/-- To prove a rotation subgroup full it suffices to rule out its nontrivial
annihilating exponents, including when the common modulus is composite. -/
theorem subgroup_full (S : AddSubgroup (I → ZMod N))
    (h : ∀ a : I → ZMod N, (∀ x ∈ S, (∏ i, stdAddChar (x i) ^ (a i).val) = 1) → a = 0) :
    S = ⊤ := by
  apply top_unique
  intro x _
  apply (QuotientAddGroup.eq_zero_iff x).mp
  apply AddChar.forall_apply_eq_zero.mp
  intro χ
  obtain ⟨a,ha⟩ := char_expr (χ.compAddMonoidHom (QuotientAddGroup.mk' S))
  have hz := h a (fun y hy ↦ by
    rw [← ha,AddChar.compAddMonoidHom_apply,
      show QuotientAddGroup.mk' S y = 0 from (QuotientAddGroup.eq_zero_iff y).mpr hy,
      AddChar.map_zero_eq_one])
  change (χ.compAddMonoidHom (QuotientAddGroup.mk' S)) x = 1
  rw [ha,hz]
  simp

end OddZeta.V3.Lerch.Rotation
end

#lint+ docBlameThm
