module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterFixedField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Arithmetic rank on the whole cyclotomic kernel · v3.0.0

This consequence uses no geometric presentation and no fixed-line input.
It applies over an arbitrary finite extension, also when the field contains
the fourth roots of unity.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Finset

variable {I X : Type} [Fintype I] {H : Subgroup Gamma} {w : ℕ}
  {b : I → H → ℚ_[2]} {v : I → X → ℂ}

namespace IntegralSource

variable (D : IntegralSource H w b v)

include D in
/-- A split combination of the arithmetic entries is annihilated by
each integral coordinate. Linear independence of all the marked regulator
readings then kills the covector, including its dyadic coefficients. -/
theorem nonsplit (hv : LinearIndependent ℚ v) (c : I → ℚ_[2]) (hc : c ≠ 0) :
    ¬ ∃ u : ℚ_[2], ∀ g : H, (∑ i, c i * b i g) + u * tate g.val ^ w = u := by
  rintro ⟨u, hu⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ (show c i ≠ 0 from hi)
  obtain ⟨n, hn⟩ := D.coordinates
  obtain ⟨q, r, hr⟩ := hn n (fun _ => le_rfl)
  have hz (k : Fin n) : ∑ j, φ (c j) * (q k (D.c j) : ℚ) = 0 := by
    obtain ⟨E, hE, e⟩ := D.reader (q k)
    have h : ∑ j, c j • b j = fun g => u - u * tate g.val ^ w := by
      funext g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact eq_sub_of_add_eq (hu g)
    have h' := congrArg E h
    simp only [map_sum, map_smul, smul_eq_mul, e, hE] at h'
    have hq (j : I) : c j * (q k (D.c j) : ℚ_[2]) = (q k (D.c j) : ℚ) • c j := by
      rw [Rat.smul_def, Rat.cast_intCast, mul_comm]
    simp_rw [hq] at h'
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, map_zero] using congrArg φ h'
  apply hφ
  refine Fintype.linearIndependent_iff.mp hv (fun j => φ (c j)) ?_ i
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, Rat.smul_def, Pi.zero_apply, ← hr, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  have he := congrArg (fun q : ℚ => (q : ℂ)) (hz k)
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] at he
  simp_rw [← mul_assoc]
  rw [← sum_mul, he, zero_mul]

include D in
/-- Arithmetic rank on the cyclotomic kernel for any independent list
of regulator vectors in a positive weight. -/
theorem kernel_rank (hv : LinearIndependent ℚ v) (hb : ∀ i, b i ∈ entries H w)
    (hw : 0 < w) (hf : H.index ≠ 0) :
    Submodule.span ℚ_[2] (Set.range fun g : {g : H // tate g.val = 1} =>
      fun i => b i g.val) = ⊤ := by
  let T : Triangular I H ℚ_[2] :=
    { t := tate.comp H.subtype
      w := fun _ => w
      b := fun g i => b i g
      comp := fun g l i => hb i g l }
  let v' : I → {g : H // tate g.val = 1} → ℚ_[2] := fun i g => b i g.val
  change Submodule.span ℚ_[2] (Set.range (flip v')) = ⊤
  rw [span_flip_eq_top_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro c hc
  by_cases hc' : c = 0
  · exact fun i => congrFun hc' i
  obtain ⟨x, hx⟩ := tate_infinite
  obtain ⟨n, hn, _, hnH⟩ := H.exists_pow_mem_of_index_ne_zero hf x
  let a : H := ⟨x ^ n, hnH⟩
  have ha : tate a.val ^ w ≠ 1 := by
    change tate (x ^ n) ^ w ≠ 1
    rw [map_pow, ← pow_mul]
    simpa only [pow_zero] using hx.ne (Nat.mul_pos hn hw).ne'
  obtain ⟨l, hl⟩ := nonzero_translation (fun g => ∑ i, c i * b i g)
    (fun g => tate g.val ^ w) (D.nonsplit hv c hc') a ha
  obtain ⟨hk, hd⟩ := T.divide_eq (a := l * a) (b := a * l) (by rw [map_mul, map_mul, mul_comm])
  let k := (l * a)⁻¹ * (a * l)
  have he (i : I) : b i k = b i l + b i a * tate l.val ^ w -
      (b i a + b i l * tate a.val ^ w) := by
    exact (hd i).trans (by rw [T.comp, T.comp]; rfl)
  have h := congrFun hc ⟨k, hk⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v', Pi.zero_apply, he] at h
  apply False.elim
  apply hl
  rw [sum_mul, sum_mul, ← sum_sub_distrib, ← h]
  apply sum_congr rfl
  intro i _
  ring

end IntegralSource

namespace Kummer.Source

variable {B : Type} [AddCommGroup B] (S : Source H B)

/-- Kummer coordinates have full dyadic rank on the restricted cyclotomic
kernel whenever the real logarithms of the moduli are rationally independent. -/
theorem kernel_rank [Module.Finite ℤ B] (x : I → B) (hf : H.index ≠ 0)
    (hi : LinearIndependent ℚ (fun i => Real.log ‖(S.val (x i) : ℂ)‖)) :
    Submodule.span ℚ_[2] (Set.range fun g : {g : H // tate g.val = 1} =>
      fun i => (S.kappa (x i) g.val : ℚ_[2])) = ⊤ := by
  let f := fun i => Real.log ‖(S.val (x i) : ℂ)‖
  let v := fun i (_ : Unit) => -(f i : ℂ) / 2
  have hreg (i : I) (u : Unit) : S.negativeLog (fun _ : Unit => 1) (x i) u = 2 * v i u := by
    change -(f i : ℂ) = 2 * (-(f i : ℂ) / 2)
    ring
  let D := S.integral x _ hreg
  have hv : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hi c ?_
    have h := congrFun hc ()
    simp only [Finset.sum_apply, Pi.smul_apply, v, Rat.smul_def, Pi.zero_apply,
      ← mul_div_assoc, mul_neg, ← sum_div, sum_neg_distrib] at h
    rw [div_eq_zero_iff, neg_eq_zero] at h
    have he := h.resolve_right (by norm_num)
    simp only [Rat.smul_def]
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ratCast,
      Complex.ofReal_zero, f] using he
  have hh := D.kernel_rank hv (fun i => S.entry_mem (x i)) Nat.zero_lt_one hf
  apply top_unique
  rw [← hh]
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  have he : (fun i => S.entry (x i) g.val) =
      (2 : ℚ_[2])⁻¹ • (fun i => (S.kappa (x i) g.val : ℚ_[2])) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, entry, g.property, mul_one, div_eq_mul_inv, mul_comm]
  change (fun i => S.entry (x i) g.val) ∈ _
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

end Kummer.Source

end OddZeta.V3.Character

#lint+ docBlameThm

