module

import Batteries.Tactic.Lint
public import OddZeta.PrimitiveInversion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PrimitiveCutoff · v0.3.1

The uniform common-divisor cutoff of Theorem 8.2. No lower bound
on the widths is used, and the quotient must first escape every bounded set.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Primitive

open Filter Finset Curve Approx
open scoped Topology

variable {ι : Type} [Fintype ι] {α : ι → ℝ} {S : Finset Nat.Primes}
  {X η : ℝ} {D g : ℕ} {P : ι → ℕ} {h : ι → ℝ}

/-- Volume before imposing any coprimality. -/
def vol (X : ℝ) (D : ℕ) (P : ι → ℕ) (h : ι → ℝ) : ℝ :=
  X / D * ∏ i, 2 * h i / P i

/-- Each of the d+1 factors loses one power of the common divisor. -/
theorem vol_div (X : ℝ) (D : ℕ) (P : ι → ℕ) (h : ι → ℝ) (g : ℕ) :
    vol (X/g) D P (fun i => h i/g) = vol X D P h / (g:ℝ)^(Fintype.card ι + 1) := by
  simp only [vol, ← mul_div_assoc, prod_div_distrib, prod_const, card_univ, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Every admissible box has positive volume bounded by the block length. -/
theorem vol_bounds (hx : 0 < X) (hd : 0 < D) (hp : ∀ i, 0 < P i)
    (ht : ∀ i, 0 < h i ∧ h i ≤ 1/2) : 0 < vol X D P h ∧ vol X D P h ≤ X := by
  have hn (i : ι) : 0 < 2 * h i / (P i:ℝ) :=
    div_pos (mul_pos two_pos (ht i).1) (Nat.cast_pos.mpr (hp i))
  have hm : (∏ i, 2 * h i / (P i:ℝ)) ≤ ∏ _i : ι, (1:ℝ) := by
    refine prod_le_prod₀ (fun i _ => (hn i).le) (fun i _ => ?_)
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hp i)), one_mul]
    have : (1:ℝ) ≤ P i := by exact_mod_cast hp i
    linarith [(ht i).2]
  rw [prod_const_one] at hm
  have hh := div_pos hx (Nat.cast_pos.mpr hd)
  exact ⟨mul_pos hh (prod_pos (fun i _ => hn i)), (mul_le_of_le_one_right hh.le hm).trans
    (div_le_self hx.le (by exact_mod_cast hd))⟩

/-- Multiplying the lower bound by the volume scale rules out too small boxes. -/
theorem lower_vol {q : ℕ} (hx : 0 < X) (hd : 0 < D) (hp : ∀ i, 0 < P i)
    (hl : localMass D P / X * X^(-η) < ∏ i, distZ (linRows α q i))
    (hh : ∀ i, distZ (linRows α q i) < h i) : X^(-η) < vol X D P h := by
  have hu : (∏ i, distZ (linRows α q i)) ≤ ∏ i, 2*h i := by
    refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
    linarith [hh i, show 0 ≤ distZ (linRows α q i) from abs_nonneg _]
  have hm : (0:ℝ) < ∏ i, (P i : ℝ) := prod_pos fun i _ => Nat.cast_pos.mpr (hp i)
  have hb := hl.trans_le hu
  rw [localMass] at hb
  rw [vol, prod_div_distrib]
  field_simp at hb ⊢
  linarith

/-- Nonzero numerators hold uniformly over the whole block. -/
theorem nonzero_block (hl : LocalProductLower S (linRows α)) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, X ≤ n → ∀ i, round (linRows α n i) ≠ 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl 1 one_pos)
  filter_upwards [eventually_ge_atTop (N:ℝ)] with X hx
  exact fun n hn => (hN n (Nat.cast_le.mp (hx.trans hn))).1

/-- A common divisor is at most the (d+1)-st root of the volume times X^η. -/
theorem cutoff [Nonempty ι] (hl : LocalProductLower S (linRows α))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α)) (he : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) (P : ι → ℕ) (h : ι → ℝ), (∀ i, h i ≤ 1/2) →
    JointlyPrimitive D P → ∀ n ∈ exactRows S (linRows α) X D P h,
    (content α n:ℝ) < (vol X D P h)^((↑(Fintype.card ι + 1):ℝ)⁻¹) * X^η := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hl.minimum_lower he)
  obtain ⟨j⟩ := ‹Nonempty ι›
  filter_upwards [eventually_ge_atTop (1:ℝ), quotient_large (irrational hi j) Y,
    nonzero_block hl] with X hx hL hne
  have hX : 0 < X := one_pos.trans_le hx
  intro D P h ht hc n hn
  let g := content α n
  have hn' := (mem_exactRows.mp hn).1
  have hg : 0 < g := content_pos (Nat.cast_pos.mp (hX.trans_le hn')).ne'
  obtain ⟨⟨q,hq⟩,hf⟩ := dvd_content.mp (dvd_rfl : g ∣ content α n)
  have hm : g*q ∈ exactRows S (linRows α) X D P h := hq ▸ hn
  have hb := mem_exactRows.mp hm
  have hr := (primitive_division hX hg ht hc hm (hne _ hb.1) (by rwa [← hq])).2
  obtain ⟨hlq,huq,hd,hh⟩ := mem_exactRows.mp hr
  have hgr : (0:ℝ) < g := by exact_mod_cast hg
  have hy := (hL g q hg hb.1 ((hh j).1.trans_le
      (div_le_div_of_nonneg_right (ht j) hgr.le))).resolve_right (not_le.mpr hb.2.1)
  have hm' := hY _ hy D P q ⟨hlq,huq,hd,fun i => (hh i).2⟩
  have hd' : 0 < D := hd ▸ sPart_pos S q
  have hp' (i) : 0 < P i := (hh i).2 ▸ sPart_pos S _
  have hw (i) : 0 < h i := (show 0 ≤ distZ (linRows α n i) from abs_nonneg _).trans_lt
    ((mem_exactRows.mp hn).2.2.2 i).1
  have hv := (vol_bounds hX hd' hp' fun i => ⟨hw i, ht i⟩).1
  have hlt := lower_vol (div_pos hX hgr) hd' hp' hm' (fun i => (hh i).1)
  rw [vol_div] at hlt
  have hz := (Real.rpow_le_rpow_of_nonpos (div_pos hX hgr)
    (div_le_self hX.le (show (1:ℝ) ≤ g by exact_mod_cast hg)) (neg_nonpos.mpr he.le)).trans_lt hlt
  rw [Real.rpow_neg hX.le, inv_eq_one_div, div_lt_div_iff₀
    (Real.rpow_pos_of_pos hX _) (pow_pos hgr _), one_mul] at hz
  refine lt_of_pow_lt_pow_left₀ (Fintype.card ι + 1) (by positivity) ?_
  rw [mul_pow, Real.rpow_inv_natCast_pow hv.le (Nat.succ_ne_zero _)]
  exact hz.trans_le (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (Real.one_le_rpow hx he.le) (Nat.succ_ne_zero _)) hv.le)

end OddZeta.Asym.Primitive
end

#lint+ docBlameThm
