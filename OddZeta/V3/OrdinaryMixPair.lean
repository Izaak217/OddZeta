module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSlopes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixPair · v3.0.0

The ordinary one-coordinate estimate directly from the two forms in dimension two.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

/-- The two-dimensional argument for a single ordinary coordinate gives
a quantitative bound for all signed nonzero pairs. The correction need
not be primitive, near the slope, or of bounded height. -/
theorem all_pairs (C : CoordinateSubspace) (S : Finset Nat.Primes)
    {ξ : ℝ} (hx : (ξ:ℂ) ∈ curvePeriodField) (hi : Irrational ξ)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : ℤ, p ≠ 0 → q ≠ 0 →
      c * (sPart S (p*q).natAbs:ℝ) * |(q:ℝ)|^(-η) ≤ |(q:ℝ)| * |(q:ℝ)*ξ-p| := by
  obtain ⟨U,hU,covered⟩ := C.coordinate S (Fin 2) (by simp) (pairForms ξ)
    (pair_independent ξ) (pair_coeff hx) η hη
  obtain ⟨d,hd,separate⟩ := union_separation hi U hU
  let K := 2*|ξ|+1
  have hK : 0 < K := by unfold K; positivity
  let c := min (1/2) (min (d/K) (K^(-η)))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,fun p q hp hq => ?_⟩
  have hpos : 0 < |(q:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq)
  have hpart : 0 < (sPart S (p*q).natAbs:ℝ) := Nat.cast_pos.mpr (sPart_pos S _)
  have hb : (sPart S (p*q).natAbs:ℝ) ≤ |(p:ℝ)| * |(q:ℝ)| := by
    rw [← abs_mul,← Int.cast_mul,← Int.cast_abs,← Nat.cast_natAbs]
    exact Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hp hq)) (sPart_dvd S _))
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos (one_le_abs_cast hq)
    (neg_nonpos.mpr hη.le)
  by_cases hs : |(p:ℝ)| ≤ K * |(q:ℝ)|
  · have hq0 : ![q,p] ≠ (0 : Fin 2 → ℤ) := fun h => hq (congrFun h 0)
    have hh : ‖![q,p]‖ ≤ K * |(q:ℝ)| := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      fin_cases i
      · change ‖q‖ ≤ _
        rw [Int.norm_eq_abs]
        exact le_mul_of_one_le_left hpos.le (by unfold K; linarith [abs_nonneg ξ])
      · change ‖p‖ ≤ _
        rwa [Int.norm_eq_abs]
    by_cases he : |(q:ℝ)| * |(q:ℝ)*ξ-p| * (sPart S (p*q).natAbs:ℝ)⁻¹ ≤
        ‖![q,p]‖ ^ (-η)
    · have hw := covered ![q,p] hq0 (by rw [pair_arch,pair_finite S hq hp]; exact he)
      have e : (fun j => (![q,p] j:ℚ)) = ![(q:ℚ),(p:ℚ)] := by
        funext j
        fin_cases j <;> rfl
      rw [e] at hw
      have hu := separate q p hq hw
      have hcd : c ≤ d/K := (min_le_right _ _).trans (min_le_left _ _)
      calc
        _ ≤ (d/K) * (K * |(q:ℝ)| * |(q:ℝ)|) * 1 :=
          mul_le_mul (mul_le_mul hcd (hb.trans (mul_le_mul_of_nonneg_right hs hpos.le))
            hpart.le (by positivity)) hpow (by positivity) (by positivity)
        _ = |(q:ℝ)| * (d * |(q:ℝ)|) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hu hpos.le
    · have htop : (K * |(q:ℝ)|)^(-η) ≤ ‖![q,p]‖^(-η) :=
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hq0) hh (neg_nonpos.mpr hη.le)
      rw [Real.mul_rpow hK.le hpos.le] at htop
      have hg := htop.trans (le_of_not_ge he)
      rw [← div_eq_mul_inv,le_div_iff₀ hpart] at hg
      rw [mul_right_comm]
      have hck : c ≤ K^(-η) := (min_le_right _ _).trans (min_le_right _ _)
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hck (by positivity)) hpart.le) hg
  · have hu := abs_sub_le (p:ℝ) ((q:ℝ)*ξ) 0
    rw [sub_zero,sub_zero,abs_sub_comm,abs_mul] at hu
    have hl : (1/2)*|(p:ℝ)| ≤ |(q:ℝ)*ξ-p| := by
      unfold K at hs
      linarith only [hu,hs,hpos]
    calc
      _ ≤ (1/2) * (|(p:ℝ)| * |(q:ℝ)|) * 1 :=
        mul_le_mul (mul_le_mul (min_le_left _ _) hb hpart.le (by positivity))
          hpow (by positivity) (by positivity)
      _ = |(q:ℝ)| * ((1/2)*|(p:ℝ)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hpos.le

/-- The sharp pointwise lower exponent for every nonzero ordinary
correction follows already from the two-dimensional instance of (C). -/
theorem ordinary_lower (C : CoordinateSubspace) (S : Finset Nat.Primes)
    {x : ℝ} (hx : (x:ℂ) ∈ curvePeriodField) (hi : Irrational x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℤ, a ≠ 0 →
      (n:ℝ)^(-1-ε) * (sPart S n:ℝ) * (sPart S a.natAbs:ℝ) < |(n:ℝ)*x-a| := by
  obtain ⟨c,hc,h⟩ := all_pairs C S hx hi (half_pos hε)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-(ε/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (gt_mem_nhds hc)] with n hn he
  intro a ha
  have hp : 0 < (n:ℝ) := by positivity
  have hu := h a n ha (by positivity)
  rw [Int.natAbs_mul,Int.natAbs_natCast,sPart_mul S (Int.natAbs_ne_zero.mpr ha) hn.ne',
    Nat.cast_mul,Int.cast_natCast,abs_of_pos hp] at hu
  apply lt_of_mul_lt_mul_left _ hp.le
  apply lt_of_lt_of_le _ hu
  have hs : 0 < (sPart S a.natAbs:ℝ) * (sPart S n:ℝ) * (n:ℝ)^(-(ε/2)) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (sPart_pos _ _)) (Nat.cast_pos.mpr (sPart_pos _ _)))
      (Real.rpow_pos_of_pos hp _)
  have hm := mul_lt_mul_of_pos_right he hs
  rw [show -1-ε = -(ε/2) + -(ε/2) - 1 by ring,Real.rpow_sub_one hp.ne',Real.rpow_add hp]
  convert hm using 1
  · field_simp
  · ring

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
