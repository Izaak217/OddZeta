module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSharp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixCleared · v3.0.0

The exponential size of the cleared error on a binary grid
can be read on the very same mixed rows, at every dimension.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Examples

open Real

variable {ι : Type} [Fintype ι] {l : ι → Coordinate} {d : ℕ} {ε : ℝ}

/-- Conversion from scaled bounds to a logarithmic bound, with a
real block endpoint and the actual selected index in the denominator. -/
theorem log_scaled {X n u η : ℝ} (hd : 0 < d) (hx : 1 ≤ X) (hn : X ≤ n)
    (hη : 0 < η) (hη' : η ≤ 1) (hl : log X/X < η/2)
    (hb : X^(-(1/(d:ℝ))-η) < u ∧ u ≤ X^(-(1/(d:ℝ))+η)) :
    |log u/n| < η := by
  have h₀ : 0 < X := one_pos.trans_le hx
  have h₁ : 0 < n := h₀.trans_le hn
  have hu := (rpow_pos_of_pos h₀ _).trans hb.1
  have ha := log_lt_log (rpow_pos_of_pos h₀ _) hb.1
  have hc := log_le_log hu hb.2
  rw [log_rpow h₀] at ha hc
  have h₂ : 1/(d:ℝ) ≤ 1 := one_div_le_one_div_of_le one_pos
    (by exact_mod_cast Nat.succ_le_of_lt hd : (1:ℝ) ≤ d) |>.trans (by simp)
  have hm : -2 ≤ -(1/(d:ℝ))-η := by linarith
  have hp : -(1/(d:ℝ))+η ≤ 2 := by linarith [show 0 < 1/(d:ℝ) by positivity]
  rw [div_lt_iff₀ h₀] at hl
  rw [abs_div,abs_of_pos h₁,div_lt_iff₀ h₁,abs_lt]
  constructor
  · linarith only [ha,hl,mul_le_mul_of_nonneg_right hm (log_nonneg hx),
      mul_le_mul_of_nonneg_left hn hη.le]
  linarith only [hc,hl,mul_le_mul_of_nonneg_right hp (log_nonneg hx),
    mul_le_mul_of_nonneg_left hn hη.le]

/-- The displayed reduced denominator times the absolute error,
expressed as a logarithmic rate per index. -/
def Cleared (l : ι → Coordinate) (ε : ℝ) (z : ℕ × (ι → ℤ)) : Prop :=
  ∀ i, l i = two →
    let r := corrected (l i) z.1 0 (z.2 i)
    let c := (r.den:ℝ)*|zetaReal 7 - (r:ℝ)|
    0 < c ∧ |log c/z.1 - (14-6*log 2)| < ε

/-- The binary spacing contributes 10 log 2 and the reduced height
contributes 14 + 4 log 2. The scaled error contributes rate zero. -/
theorem cleared_on_rows (l : ι → Coordinate) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ z, Row d l X (min (ε/3) 1) z → Cleared l ε z := by
  let η := min (ε/3) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη' : η ≤ 1 := min_le_right _ _
  have hη'' : η ≤ ε/3 := min_le_left _ _
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp spacing η hη)
  have ht : Tendsto (fun X : ℝ => log X/X) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (N:ℝ),
    ht.eventually (gt_mem_nhds (half_pos hη))] with X hx hn hl
  intro z hr i hi
  have h₁ := hr.certificate.block.1
  have hn' : N ≤ z.1 := Nat.cast_le.mp (hn.trans h₁)
  have hQ := hN z.1 hn'
  rw [Real.dist_eq] at hQ
  let r := corrected (l i) z.1 0 (z.2 i)
  let u := |zetaReal 7 - (r:ℝ)|
  have hb : X^(-(1/(d:ℝ))-η) < scale two z.1*u ∧
      scale two z.1*u ≤ X^(-(1/(d:ℝ))+η) := by
    have hs : scale (l i) z.1 = scale two z.1 := by rw [hi]
    have hz : target (l i) = zetaReal 7 := by rw [hi]; rfl
    simpa only [hs,hz] using hr.scaled i
  have hw := log_scaled hd hx h₁ hη hη' hl hb
  have hq := hr.binary i hi
  have hQ' := scale_pos two hr.certificate.positive
  have hu : 0 < u := pos_of_mul_pos_right
    ((rpow_pos_of_pos (one_pos.trans_le hx) _).trans hb.1) hQ'.le
  have hq' : (0:ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  change |log (r.den:ℝ)/z.1 - (14+4*log 2)| < η at hq
  change 0 < (r.den:ℝ)*u ∧ |log ((r.den:ℝ)*u)/z.1 - (14-6*log 2)| < ε
  refine ⟨mul_pos hq' hu,?_⟩
  rw [log_mul hq'.ne' hu.ne',add_div,abs_lt]
  rw [log_mul hQ'.ne' hu.ne',add_div,abs_lt] at hw
  rw [abs_lt] at hq hQ
  constructor <;> linarith only [hQ,hw,hq,hη'']

variable [Nonempty ι]

/-- Include the exponential cleared cost in the common real-block
and subsequent integer selections. -/
theorem Selected.cleared (h : Selected d l) (he : 0 < ε) :
    let η := min (ε/3) 1
    (∀ᶠ X : ℝ in atTop, Sharp d l X η ∧ ∃ z, Row d l X η z ∧ Cleared l ε z) ∧
    ∀ e, Encloses l e → ∀ᶠ X : ℕ in atTop,
      let z := output (program l e) (graph l) ∅ X 1 (fun _ => 1)
      Row d l X η z ∧ Cleared l ε z := by
  have hd : 0 < d := by rw [← h.dimension]; exact Fintype.card_pos
  have hη : 0 < min (ε/3) 1 := lt_min (by positivity) one_pos
  have ht := cleared_on_rows l hd he
  constructor
  · filter_upwards [h.estimates _ hη,ht] with X hs hc
    obtain ⟨hx,z,hz⟩ := hs
    exact ⟨hx,z,hz,hc z hz⟩
  intro e he'
  filter_upwards [h.algorithm e he' _ hη,tendsto_natCast_atTop_atTop.eventually ht]
    with X hr hc
  exact ⟨hr,hc _ hr⟩

end Examples

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
