module

import Batteries.Tactic.Lint
public import OddZeta.SingleRow
public import OddZeta.WitnessCount
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.WitnessHeight · v0.3.1

From the local order and intersection inputs to the integer filters of
§9.1. Passing those filters transfers the limit of the center to the
actual reduced denominator, uniformly over the whole block.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Witness

open Asym Curve Approx Kernel Filter Finset
open scoped Topology

open SingleRow Real

/-- Inputs for one correction rule, with common prime sets in the two
uses of the single-row argument. They are needed only on late blocks.
The constants may depend on the coordinate but not on the block. -/
def OrderInputs (q W : ℕ → ℕ) : Prop :=
  ∃ A C D : ℝ, 0 < A ∧ 0 < C ∧ 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∃ (P : Finset ℕ) (M : ℕ → Finset ℕ),
      mass P ≤ A * X ∧ (∀ n ∈ Ico X (2*X), M n ⊆ P) ∧
      (∀ n ∈ Ico X (2*X), 0 < q n ∧ 0 < W n ∧
        LocalOrders (q n) (W n) (M n) D ((budget X : ℝ) * log 2)) ∧
      (∀ n ∈ Ico X (2*X), ∀ m ∈ Ico X (2*X), n < m →
        mass (M n ∩ M m) ≤ C * (entropy X ((m : ℝ) - n) + log X^2))

/-- The late-block estimate follows from the single-row theorem with
its numerical thresholds absorbed by the logarithm. -/
theorem OrderInputs.bound {q W : ℕ → ℕ} (h : OrderInputs q W) :
    ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      (((Ico X (2*X)).filter fun n => ¬ band X (q n) (W n)).card:ℝ) ≤
        K * (log X)^4 := by
  obtain ⟨A,C,D,hA,hC,hD,he⟩ := h
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨4*A*D*shrink A C D*16^4,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ), he,
    ht.eventually (eventually_ge_atTop ((16:ℝ)^3 * (4:ℕ).factorial)),
    ht.eventually (eventually_ge_atTop ((4*A*C*D^2)^3 * (7:ℕ).factorial))]
      with X hx hX hsize hlarge
  obtain ⟨P,M,hU,hM,ho,hp⟩ := hX
  exact binary_tail P M q W hx hA hC hD hsize hlarge hU hM ho hp

/-- Ordinary coordinates impose no denominator test. Their centers and
denominators may both be chosen equal to one. -/
theorem ordinary_band (X : ℕ) : band X 1 1 := by
  have he : 1 ≤ 2^budget X := Nat.one_le_pow _ _ (by decide)
  simpa only [band, mul_one, and_self] using he

variable {ι : Type} {u : ℕ → ι → ℝ} {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ}

/-- The single-row inputs suffice coordinate by coordinate. The first
alternative handles ordinary coordinates, the second actual denominators. -/
theorem sparse_of_orders (h : ∀ i, ((∀ n m, q n i m = 1) ∧ (∀ n, W n i = 1)) ∨
    OrderInputs (fun n => q n i (round (u n i))) (fun n => W n i)) :
    Sparse u q W := by
  intro i
  rcases h i with ⟨hq,hW⟩ | hi
  · refine ⟨0,Eventually.of_forall (fun X => ?_)⟩
    simp [rejected, hq, hW]
  · exact hi.bound

/-- The integer budget is sublinear even with both rounding operations. -/
theorem budget_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → (budget X:ℝ)*log 2 / n < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (log 2/ε)
  filter_upwards [eventually_gt_atTop (2^N:ℕ), eventually_gt_atTop (1:ℕ)] with X hx hx'
  intro n hn
  let L := Nat.clog 2 X
  have hL : N < L := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hx
  have hL' : (0:ℝ) < L := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hL)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hx'.trans_le hn))
  have hb : (budget X:ℝ) * L ≤ n := by
    exact_mod_cast (Nat.div_mul_le_self X L).trans hn
  have hm : log 2 / (L:ℝ) < ε := by
    rw [div_lt_iff₀ hL',mul_comm]
    exact (div_lt_iff₀ hε).mp (hN.trans (Nat.cast_lt.mpr hL))
  refine lt_of_le_of_lt ?_ hm
  rw [div_le_div_iff₀ hn' hL',mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hb (log_pos (by norm_num : (1:ℝ) < 2)).le).trans_eq
    (mul_comm _ _)

/-- The two exact integer tests give a nonasymptotic logarithmic bound. -/
theorem band_log {X z w : ℕ} (hw : 0 < w) (h : band X z w) :
    0 < z ∧ |log z - log w| ≤ (budget X:ℝ) * log 2 := by
  have hz : 0 < z := Nat.pos_of_ne_zero fun he => by
    have ht := h.1
    rw [he,mul_zero] at ht
    exact hw.not_ge ht
  have lower := log_le_log (Nat.cast_pos.mpr hw) (Nat.cast_le.mpr h.1)
  have upper := log_le_log (Nat.cast_pos.mpr hz) (Nat.cast_le.mpr h.2)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    log_mul (by positivity) (by positivity), log_pow] at lower upper
  exact ⟨hz,abs_le.mpr ⟨by linarith only [lower],by linarith only [upper]⟩⟩

/-- Every passing row, in particular the row selected using rational
arithmetic, has the limiting height of its own center. -/
theorem height_transfer [Fintype ι] {L : ι → ℝ}
    (hw : ∀ i, ∀ᶠ n in atTop, 0 < W n i)
    (hl : ∀ i, Tendsto (fun n => log (W n i) / n) atTop (𝓝 (L i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → ∀ i, ∀ z : ℕ,
      band X z (W n i) → 0 < z ∧ |log z/n - L i| < ε := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ i,
      0 < W n i ∧ |log (W n i)/n - L i| < ε/2 := by
    apply eventually_all.mpr
    intro i
    exact (hw i).and (by simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (hl i) (ε/2) (half_pos hε)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop N, budget_small (half_pos hε)] with X hx hb
  intro n hn i z hz
  obtain ⟨hw',ht⟩ := hN n (hx.trans hn) i
  obtain ⟨hp,hs⟩ := band_log hw' hz
  have hu : |log z/n - log (W n i)/n| < ε/2 := by
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans_lt (hb n hn)
  exact ⟨hp,(abs_sub_le _ _ _).trans_lt ((add_lt_add hu ht).trans_eq (add_halves ε))⟩

/-- The center positivity needed in the logarithmic transfer is already
implied by the local order hypotheses. -/
theorem OrderInputs.center_pos {a w : ℕ → ℕ} (h : OrderInputs a w) :
    ∀ᶠ n in atTop, 0 < w n := by
  obtain ⟨_,_,_,_,_,_,he⟩ := h
  filter_upwards [he, eventually_gt_atTop (0:ℕ)] with n hn hp
  obtain ⟨_,_,_,_,ho,_⟩ := hn
  exact (ho n (mem_Ico.mpr ⟨le_rfl, by omega⟩)).2.1

/-- Ordinary coordinates contribute a trivial height and have no exceptions. -/
theorem ordinary_sparse (u : ℕ → ι → ℝ) :
    Sparse u (fun _ _ _ => 1) (fun _ _ => 1) :=
  sparse_of_orders (fun _ => Or.inl ⟨fun _ _ => rfl,fun _ => rfl⟩)

end OddZeta.Witness
end

#lint+ docBlameThm
