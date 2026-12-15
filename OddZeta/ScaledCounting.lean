module

import Batteries.Tactic.Lint
public import OddZeta.Narrow
public import OddZeta.ScaledDual
public import OddZeta.LocalResidue
public import OddZeta.ExactParts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.ScaledCounting · v0.3.1
The coordinate subspace input implies the simultaneous congruence estimate. -/

@[expose] public section
namespace OddZeta.Asym
open Finset Curve Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The frequency cost for the scaled affine phases, uniform in the moduli. -/
theorem scaled_smooth (H : CoordinateSubspace) (S : Finset Nat.Primes) {α : ι → ℝ}
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hα : LinearIndependent ℚ (fun i : Option ι => i.elim 1 α)) (b : ι → ℝ)
    {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ N D : ℕ, D ≤ N → sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, P i ≤ N) → (∀ i, sPart S (P i) = P i) →
      ∀ T : Finset ℕ, (∃ n₀ : ℕ, T = (range T.card).image (fun j => n₀ + D*j)) →
      ∀ I : ι → Arc, (∀ i, (I i).width ≤ 1/(P i:ℝ)) →
      NarrowEstimate m N T (fun n i => α i / P i * n + b i / P i)
        (C * (N:ℝ)^(η * (Fintype.card ι + (1:ℝ)))) ((N:ℝ)^η/N) I := by
  obtain ⟨c,hc,hdual⟩ := scaled_dual H S hF hα (half_pos hη)
  have hc' : 0 < c * (2:ℝ)^(-(η/2)) := by positivity
  obtain ⟨C,hC,hrec⟩ := weighted_reciprocal_power ι hη hc'
  refine ⟨6^Fintype.card ι * C * (m:ℝ)^η, by positivity, ?_⟩
  intro N D hd hD P hpN hp T hT I hi J hJ hs a
  have hd0 : 0 < D := hD ▸ sPart_pos S D
  have hn : 0 < N := hd0.trans_le hd
  have hP (i : ι) : 1 ≤ P i := hp i ▸ sPart_pos S (P i)
  have hnm := Nat.le_mul_of_pos_left N hm
  have hn2 := hnm.trans (Nat.le_mul_of_pos_left (m*N) (by decide : 0 < 2))
  let w := fun i => α i / (P i:ℝ)
  have hl (h : ι → ℤ) (hne : h ≠ 0) (hb : ‖h‖ ≤ 2 * (↑(m*N):ℝ)) :
      c * (2:ℝ)^(-(η/2)) * (↑(m*N):ℝ)^(-(η/2)) ≤ weightedMode P h * distZ (D * freq h w) := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    have hcast : (↑(2*(m*N)):ℝ) = 2*↑(m*N) := by push_cast; ring
    rw [← hcast]
    exact hdual _ D (hd.trans hn2) hD P (fun i => (hpN i).trans hn2) hp h hne (hcast.symm ▸ hb)
  have hdist (h : ι → ℤ) (hne : h ≠ 0) (hb : ‖h‖ ≤ ↑(m*N)) :
      0 < distZ (D * freq h w) := by
    have hl' := hl h hne (hb.trans (by have := norm_nonneg h; linarith))
    have hh : 0 < weightedMode P h * distZ (D * freq h w) := lt_of_lt_of_le (by positivity) hl'
    exact pos_of_mul_pos_right hh (zero_le_one.trans (weightedMode_one hP h))
  have hb := narrow_by_sum hm hn T hd0 hT hP hpN w (fun i => b i / P i)
    hdist hη I hi J hJ hs a
  have hu := hrec _ D P w (Nat.mul_pos hm hn) hP (fun i => (hpN i).trans hnm) hl
    ((modes ι (m*N)).erase 0) (fun _ hh => (mem_erase.mp hh).1)
    (fun _ hh => modes_bound (mem_erase.mp hh).2)
  refine hb.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_)
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    mul_add, mul_one, Real.rpow_add (by positivity), Real.rpow_mul_natCast (by positivity)]
  ring

/-- Arbitrary supported scaling of all coordinates in the box estimate. -/
theorem scaled_discrepancy (H : CoordinateSubspace) (S : Finset Nat.Primes) {α b : ι → ℝ}
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hα : LinearIndependent ℚ (fun i : Option ι => i.elim 1 α)) (u : ℕ → ι → ℝ)
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n+b i))) : ScaledDiscrepancy S u := by
  intro ε hε
  let η := ε / (Fintype.card ι + (1:ℝ))
  have hη : 0 < η := by unfold η; positivity
  have hηε : η ≤ ε := div_le_self hε.le (by simp)
  obtain ⟨m,hm,he⟩ := choose_order hη
  obtain ⟨C,hC,h⟩ := scaled_smooth H S hF hα b hη hm
  let B := 4*(Fintype.card ι:ℝ)*(2*m+6)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨C+B+2,by positivity,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually (displacement hu hη),
    eventually_ge_atTop (1:ℝ)] with X hx hX
  intro D hD hd P hP hpx a I hi
  let N := ⌊X⌋₊
  have hdn : D ≤ N := Nat.le_floor hd
  have hp : 0 < D := hD ▸ sPart_pos S D
  have hn : 0 < N := hp.trans_le hdn
  have hf : (N:ℝ) ≤ X := Nat.floor_le (zero_le_one.trans hX)
  have hw : ∀ n ∈ block X D a, ∀ i, |α i / P i * n + b i / P i - u n i / P i| ≤
      (N:ℝ)^η/N := by
    intro n hn' i
    have hi' : 1 ≤ P i := hP i ▸ sPart_pos S (P i)
    rw [div_mul_eq_mul_div,← add_div,← sub_div,abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast hi')).trans
      (hx i n (Nat.cast_le.mp (hf.trans (mem_block.mp hn').1)))
  have hs := h N D hdn hD P (fun i => Nat.le_floor (hpx i)) hP _ (block_image hp hd a) I hi
  rw [show η * (Fintype.card ι + (1:ℝ)) = ε from div_mul_cancel₀ _ (by positivity)] at hs
  have ha := narrow_to_sharp hn _ (fun n i => u n i / P i) _ (by positivity) hw I hs
  have hc := smoothing_cost hn hm hη he (block_size hp hd a) (Fintype.card ι)
  have hu' := Real.rpow_le_rpow (Nat.cast_nonneg N) hf hε.le
  have hu'' := (Real.rpow_le_rpow (Nat.cast_nonneg N) hf hη.le).trans
    (Real.rpow_le_rpow_of_exponent_le hX hηε)
  have hv := Real.one_le_rpow hX hε.le
  refine (block_rounding hp hd a I _).trans ?_
  refine (add_le_add (ha.trans (add_le_add le_rfl hc)) le_rfl).trans ?_
  change C * (N:ℝ)^ε + B * (N:ℝ)^η + 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hu' hC.le,
    mul_le_mul_of_nonneg_left hu'' hb, hv]

/-- Theorem 7.1 on the dyadic block, for all congruence classes and supported moduli. -/
theorem residue_discrepancy (H : CoordinateSubspace) (S : Finset Nat.Primes) {α b : ι → ℝ}
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hα : LinearIndependent ℚ (fun i : Option ι => i.elim 1 α)) (u : ℕ → ι → ℝ)
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n+b i))) : ResidueDiscrepancy S u :=
  (scaled_discrepancy H S hF hα u hu).residues

/-- Theorem 7.1 on a dyadic block for exact parts, including signed coordinates. -/
theorem exact_discrepancy (H : CoordinateSubspace) (S : Finset Nat.Primes) {α b : ι → ℝ}
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hα : LinearIndependent ℚ (fun i : Option ι => i.elim 1 α)) (u : ℕ → ι → ℝ)
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n+b i))) : ExactDiscrepancy S u := by
  apply (residue_discrepancy H S hF hα u hu).exactParts
  apply eventually_all.mpr
  intro i
  have hi : α i ≠ 0 := hα.ne_zero (some i)
  have ha := abs_pos.mpr hi
  filter_upwards [displacement hu (by norm_num : (0:ℝ) < 1), eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((|b i|+2)/|α i|))]
    with n he hn ht
  intro hz
  have hm := abs_sub_round (u n i)
  rw [hz,Int.cast_zero,sub_zero] at hm
  have he' := he i n le_rfl
  rw [Real.rpow_one,div_self (by positivity)] at he'
  have hp := (div_lt_iff₀ ha).mp ht
  have hh := abs_sub_abs_le_abs_sub (α i*n+b i) (u n i)
  have hk := abs_sub_abs_le_abs_sub (α i*n) (-(b i))
  rw [sub_neg_eq_add,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at hk
  linarith

end OddZeta.Asym

#lint+ docBlameThm
