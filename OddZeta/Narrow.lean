module

import Batteries.Tactic.Lint
public import OddZeta.Counting
public import OddZeta.WeightedModes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Floor.Ring
public import OddZeta.Prescribed
public import OddZeta.Moments
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
/-! # OddZeta.Narrow · v0.3.0
Simultaneous narrow windows in the prescribed-residue estimate of Section 7. -/

@[expose] public section
namespace OddZeta.Asym
open Finset
variable {ι : Type} [Fintype ι]

/-- Smooth estimates need only hold for the window sizes used by the sandwich. -/
def NarrowEstimate (m N : ℕ) (T : Finset ℕ) (x : ℕ → ι → ℝ) (E δ : ℝ) (I : ι → Arc) : Prop :=
  ∀ J : ι → ℕ, (∀ i, J i ≤ gridLen (m*N)) →
    (∀ i, (J i:ℝ)/gridLen (m*N) ≤ (I i).width + (4*δ + 1/gridLen (m*N))) →
    ∀ a : ι → ℝ, |(∑ n ∈ T, score m N J a (x n)) - T.card * scoreVol m N J| ≤ E

/-- Transfer the smooth estimate to all box counts with a coordinatewise error δ.
This also covers wrapping intervals and endpoint conventions. -/
theorem narrow_to_sharp {m N : ℕ} (hN : 0 < N) (T : Finset ℕ) (u x : ℕ → ι → ℝ)
    {δ E : ℝ} (hδ : 0 < δ) (hu : ∀ n ∈ T, ∀ i, |x n i - u n i| ≤ δ)
    (I : ι → Arc) (hs : NarrowEstimate m N T x E δ I) :
    |(boxCount T u I:ℝ) - T.card * boxVol I| ≤ E +
      T.card * Fintype.card ι * (leakage m N δ + (4*δ + 1/gridLen (m*N))) := by
  classical
  let L := gridLen (m*N)
  let U := fun i => upperLength (I i) δ L
  let V := fun i => lowerLength (I i) δ L
  let A := fun i => (I i).start - 2*δ
  let B := fun i => (I i).start + 2*δ
  let f := fun n i => if (I i).contains (u n i) then (1:ℝ) else 0
  have hf (n : ℕ) (i : ι) : 0 ≤ f n i ∧ f n i ≤ 1 := by
    unfold f
    split <;> simp
  have hU (i : ι) : U i ≤ gridLen (m*N) := (lengths_bound _ hδ.le _).1
  have hV (i : ι) : V i ≤ gridLen (m*N) := (lengths_bound _ hδ.le _).2
  have hℓ : 0 ≤ leakage m N δ := by unfold leakage; positivity
  have hp : 0 ≤ 4*δ + 1/(gridLen (m*N):ℝ) := by positivity
  have hsmall (i : ι) : (V i:ℝ)/gridLen (m*N) ≤ (I i).width + (4*δ + 1/gridLen (m*N)) := by
    refine le_trans ?_ (le_add_of_nonneg_right hp)
    rw [div_le_iff₀ (Nat.cast_pos.mpr (gridLen_pos _))]
    have hle : ((I i).width - 4*δ)*L ≤ (I i).width*L :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (Nat.cast_nonneg _)
    exact (Nat.cast_le.mpr (Nat.floor_mono hle)).trans
      (Nat.floor_le (mul_nonneg (I i).nonneg (Nat.cast_nonneg _)))
  have hvolU : scoreVol m N U ≤ boxVol I + Fintype.card ι * (4*δ + 1/gridLen (m*N)) := by
    rw [← card_univ]
    exact prod_error univ _ _ hp (fun i => gridLength_bounds (hU i))
      (fun i => ⟨(I i).nonneg,(I i).le_one⟩) (fun i => upperLength_vol _ hδ.le (gridLen_pos _))
  have hvolV : boxVol I ≤ scoreVol m N V + Fintype.card ι * (4*δ + 1/gridLen (m*N)) := by
    rw [← card_univ]
    exact prod_error univ _ _ hp (fun i => ⟨(I i).nonneg,(I i).le_one⟩)
      (fun i => gridLength_bounds (hV i)) (fun i => lowerLength_vol _ _ (gridLen_pos _))
  have h₁ (n : ℕ) (hn : n ∈ T) :
      (∏ i, f n i) ≤ score m N U A (x n) + Fintype.card ι * leakage m N δ := by
    rw [← card_univ]
    apply prod_error univ _ _ hℓ (hf n)
      (fun i => sampleWindow_bounds m hN (hU i) (A i) (x n i))
    intro i
    unfold f
    split
    · exact sampleWindow_upper _ hN _ hδ (hu n hn i) (by assumption)
    · exact add_nonneg (sampleWindow_bounds m hN (hU i) _ _).1 hℓ
  have h₂ (n : ℕ) (hn : n ∈ T) :
      score m N V B (x n) ≤ (∏ i, f n i) + Fintype.card ι * leakage m N δ := by
    rw [← card_univ]
    apply prod_error univ _ _ hℓ (fun i => sampleWindow_bounds m hN (hV i) (B i) (x n i)) (hf n)
    intro i
    unfold f
    split
    · exact (sampleWindow_bounds m hN (hV i) _ _).2.trans (le_add_of_nonneg_right hℓ)
    · rw [zero_add]
      exact sampleWindow_lower _ hN _ hδ (hu n hn i) (by assumption)
  have h₃ := sum_le_sum h₁
  have h₄ := sum_le_sum h₂
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h₃ h₄
  rw [boxCount_sum,abs_le]
  change -_ ≤ (∑ n ∈ T, ∏ i, f n i) - _ ∧ (∑ n ∈ T, ∏ i, f n i) - _ ≤ _
  constructor
  · linarith only [h₄,(abs_le.mp (hs V hV hsmall B)).1,
      mul_le_mul_of_nonneg_left hvolV (Nat.cast_nonneg T.card)]
  · linarith only [h₃,(abs_le.mp (hs U hU (fun i => upperLength_vol _ hδ.le (gridLen_pos _)) A)).2,
      mul_le_mul_of_nonneg_left hvolU (Nat.cast_nonneg T.card)]

/-- The trivial sum bound sees the short length even at frequency zero. -/
theorem narrow_window_length (m J : ℕ) {N : ℕ} (hN : 0 < N) (a : ℝ) (k : ℤ) :
    ‖windowCoef m N J a k‖ ≤ (J:ℝ)/gridLen (m*N) := by
  have h (x : ℝ) : ‖waveSum J x‖ ≤ (J:ℝ) := by
    unfold waveSum
    exact (norm_sum_le _ _).trans (by simp [wave_norm])
  rw [windowCoef,norm_mul,norm_mul,wave_norm,mul_one,norm_div,norm_natCast]
  exact (mul_le_of_le_one_left (by positivity) (kernelCoef_norm _ hN _)).trans
    (div_le_div_of_nonneg_right (h _) (Nat.cast_nonneg _))

/-- A residue class saves its modulus for frequencies below that modulus. -/
theorem narrow_window {m N J P : ℕ} (hm : 0 < m) (hN : 0 < N)
    (hp : 1 ≤ P) (hpN : P ≤ N) {η : ℝ} (hη : 0 < η)
    (hJ : J ≤ gridLen (m*N))
    (hsmall : (J:ℝ)/gridLen (m*N) ≤ 1/P + (4*((N:ℝ)^η/N) + 1/gridLen (m*N)))
    (a : ℝ) {k : ℤ} (hk : k ∈ band (m*N)) :
    ‖windowCoef m N J a k‖ ≤ 6*(N:ℝ)^η * (max (P:ℝ) ‖k‖)⁻¹ := by
  have hone := Real.one_le_rpow (show 1 ≤ (N:ℝ) by exact_mod_cast hN) hη.le
  have hp' : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hp0 := zero_lt_one.trans_le hp'
  rcases le_total ‖k‖ (P:ℝ) with h | h
  · rw [max_eq_left h, ← div_eq_mul_inv]
    refine (narrow_window_length m J hN a k).trans (hsmall.trans ?_)
    have hg : (P:ℝ) ≤ gridLen (m*N) := by
      exact_mod_cast hpN.trans ((Nat.le_mul_of_pos_left N hm).trans
        (by unfold gridLen; omega))
    have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) hp0 hg
    have h₂ := div_le_div_of_nonneg_left (by positivity : 0 ≤ (N:ℝ)^η) hp0
      (Nat.cast_le.mpr hpN)
    have h₃ := div_le_div_of_nonneg_right hone hp0.le
    rw [mul_div_assoc]
    linarith
  · rw [max_eq_right h]
    have hb := windowCoef_bound m hN hJ a hk
    rw [max_eq_right (hp'.trans h)] at hb
    exact hb.trans (le_mul_of_one_le_left (by positivity) (by linarith))

variable [DecidableEq ι]

/-- Combine the coordinatewise savings into the weighted reciprocal sum. -/
theorem narrow_by_sum {m N : ℕ} (hm : 0 < m) (hN : 0 < N) (T : Finset ℕ)
    {D : ℕ} (hD : 0 < D) (hT : ∃ n₀ : ℕ, T = (range T.card).image (fun j => n₀ + D*j))
    {P : ι → ℕ} (hp : ∀ i, 1 ≤ P i) (hpN : ∀ i, P i ≤ N)
    (α b : ι → ℝ) (hd : ∀ h : ι → ℤ, h ≠ 0 → ‖h‖ ≤ ↑(m*N) → 0 < distZ (D * freq h α))
    {η : ℝ} (hη : 0 < η) (I : ι → Arc) (hi : ∀ i, (I i).width ≤ 1/(P i:ℝ)) :
    NarrowEstimate m N T (fun n i => α i*n+b i)
      ((6*(N:ℝ)^η)^Fintype.card ι *
        ∑ h ∈ (modes ι (m*N)).erase 0, (weightedMode P h * distZ (D * freq h α))⁻¹)
      ((N:ℝ)^η/N) I := by
  intro J hJ hs a
  rw [← Real.norm_eq_abs,← Complex.norm_real,score_difference _ hN,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro h hh
  obtain ⟨hne,hmem⟩ := mem_erase.mp hh
  have hc : ‖scoreCoef m N J a h‖ ≤ (6*(N:ℝ)^η)^Fintype.card ι * (weightedMode P h)⁻¹ := by
    rw [scoreCoef,norm_prod,weightedMode,← prod_inv_distrib,← card_univ,← prod_const,
      ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
      narrow_window hm hN (hp i) (hpN i) hη (hJ i)
        ((hs i).trans (add_le_add (hi i) le_rfl)) _ (Fintype.mem_piFinset.mp hmem i))
  rw [norm_mul,mul_inv,← mul_assoc]
  exact mul_le_mul hc (affine_wave_bound T hD hT h α b (hd h hne (modes_bound hmem)))
    (norm_nonneg _) ((norm_nonneg _).trans hc)

end OddZeta.Asym

#lint+ docBlameThm
