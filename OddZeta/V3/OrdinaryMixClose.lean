module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixPrepared
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixClose · v3.0.0

Simultaneous affine lower bound on retained and discarded coordinates.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open FreeStarts

variable {v : Ultrafilter ℕ} {S : Finset Nat.Primes}
    {ι : Type} [Fintype ι] {l : ι → Coordinate}

/-- Apply the common matrix on the coordinates whose relative errors
tend to zero. Empty families are handled by the normalized index. -/
theorem close_case (C : CoordinateSubspace) (hu : (v:Filter ℕ) ≤ atTop)
    (hL : Periods l) (hi : InitialLI l) (hsup : ∀ i, support (l i) ⊆ S)
    (e : ι → ℕ → ℕ) (a : ι → ℕ → ℤ)
    (ha : ∀ i, ∀ᶠ n in (v:Filter ℕ), a i n ≠ 0)
    (h : ∀ i, Tendsto (fun n => values l n i (e i n) / a i n) (v:Filter ℕ) (𝓝 1)) :
    ¬ Saving v (fun n => (n:ℝ) * localWeight S n *
      ∏ i, cost S (values l n i (e i n)) (a i n)) := by
  classical
  intro hs
  cases isEmpty_or_nonempty ι with
  | inl hem =>
    obtain ⟨n,hn,ht⟩ := (((eventually_gt_atTop (0:ℕ)).filter_mono hu).and
      ((hs.limit hu).eventually (gt_mem_nhds one_pos))).exists
    simp only [Finset.univ_eq_empty, prod_empty, mul_one] at ht
    exact ht.not_ge (index_weight S hn)
  | inr hne =>
    let R := fun i => Classical.choice
      (prepare C hu (l i) (hi.ne_zero i) (hsup i) (ha i) (e := e i) (h i))
    have hp := Slow.prod (x := fun i n => |(R i).p n|) hu (fun i => (R i).slow.abs) univ
    apply no_affine_saving C hu (m := fun i => (R i).m) (fun i => alpha (l i)) hL.mem
      (fun i => (R i).b) (fun i => (R i).coeff) (fun i => (R i).d) hi
      (fun i => (R i).delay) (fun i => (R i).allowed) (fun i => (R i).limit)
    apply (hs.mul hp hu).mono
    filter_upwards [eventually_all.mpr (fun i => (R i).bound)] with n hn
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (weight_nonneg _ _))
      (prod_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (weight_nonneg _ _))))]
    apply le_trans _ (le_abs_self _)
    rw [mul_assoc ((n:ℝ) * localWeight S n), ← prod_mul_distrib]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _))
    exact prod_le_prod₀ (fun _ _ => mul_nonneg (abs_nonneg _) (weight_nonneg _ _))
      (fun i _ => hn i)

/-- The product lower bound on arbitrary choices of corrections and delays.
A coordinate is retained precisely when its relative error tends to zero.
The set of retained coordinates need not be chosen in advance. -/
theorem no_saving_mix (C : CoordinateSubspace) (hu : (v:Filter ℕ) ≤ atTop)
    (hL : Periods l) (hi : InitialLI l) (hsup : ∀ i, support (l i) ⊆ S)
    (e : ι → ℕ → ℕ) (a : ι → ℕ → ℤ)
    (ha : ∀ i, ∀ᶠ n in (v:Filter ℕ), a i n ≠ 0) :
    ¬ Saving v (fun n => (n:ℝ) * localWeight S n *
      ∏ i, cost S (values l n i (e i n)) (a i n)) := by
  classical
  intro hs
  let P := fun i => Tendsto (fun n => values l n i (e i n) / a i n) (v:Filter ℕ) (𝓝 1)
  let good := {i // P i}
  let bad := {i // ¬ P i}
  let F := fun n i => cost S (values l n i (e i n)) (a i n)
  have hind : InitialLI (fun i : good => l i.val) := by
    unfold InitialLI at hi ⊢
    convert hi.comp (Option.map (fun i : good => i.val))
      (Option.map_injective Subtype.val_injective) using 1
    funext i
    cases i <;> rfl
  have hbad (i : bad) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in (v:Filter ℕ), δ ≤ F n i.val :=
    discarded S (ha i.val) i.property
  choose δ hd hd' using hbad
  let D := ∏ i : bad, δ i
  have hD : 0 < D := prod_pos (fun i _ => hd i)
  apply close_case (l := fun i : good => l i.val) C hu
    (fun i => hL i.val) hind (fun i => hsup i.val) (fun i => e i.val) (fun i => a i.val)
    (fun i => ha i.val) (fun i => i.property)
  apply (hs.mul (Slow.const hu D⁻¹) hu).mono
  filter_upwards [eventually_all.mpr hd'] with n hn
  have hprod : D ≤ ∏ i : bad, F n i.val :=
    prod_le_prod₀ (fun i _ => (hd i).le) (fun i _ => hn i)
  have hnn : 0 ≤ (n:ℝ) * localWeight S n * ∏ i : good, F n i.val :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _))
      (prod_nonneg (fun _ _ => cost_nonneg _ _ _))
  change |(n:ℝ) * localWeight S n * ∏ i : good, F n i.val| ≤
    |(n:ℝ) * localWeight S n * (∏ i, F n i) * D⁻¹|
  rw [abs_of_nonneg hnn]
  apply le_trans _ (le_abs_self _)
  rw [← div_eq_mul_inv, le_div_iff₀ hD, ← Fintype.prod_subtype_mul_prod_subtype P (F n),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod hnn

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
