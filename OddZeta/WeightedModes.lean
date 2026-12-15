module

import Batteries.Tactic.Lint
public import OddZeta.Dual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # OddZeta.WeightedModes · v0.3.0

Weighted reciprocal sums in §7. We retain the ordinary dyadic partition of
frequencies and take the maximum with the coordinate modulus in each factor
of the lower endpoint. This keeps the number of classes independent of the
moduli, including in coordinates where the mode vanishes.
-/

@[expose] public section

namespace OddZeta.Asym

open Finset Real

variable {ι : Type} [Fintype ι]

/-- Product of the coordinate weights for the congruence problem. -/
noncomputable def weightedMode (P : ι → ℕ) (h : ι → ℤ) : ℝ :=
  ∏ i, max (P i : ℝ) ‖h i‖

/-- Positive moduli give a weight of at least one, including at the zero mode. -/
theorem weightedMode_one {P : ι → ℕ} (hP : ∀ i, 1 ≤ P i) (h : ι → ℤ) :
    1 ≤ weightedMode P h :=
  one_le_prod₀ (fun i _ => le_max_of_le_left (by exact_mod_cast hP i))

/-- Lower endpoint of a dyadic class after allowing for the moduli. -/
noncomputable def weightedMass (P g : ι → ℕ) : ℝ :=
  ∏ i, max (P i : ℝ) ((2:ℝ)^(g i))

/-- The class mass is strictly positive. -/
theorem weightedMass_pos (P g : ι → ℕ) : 0 < weightedMass P g :=
  prod_pos (fun _ _ => lt_max_of_lt_right (by positivity))

/-- Each frequency in the class carries at least the class mass. -/
theorem weightedMass_le_mode {P g : ι → ℕ} (hP : ∀ i, 1 ≤ P i)
    {h : ι → ℤ} (hg : dyadic ∘ h = g) :
    weightedMass P g ≤ weightedMode P h := by
  subst g
  apply prod_le_prod₀ (fun _ _ => le_max_of_le_left (Nat.cast_nonneg _))
  intro i _
  exact max_le (le_max_left _ _) ((dyadic_bounds (h i)).1.trans
    (max_le_max (by exact_mod_cast hP i) le_rfl))

/-- A coordinate bound valid for a mode or a difference suffices to
control the full weight by the same class mass. -/
theorem weightedMode_le_mass (P g : ι → ℕ) (h : ι → ℤ)
    (hb : ∀ i, ‖h i‖ ≤ 4 * (2:ℝ)^(g i)) :
    weightedMode P h ≤ 4^Fintype.card ι * weightedMass P g := by
  rw [weightedMass, ← card_univ, ← prod_const, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => le_max_of_le_left (Nat.cast_nonneg _))
  intro i _
  refine max_le ?_ ((hb i).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))

/-- The dual lower bound separates modes and their differences on the
circle. Applying the harmonic estimate costs one logarithm per class. -/
theorem weighted_dyadic_reciprocals (G : Finset (ι → ℤ)) (α : ι → ℝ) (D N : ℕ)
    (P : ι → ℕ) (hP : ∀ i, 1 ≤ P i) {A U : ℝ} (hA : 0 < A) (hu : 1 ≤ U)
    (ht : ∀ h : ι → ℤ, h ≠ 0 → ‖h‖ ≤ 2 * N →
      4^Fintype.card ι ≤ A * (weightedMode P h * distZ (D * freq h α)))
    (g : ι → ℕ) (hU : A * weightedMass P g ≤ U)
    (hc : ∀ h ∈ G, dyadic ∘ h = g) (hz : ∀ h ∈ G, h ≠ 0) (hb : ∀ h ∈ G, ‖h‖ ≤ N) :
    ∑ h ∈ G, (weightedMode P h * distZ (D * freq h α))⁻¹ ≤ 2 * (A * (1 + log U)) := by
  have bound (h) (hh : h ∈ G) (i : ι) : ‖h i‖ ≤ 2 * (2:ℝ)^(g i) := by
    rw [← hc h hh]
    exact (le_max_right _ _).trans (dyadic_bounds (h i)).2
  have sep (h : ι → ℤ) (hne : h ≠ 0) (hn : ‖h‖ ≤ 2 * N)
      (hbox : ∀ i, ‖h i‖ ≤ 4 * (2:ℝ)^(g i)) :
      1 ≤ A * weightedMass P g * distZ (D * freq h α) := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 4^Fintype.card ι)).mp
    rw [mul_one]
    refine (ht h hne hn).trans ?_
    calc
      _ ≤ A * (4^Fintype.card ι * weightedMass P g * distZ (D * freq h α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (weightedMode_le_mass P g h hbox) (distZ_bounds _).1) hA.le
      _ = _ := by ring
  refine separated_reciprocals G (fun h => D * freq h α) (weightedMode P)
    (weightedMass_pos P g) hA hU hu (fun h hh => weightedMass_le_mode hP (hc h hh)) ?_ ?_
  · intro h hh
    apply sep h (hz h hh) ((hb h hh).trans (by linarith))
    intro i
    exact (bound h hh i).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · intro h hh t ht' hne
    rw [← mul_sub, ← freq_sub]
    apply sep (h-t) (sub_ne_zero.mpr hne)
      ((norm_sub_le _ _).trans (by linarith [hb h hh, hb t ht']))
    intro i
    rw [Pi.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith [bound h hh i, bound t ht' i])

variable [DecidableEq ι]

/-- If the coordinate moduli are at most the cutoff, every class mass
is bounded by the same power of the cutoff as in the unweighted case. -/
theorem weightedMass_bound {N : ℕ} (hN : 0 < N) {P g : ι → ℕ}
    (hp : ∀ i, P i ≤ N) (hg : g ∈ classes ι N) :
    weightedMass P g ≤ (N:ℝ)^Fintype.card ι := by
  rw [← card_univ, ← prod_const]
  apply prod_le_prod₀ (fun _ _ => le_max_of_le_left (Nat.cast_nonneg _))
  intro i _
  refine max_le (by exact_mod_cast hp i) ?_
  have hi : g i ≤ Nat.log 2 N := Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hg i))
  exact_mod_cast ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans
    (Nat.pow_log_le_self 2 hN.ne'))

/-- Sum the separated contributions over all admissible dyadic classes. -/
theorem weighted_all_reciprocals (G : Finset (ι → ℤ)) (α : ι → ℝ) (D N : ℕ)
    (P : ι → ℕ) (hN : 0 < N) (hP : ∀ i, 1 ≤ P i) (hp : ∀ i, P i ≤ N)
    {A : ℝ} (ha : 1 ≤ A)
    (ht : ∀ h : ι → ℤ, h ≠ 0 → ‖h‖ ≤ 2 * N →
      4^Fintype.card ι ≤ A * (weightedMode P h * distZ (D * freq h α)))
    (hz : ∀ h ∈ G, h ≠ 0) (hb : ∀ h ∈ G, ‖h‖ ≤ N) :
    ∑ h ∈ G, (weightedMode P h * distZ (D * freq h α))⁻¹ ≤
      ((Nat.log 2 N : ℝ) + 1)^Fintype.card ι *
        (2 * (A * (1 + log (A * (N:ℝ)^Fintype.card ι)))) := by
  have hA := zero_lt_one.trans_le ha
  have hu : 1 ≤ A * (N:ℝ)^Fintype.card ι :=
    one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (by exact_mod_cast hN))
  have hm : ∀ h ∈ G, dyadic ∘ h ∈ classes ι N := fun h hh => mem_classes hN (hb h hh)
  rw [← sum_fiberwise_of_maps_to hm]
  have ht' (g : ι → ℕ) (hg : g ∈ classes ι N) :=
    weighted_dyadic_reciprocals (G.filter fun h => dyadic ∘ h = g) α D N P hP hA hu ht g
      (mul_le_mul_of_nonneg_left (weightedMass_bound hN hp hg) hA.le)
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi => hz i (mem_filter.mp hi).1)
      (fun i hi => hb i (mem_filter.mp hi).1)
  exact (sum_le_sum ht').trans_eq (by rw [sum_const, nsmul_eq_mul, classes_card]; push_cast; rfl)

/-- Uniform weighted reciprocal estimate for every subset of the nonzero
truncated frequencies, given a dual estimate up to twice the cutoff.
The phase vector may already incorporate the coordinate denominators. -/
theorem weighted_reciprocal_power (ι : Type) [Fintype ι] [DecidableEq ι]
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D : ℕ) (P : ι → ℕ) (α : ι → ℝ),
      0 < N → (∀ i, 1 ≤ P i) → (∀ i, P i ≤ N) →
      (∀ h : ι → ℤ, h ≠ 0 → ‖h‖ ≤ 2 * N →
        c * (N:ℝ)^(-(ε/2)) ≤ weightedMode P h * distZ (D * freq h α)) →
      ∀ G : Finset (ι → ℤ), (∀ h ∈ G, h ≠ 0) → (∀ h ∈ G, ‖h‖ ≤ N) →
        ∑ h ∈ G, (weightedMode P h * distZ (D * freq h α))⁻¹ ≤ C*(N:ℝ)^ε := by
  let d := Fintype.card ι
  let t := ε/(2*(d+1:ℝ))
  let η := ε/4
  let A := max 1 ((4:ℝ)^d/c)
  have ht : 0 < t := by unfold t; positivity
  have hη : 0 < η := by unfold η; positivity
  have hr : t*d+2*η+t = ε := by unfold η t; field_simp; ring
  have ha : 1 ≤ A := le_max_left _ _
  have hl := log_nonneg ha
  have hA := zero_lt_one.trans_le ha
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨(1/t/log 2 + 1)^d * (2 * (A * (1 + log A + (2*η+d)/t))), by positivity, ?_⟩
  intro N D P α hN hP hp hdual G hz hb
  have he := dyadic_power hN ha hη ht d
  rw [hr] at he
  refine (weighted_all_reciprocals G α D N P hN hP hp
    (one_le_mul_of_one_le_of_one_le ha (one_le_rpow (by exact_mod_cast hN) (by positivity)))
    ?_ hz hb).trans he
  intro h hh hn
  calc
    _ = ((4:ℝ)^d/c) * (N:ℝ)^(2*η) * (c * (N:ℝ)^(-(ε/2))) := by
      rw [show 2*η = ε/2 by unfold η; ring, Real.rpow_neg (by positivity)]
      unfold d
      field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (hdual h hh hn) (by positivity) (by positivity)

end OddZeta.Asym

#lint+ docBlameThm
