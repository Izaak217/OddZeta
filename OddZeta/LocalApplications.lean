module

import Batteries.Tactic.Lint
public import OddZeta.ExactParts
public import OddZeta.LocalProduct
public import OddZeta.ScaledCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.LocalApplications · v0.3.0

The two minima in §7 with the full prescribed parts of the index and
of every rounded coordinate. The same row witnesses both upper bounds.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym

open Curve Filter Finset Approx

variable {ι : Type}

/-- Membership in the prescribed set of rows, with no restriction on
the sizes of the errors. Signed nearest integers use absolute values. -/
def HasParts (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) (X : ℝ) (D : ℕ)
    (P : ι → ℕ) (n : ℕ) : Prop :=
  X ≤ n ∧ (n:ℝ) < 2*X ∧ sPart S n = D ∧ ∀ i, sPart S (round (u n i)).natAbs = P i

variable [Fintype ι]

/-- Combined modulus M for exact local parts. The product retains
all repeated prime powers, even when the moduli share primes. -/
def localMass (D : ℕ) (P : ι → ℕ) : ℝ := (D:ℝ) * ∏ i, (P i:ℝ)

/-- The combined modulus is nonnegative before imposing support. -/
theorem localMass_nonneg (D : ℕ) (P : ι → ℕ) : 0 ≤ localMass D P :=
  mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => Nat.cast_nonneg _)

/-- Pointwise estimate in §6 after keeping every finite-place factor. -/
def LocalProductLower (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (∀ i, round (u n i) ≠ 0) ∧
    (n:ℝ)^(-ε) * (sPart S n:ℝ) * (∏ i, (sPart S (round (u n i)).natAbs:ℝ)) <
      (n:ℝ) * ∏ i, distZ (u n i)

/-- The product minimum and the minimum of the largest distance,
uniformly for M at most X to the power 1−δ. For each loss ε the
first clause holds on all admissible rows and the second supplies
a single admissible row attaining both upper estimates. -/
def LocalMinima (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
      localMass D P ≤ X^(1-δ) →
    (∀ n : ℕ, HasParts S u X D P n →
      localMass D P/X * X^(-ε) < (∏ i, distZ (u n i)) ∧
      ∃ i, (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^(-ε) ≤ distZ (u n i)) ∧
    (∃ n : ℕ, HasParts S u X D P n ∧
      (∏ i, distZ (u n i)) ≤ localMass D P/X * X^ε ∧
      ∀ i, distZ (u n i) ≤ (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^ε)

variable {S : Finset Nat.Primes} {u : ℕ → ι → ℝ}

/-- The lower bound is uniform even without a size cutoff for the
moduli. Every row provides its own exact local factors. -/
theorem LocalProductLower.minimum_lower (hp : LocalProductLower S u)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) (P : ι → ℕ) (n : ℕ), HasParts S u X D P n →
      localMass D P/X * X^(-ε) < ∏ i, distZ (u n i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp (ε/3) (by positivity))
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (N:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < ε/3)).eventually (eventually_ge_atTop 2)]
    with X hx hN' ht
  intro D P n hn
  obtain ⟨hl,hu,hd,hp'⟩ := hn
  have hx' : 0 < X := by linarith
  have hn' := hx'.trans_le hl
  have hv := (hN n (Nat.cast_le.mp (hN'.trans hl))).2
  simp only [hd,hp'] at hv
  rw [mul_assoc] at hv
  have ha := dyadic_loss he hx ht hn' hu.le
  have hnX : (n:ℝ)/X ≤ 2 := (div_le_iff₀ hx').mpr hu.le
  apply lt_of_mul_lt_mul_left _ hn'.le
  refine lt_of_le_of_lt ?_ hv
  calc
    _ = ((n:ℝ)/X * X^(-ε)) * localMass D P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hnX (by positivity)).trans ha) (localMass_nonneg D P)

/-- The power saving required in §6 implies the affine displacement
bound used for the counts in §7. -/
theorem phase_affine_error {y : ℕ → ℝ} {α β γ : ℝ} (h : PhaseData y α β γ) :
    Err 1 (fun n => y n - (α*n + β)) := by
  apply Asymptotics.IsBigO.of_bound (1 + |γ|)
  filter_upwards [h.expansion.bound, eventually_gt_atTop (0:ℕ)] with n hb hn
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [abs_mul, abs_of_pos hp, mul_comm] at hb
  simp only [Real.norm_eq_abs, pow_one, eps, abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)),
    mul_one_div]
  exact (le_div_iff₀ hp).mpr hb

variable [Nonempty ι]

/-- Combining the count with the pointwise product estimate yields
both minimum exponents on the same real dyadic block. -/
theorem ExactDiscrepancy.local_minima (hd : ExactDiscrepancy S u)
    (hp : LocalProductLower S u) : LocalMinima S u := by
  intro δ hδ ε he
  filter_upwards [eventually_ge_atTop (1:ℝ),hp.minimum_lower he,hd.minimum_upper hδ he]
    with X hx hl hu
  intro D hD P hP hm
  have hx' := zero_lt_one.trans_le hx
  have hA := div_nonneg (localMass_nonneg D P) hx'.le
  have ht := dim_root (Fintype.card_ne_zero (α := ι)) hA hx he
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := hu D hD P hP hm
  have hn (i : ι) : distZ (u n i) ≤ (localMass D P/X * X^ε)^(1/(Fintype.card ι:ℝ)) :=
    (h₄ i).1
  refine ⟨?_,n,⟨h₁,h₂,h₃,fun i => (h₄ i).2⟩,?_,fun i => (hn i).trans ht.1⟩
  · intro m h
    have hm' := hl D P m h
    refine ⟨hm',?_⟩
    by_contra! hsmall
    have hc := prod_dist_le_pow (x := u m) (fun i => (hsmall i).le)
    exact (not_lt_of_ge (hc.trans ht.2)) hm'
  · refine (prod_dist_le_pow (x := u n) hn).trans_eq ?_
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]

/-- Convert the local congruence estimates to the exact counts and the
two minima using the same pointwise product input. -/
theorem ResidueDiscrepancy.local_minima (hr : ResidueDiscrepancy S u)
    (hp : LocalProductLower S u) : ExactDiscrepancy S u ∧ LocalMinima S u := by
  have hd := hr.exactParts ((hp 1 one_pos).mono (fun _ hn => hn.1))
  exact ⟨hd,hd.local_minima hp⟩

/-- Simultaneous local conditions for a family with a power-saving
expansion and rationally independent slopes together with one.
The coordinate subspace estimate is the only external input. -/
theorem local_estimates (C : CoordinateSubspace) (S : Finset Nat.Primes)
    {α β γ : ι → ℝ} (u : ℕ → ι → ℝ)
    (h : ∀ i, PhaseData (fun n => u n i) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α)) :
    ResidueDiscrepancy S u ∧ ExactDiscrepancy S u ∧ LocalMinima S u := by
  classical
  have hr := residue_discrepancy C S (b := β) (fun i => (h i).slope) hi u
    (fun i => phase_affine_error (h i))
  have hp : LocalProductLower S u := local_product_lower C (fun i n => u n i) h hi S
  exact ⟨hr,hr.local_minima hp⟩

/-- All supported local counts and minima for the polynomial-division
phases of any distinct orders at least four, under (C). -/
theorem grid_local_estimates (C : CoordinateSubspace) {s : ι → ℕ}
    (hi : Function.Injective s) (hs : ∀ i, 4 ≤ s i) (S : Finset Nat.Primes) :
    ResidueDiscrepancy S (gridFamily s) ∧ ExactDiscrepancy S (gridFamily s) ∧
      LocalMinima S (gridFamily s) := by
  have hk : ∀ i, 0 < s i - 3 := fun i => Nat.sub_pos_of_lt (hs i)
  exact local_estimates C S (gridFamily s)
    (fun i => grid_data LogTwo.transcendental (hk i))
    (slopes_independent (shifted_orders hi hs) hk LogTwo.transcendental)

/-- All local counts and minima for n ζ(7) and the normalized
seventh-order error, under the geometric input (G) and (C). -/
theorem together_local_estimates {T : RowTheory Gamma ℚ_[2]}
    (C : CoordinateSubspace) (E : PrimeLogs.GeometricInput T) (test : T.FixedLine)
    (S : Finset Nat.Primes) :
    ResidueDiscrepancy S together ∧ ExactDiscrepancy S together ∧ LocalMinima S together :=
  local_estimates C S together (together_data E test) (slopes_linear E test)

end OddZeta.Asym
end

#lint+ docBlameThm
