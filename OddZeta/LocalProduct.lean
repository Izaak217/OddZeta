module

import Batteries.Tactic.Lint
public import OddZeta.Quadratic
public import OddZeta.JointEstimates
public import OddZeta.Mixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.LocalProduct · v0.3.0

The finite places measure the row index and every nearest integer.
We retain their full product when passing from the affine forms to
the corrected phases. The coordinate subspace estimate is an input.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

variable {ι : Type} [Fintype ι]

/-- A transcendental slope is nonzero, so the rounded coordinate is
eventually nonzero even for a negative slope or a translated phase. -/
theorem PhaseData.round_ne_zero {y : ℕ → ℝ} {α β γ : ℝ} (h : PhaseData y α β γ) :
    ∀ᶠ n : ℕ in atTop, round (y n) ≠ 0 := by
  have hn : α ≠ 0 := fun e => h.trans (e.symm ▸ isAlgebraic_zero)
  filter_upwards [h.expansion.slope.eventually_ne hn] with n he
  intro hzero
  exact he (by simp [hzero])

/-- The local factors at the constant coordinate are one. -/
local instance localProductPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- Exact finite-place product on the affine vector, using the absolute
value of every nonzero signed coordinate to define its S-part. -/
theorem affine_local_exact (S : Finset Nat.Primes) {n : ℕ} (hn : n ≠ 0)
    (m : ι → ℤ) (hm : ∀ i, m i ≠ 0) :
    (∏ p : S, ∏ i, ‖(affine n m i : ℚ_[p.val.val])‖) =
      ((sPart S n : ℝ) * ∏ i, (sPart S (m i).natAbs : ℝ))⁻¹ := by
  have hrow := local_product S (n := (n:ℤ)) (by exact_mod_cast hn)
  rw [Int.natAbs_natCast] at hrow
  simp only [Fintype.prod_option, affine, Option.elim_none, Option.elim_some,
    Int.cast_one, norm_one, one_mul]
  rw [prod_mul_distrib, hrow, Finset.prod_comm]
  simp only [fun i => local_product S (hm i), prod_inv_distrib, mul_inv]

/-- The lower bound for the affine forms before applying the estimate
for the inverse-linear term in each coordinate. -/
theorem affine_bound_exact (C : CoordinateSubspace) (y : ι → ℕ → ℝ)
    {α β γ : ι → ℝ} (h : ∀ i, PhaseData (y i) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (S : Finset Nat.Primes) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∀ i, round (y i n) ≠ 0) ∧
      (n:ℝ)^(-ε) * (sPart S n : ℝ) * (∏ i, (sPart S (round (y i n)).natAbs : ℝ)) <
        (n:ℝ) * ∏ i, |(round (y i n) : ℝ) - (α i*n + β i)| := by
  classical
  have hd : 2 ≤ Fintype.card (Option (Option ι)) := by
    simp only [Fintype.card_option]
    omega
  have h0 := (affine_escape h hi).product C hd S (affineMatrix α β)
    (affine_independent _ _) (affine_mem (fun i => (h i).slope) (fun i => (h i).intercept))
    2 (by decide) (affine_height h) ε hε
  have hm : ∀ᶠ n : ℕ in atTop, ∀ i, round (y i n) ≠ 0 :=
    eventually_all.mpr (fun i => (h i).round_ne_zero)
  filter_upwards [h0, hm, eventually_gt_atTop (0:ℕ)] with n hn hne hpos
  have hp : 0 < (sPart S n : ℝ) * ∏ i, (sPart S (round (y i n)).natAbs : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (sPart_pos S n))
      (prod_pos fun _ _ => Nat.cast_pos.mpr (sPart_pos S _))
  rw [affine_product, affine_local_exact S hpos.ne' _ hne, ← div_eq_mul_inv] at hn
  exact ⟨hne, by rw [mul_assoc]; exact (lt_div_iff₀ hp).mp hn⟩

/-- The product estimate in Section 6, retaining the S-parts of the
index and of all the nearest integers on the same row. -/
theorem local_product_lower (C : CoordinateSubspace) (y : ι → ℕ → ℝ)
    {α β γ : ι → ℝ} (h : ∀ i, PhaseData (y i) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (S : Finset Nat.Primes) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∀ i, round (y i n) ≠ 0) ∧
      (n:ℝ)^(-ε) * (sPart S n : ℝ) * (∏ i, (sPart S (round (y i n)).natAbs : ℝ)) <
        (n:ℝ) * ∏ i, distZ (y i n) := by
  let η : ℝ := ε / (Fintype.card ι + (1:ℝ))
  have hη : 0 < η := by unfold η; positivity
  have hc : ∀ᶠ n : ℕ in atTop, ∀ i, |(round (y i n):ℝ) - (α i*n + β i)| ≤
      (n:ℝ)^η * distZ (y i n) := eventually_all.mpr (fun i => (h i).charge C hη)
  filter_upwards [affine_bound_exact C y h hi S η hη, hc, eventually_gt_atTop (0:ℕ)]
    with n ha hb hn
  refine ⟨ha.1, ?_⟩
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have hp := Finset.prod_le_prod₀ (s := univ)
    (fun i _ => abs_nonneg ((round (y i n):ℝ) - (α i*n + β i))) (fun i _ => hb i)
  rw [prod_mul_distrib, prod_const, card_univ] at hp
  have hp' := ha.2.trans_le (mul_le_mul_of_nonneg_left hp pn.le)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((n:ℝ)^η)^Fintype.card ι)
  have he : η * (Fintype.card ι:ℝ) + -ε = -η := by
    unfold η
    field_simp
    ring
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_mul_natCast pn.le, ← Real.rpow_add pn, he]
  refine hp'.trans_eq ?_
  rw [← Real.rpow_mul_natCast pn.le]
  ring

/-- Application to the actual polynomial-division phases at distinct
orders with fixed translations from the curve-period field. -/
theorem shifted_local_product (C : CoordinateSubspace) {s : ι → ℕ}
    (hi : Function.Injective s) (hs : ∀ i, 4 ≤ s i)
    {θ : ι → ℝ} (hθ : ∀ i, (θ i : ℂ) ∈ curvePeriodField)
    (S : Finset Nat.Primes) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∀ i, round (Asym.gridFamily s n i - θ i) ≠ 0) ∧
      (n:ℝ)^(-ε) * (sPart S n : ℝ) *
        (∏ i, (sPart S (round (Asym.gridFamily s n i - θ i)).natAbs : ℝ)) <
        (n:ℝ) * ∏ i, distZ (Asym.gridFamily s n i - θ i) := by
  have hk : ∀ i, 0 < s i - 3 := fun i => Nat.sub_pos_of_lt (hs i)
  exact local_product_lower C _ (fun i => (grid_data LogTwo.transcendental (hk i)).shift (hθ i))
    (Asym.slopes_independent (Asym.shifted_orders hi hs) hk LogTwo.transcendental) S ε hε

/-- Joint application to the seventh zeta value times the row index
and the normalized seventh-order error, under (G) and (C). -/
theorem together_local_product {T : RowTheory Gamma ℚ_[2]}
    (C : CoordinateSubspace) (E : PrimeLogs.GeometricInput T) (test : T.FixedLine)
    (S : Finset Nat.Primes) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∀ i, round (together n i) ≠ 0) ∧
      (n:ℝ)^(-ε) * (sPart S n : ℝ) * (∏ i, (sPart S (round (together n i)).natAbs : ℝ)) <
        (n:ℝ) * ∏ i, distZ (together n i) :=
  local_product_lower C (fun i n => together n i) (together_data E test)
    (slopes_linear E test) S ε hε

end OddZeta.Approx
end

#lint+ docBlameThm

