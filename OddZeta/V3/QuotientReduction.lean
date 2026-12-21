module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientChannels
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientReduction · v3.0.0

The multiplier B may have arbitrary degree. Removing its polynomial part L
changes the original quotient by L times the input polynomial, exactly the
change in the known Taylor prefix once the observed position has stabilized.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial

variable {F : Type*} [Field F] {D : F[X]}

/-- The extra factor D·L contributes exactly L times the input to the polynomial quotient. -/
theorem add_multiple (hD : D.Monic) (K B L : F[X]) (s M : ℕ) :
    samplePolynomial D K (B + D * L) s M =
      samplePolynomial D K B s M + L * input F s M := by
  rw [(full_division hD K (B + D * L) s M).1, (full_division hD K B s M).1,
    add_mul, mul_assoc D, add_divByMonic, mul_divByMonic_cancel_left _ hD, add_assoc]

/-- Prefix-subtracted samples only depend on the multiplier modulo D. -/
theorem corrected_congr (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) {B B₀ : F[X]}
    (he : D ∣ B - B₀) (K : F[X]) (s M n : ℕ) (hn : n ≤ M) :
    corrected D K B s M n = corrected D K B₀ s M n := by
  have hp : D ∣ B * input F s M - B₀ * input F s M := by
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left he _
  rw [corrected, corrected, finite_sample hD h0 _ _ _ _ _ hn,
    finite_sample hD h0 _ _ _ _ _ hn, residual_congr hD hp]

/-- Complete reduction statement for an arbitrary B, including the actual known
prefix shift and the unchanged normalized observations for every sample position. -/
theorem arbitrary_multiplier (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (K B : F[X]) (s : ℕ) :
    let L := B /ₘ D
    let B₀ := B %ₘ D
    B = B₀ + D * L ∧ B₀.degree < D.degree ∧
      (∀ M, samplePolynomial D K B s M = samplePolynomial D K B₀ s M + L * input F s M) ∧
      (∀ n, knownPrefix D K B s n =
        knownPrefix D K B₀ s n + (L * input F s n).coeff n) ∧
      ∀ M n, n ≤ M → corrected D K B s M n = corrected D K B₀ s M n := by
  intro L B₀
  have hb : B = B₀ + D * L := (B.modByMonic_add_div D).symm
  have he : D ∣ B - B₀ := ⟨L, by rw [hb]; ring⟩
  have hp (M : ℕ) :
      samplePolynomial D K B s M = samplePolynomial D K B₀ s M + L * input F s M :=
    (congrArg (fun W => samplePolynomial D K W s M) hb).trans (add_multiple hD K B₀ L s M)
  refine ⟨hb, degree_modByMonic_lt _ hD, hp, ?_, corrected_congr hD h0 he K s⟩
  intro n
  have hc := corrected_congr hD h0 he K s n n le_rfl
  rw [corrected, corrected, hp, coeff_add] at hc
  apply sub_eq_zero.mp
  calc
    _ = ((samplePolynomial D K B₀ s n).coeff n - knownPrefix D K B₀ s n) -
        ((samplePolynomial D K B₀ s n).coeff n + (L * input F s n).coeff n -
          knownPrefix D K B s n) := by ring
    _ = 0 := by rw [hc, sub_self]

end OddZeta.V3.Quotient

#lint+ docBlameThm
