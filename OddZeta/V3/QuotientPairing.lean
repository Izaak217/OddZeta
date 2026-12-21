module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientFinite
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientPairing · v3.0.0

Shift windows §6, equation (9). The computation requires neither a splitting field
nor residues of meromorphic functions. We give a separating monomial for the
coefficient pairing and prove that the first d consecutive values determine the class.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial

variable {F : Type*} [Field F] {D : F[X]}

/-- Equal residue classes define identical sequences of corrected samples. -/
theorem residual_congr (hD : D.Monic) {P Q : F[X]} (hp : D ∣ P - Q) (n : ℕ) :
    residual D P n = residual D Q n := by
  rw [residual, residual, modByMonic_eq_of_dvd_sub hD hp]

/-- A multiple of the denominator gives the zero sequence. -/
theorem residual_zero (hD : D.Monic) {P : F[X]} (hp : D ∣ P) (n : ℕ) :
    residual D P n = 0 := by
  simp [residual, (modByMonic_eq_zero_iff_dvd hD).mpr hp, origin]

/-- Reducing the second factor before multiplication does not affect the class. -/
theorem reduce_right (hD : D.Monic) (U P : F[X]) :
    (U * P) %ₘ D = (U * (P %ₘ D)) %ₘ D := by
  apply modByMonic_eq_of_dvd_sub hD
  rw [← mul_sub, modByMonic_eq_sub_mul_div, sub_sub_cancel]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- After a single multiplication by X the quotient of a reduced numerator is
constant, with value given by its top available coefficient. -/
theorem one_step_quotient (hD : D.Monic) (hd : 0 < D.natDegree) (R : F[X])
    (hR : R.natDegree < D.natDegree) :
    (X * R) /ₘ D = C (R.coeff (D.natDegree - 1)) := by
  have hq : ((X * R) /ₘ D).natDegree = 0 := by
    rw [natDegree_divByMonic _ hD]
    apply Nat.sub_eq_zero_of_le
    exact (natDegree_mul_le.trans (by rw [natDegree_X, Nat.add_comm]; exact hR))
  have he := congrArg (fun A : F[X] => A.coeff D.natDegree) ((X * R).modByMonic_add_div D)
  change ((X * R) %ₘ D + D * ((X * R) /ₘ D)).coeff D.natDegree =
    (X * R).coeff D.natDegree at he
  rw [coeff_add, coeff_natDegree_eq_zero_of_degree_lt (degree_modByMonic_lt _ hD),
    zero_add, eq_C_of_natDegree_eq_zero hq, coeff_mul_C, hD.coeff_natDegree, one_mul] at he
  have hx : (X * R).coeff D.natDegree = R.coeff (D.natDegree - 1) := by
    simpa only [Nat.sub_add_cancel hd] using coeff_X_mul R (D.natDegree - 1)
  rw [eq_C_of_natDegree_eq_zero hq, he, hx]

/-- Top coefficient of a reduced product, using degree d−1 for a degree d modulus. -/
def top (D P : F[X]) : F := (P %ₘ D).coeff (D.natDegree - 1)

/-- The section at zero of the shift identity, with the sign fixed by long division. -/
theorem residual_X_zero (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (hd : 0 < D.natDegree)
    (P : F[X]) : residual D (X * P) 0 = top D P := by
  have he := quotient_coeff h0 (X * (P %ₘ D)) 0
  have hne : D ≠ 1 := by intro h; simp [h] at hd
  rw [one_step_quotient hD hd _ (natDegree_modByMonic_lt _ hD hne), coeff_C_zero,
    origin, Polynomial.coe_mul, coe_X, mul_assoc, PowerSeries.coeff_zero_X_mul, zero_add] at he
  unfold residual top
  rw [reduce_right hD]
  exact he.symm

/-- Multiplication by X delays the residual sequence by one beyond its first term. -/
theorem residual_X_succ (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (hd : 0 < D.natDegree)
    (P : F[X]) (n : ℕ) : residual D (X * P) (n + 1) = residual D P n := by
  have he := quotient_coeff h0 (X * (P %ₘ D)) (n + 1)
  have hne : D ≠ 1 := by intro h; simp [h] at hd
  rw [one_step_quotient hD hd _ (natDegree_modByMonic_lt _ hD hne), coeff_C,
    ite_eq_right (Nat.succ_ne_zero n), origin, Polynomial.coe_mul, coe_X, mul_assoc,
    PowerSeries.coeff_succ_X_mul] at he
  unfold residual origin at *
  rw [reduce_right hD]
  exact eq_neg_of_add_eq_zero_right he.symm

/-- Exact cancellation of a delay by an index shift, for all degrees. -/
theorem residual_delay (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (hd : 0 < D.natDegree)
    (P : F[X]) (n k : ℕ) : residual D (X ^ k * P) (n + k) = residual D P n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, residual_X_succ hD h0 hd, ih]

/-- A nonzero constant coefficient supplies an inverse of X modulo D. -/
theorem exists_inverse_X (h0 : D.coeff 0 ≠ 0) : ∃ U : F[X], D ∣ X * U - 1 := by
  have hv : X ∣ 1 - D * C (D.coeff 0)⁻¹ := by
    rw [X_dvd_iff, coeff_sub, coeff_mul_C, mul_inv_cancel₀ h0]
    simp
  obtain ⟨U, hu⟩ := hv
  exact ⟨U, -C (D.coeff 0)⁻¹, by rw [← hu]; ring⟩

/-- Equation (9) for any polynomial representative of the inverse of X. -/
theorem residual_top (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (hd : 0 < D.natDegree)
    {U : F[X]} (hu : D ∣ X * U - 1) (P : F[X]) (n : ℕ) :
    residual D P n = top D (U ^ (n + 1) * P) := by
  have h : D ∣ X ^ (n + 1) * (U ^ (n + 1) * P) - P := by
    have hc := hu.trans (sub_dvd_pow_sub_pow (X * U) 1 (n + 1))
    rw [one_pow, mul_pow] at hc
    simpa only [sub_mul, one_mul, mul_assoc] using dvd_mul_of_dvd_left hc P
  rw [← residual_congr hD h n, pow_succ, mul_assoc, ← residual_X_zero hD h0 hd]
  simpa only [zero_add] using residual_delay hD h0 hd (X * (U ^ (n + 1) * P)) 0 n

/-- Perfectness of the top-coefficient pairing. A single monomial of degree below d
witnesses every nonzero residue class. -/
theorem top_separates (hD : D.Monic) (hd : 0 < D.natDegree) {P : F[X]} (hp : ¬D ∣ P) :
    ∃ k < D.natDegree, top D (X ^ k * P) ≠ 0 := by
  have hne : D ≠ 1 := by intro h; simp [h] at hd
  have hR := natDegree_modByMonic_lt P hD hne
  have hNZ : P %ₘ D ≠ 0 := (modByMonic_eq_zero_iff_dvd hD).not.mpr hp
  let k := D.natDegree - 1 - (P %ₘ D).natDegree
  have hk : (P %ₘ D).natDegree + k = D.natDegree - 1 := by unfold k; omega
  refine ⟨k, by omega, ?_⟩
  have hprod : (X ^ k * (P %ₘ D)).natDegree < D.natDegree :=
    natDegree_mul_le.trans_lt (by rw [natDegree_X_pow, Nat.add_comm, hk]; omega)
  unfold top
  rw [reduce_right hD, (modByMonic_eq_self_iff hD).mpr (degree_lt_degree hprod),
    ← hk, coeff_X_pow_mul, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hNZ

/-- At any fixed sample index the functionals obtained by multiplying the numerator
detect divisibility by the entire denominator, including multiple factors. -/
theorem residual_separates (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (hd : 0 < D.natDegree)
    (W : F[X]) (n : ℕ) :
    (∀ P : F[X], residual D (W * P) n = 0) ↔ D ∣ W := by
  constructor
  · intro h
    by_contra hnd
    obtain ⟨k, _, hk⟩ := top_separates hD hd hnd
    have he := h (X ^ n * (X * X ^ k))
    rw [show W * (X ^ n * (X * X ^ k)) = X ^ n * (X * (X ^ k * W)) by ring] at he
    apply hk
    rw [← residual_X_zero hD h0 hd, ← residual_delay hD h0 hd _ 0 n, zero_add]
    exact he
  · exact fun h P => residual_zero hD (dvd_mul_of_dvd_left h P) n

/-- Vanishing of the first d samples implies that the full reduced numerator vanishes.
This uses multiplication by D at the origin, with no root evaluation. -/
theorem first_samples_zero (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (P : F[X]) :
    (∀ n < D.natDegree, residual D P n = 0) ↔ D ∣ P := by
  constructor
  · intro h
    apply (modByMonic_eq_zero_iff_dvd hD).mp
    ext i
    rw [coeff_zero]
    by_cases hi : i < D.natDegree
    · have hu := PowerSeries.inv_mul_cancel (D : PowerSeries F) (by rwa [constantCoeff_coe])
      have he : (↑(P %ₘ D) : PowerSeries F) =
          ↑(P %ₘ D) * (D : PowerSeries F)⁻¹ * (D : PowerSeries F) := by
        rw [mul_assoc, hu, mul_one]
      rw [← coeff_coe, he, PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have hm : p.1 ≤ i := (Nat.le_add_right _ _).trans_eq (Finset.mem_antidiagonal.mp hp)
      have hz := h p.1 (hm.trans_lt hi)
      rw [residual, origin, neg_eq_zero] at hz
      rw [hz, zero_mul]
    · exact coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt P hD).trans_le
        (degree_le_natDegree.trans (Nat.cast_le.mpr (le_of_not_gt hi))))
  · exact fun h n _ => residual_zero hD h n

end OddZeta.V3.Quotient

#lint+ docBlameThm
