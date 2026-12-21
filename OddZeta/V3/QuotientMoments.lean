module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientJets
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientMoments · v3.0.0

Completeness of the Euler coordinates on an entire grid. A polynomial vanishing
under the specified moments has the required binomial multiplicities. Consequently
every residual observation is a linear form on the finite moment vector, with
coefficients independent of the input and of the truncation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial Finset

variable {F : Type*} [Field F]

/-- Below one orbit length the selector is the ordinary coefficient functional. -/
theorem select_low {r t : ℕ} (ht : t < r) (c : F) {P : F[X]} (hp : P.natDegree < r) :
    selectResidue r t c P = P.coeff t := by
  calc
    _ = selectResidue r t c (∑ i ∈ range r, C (P.coeff i) * X ^ i) :=
      congrArg (selectResidue r t c) (P.as_sum_range_C_mul_X_pow' hp)
    _ = _ := by
      rw [map_sum, sum_eq_single_of_mem t (mem_range.mpr ht)]
      · rw [select_monomial, Nat.mod_eq_of_lt ht, ite_eq_left rfl, Nat.div_eq_of_lt ht,
          pow_zero, one_mul]
      · intro i hi hne
        rw [select_monomial, Nat.mod_eq_of_lt (mem_range.mp hi), ite_eq_right hne, zero_mul]

/-- Vanishing of all order-zero moments is exactly divisibility by the orbit polynomial. -/
theorem base_moments {r : ℕ} (hr : 0 < r) (c : F) (P : F[X])
    (hv : ∀ t < r, moment r t 0 c P = 0) : X ^ r - C c ∣ P := by
  let D := X ^ r - C c
  have hm : D.Monic := monic_X_pow_sub_C c hr.ne'
  have hd : D.natDegree = r := natDegree_X_pow_sub_C _
  have hne : D ≠ 1 := by intro he; rw [he, natDegree_one] at hd; omega
  have hl := natDegree_modByMonic_lt P hm hne
  rw [hd] at hl
  have hv' : D ^ 1 ∣ P - P %ₘ D := by
    rw [pow_one, modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  ext t
  rw [coeff_zero]
  by_cases ht : t < r
  · have hz := hv t ht
    rw [moment_congr hr (by decide : 0 < 1) hv' t, moment, LinearMap.comp_apply,
      pow_zero, one_apply_eq_self, select_low ht c hl] at hz
    exact hz
  · exact coeff_eq_zero_of_natDegree_lt (hl.trans_le (le_of_not_gt ht))

/-- The scalar coefficient of the first nonvanishing normal derivative is d·r·c.
It is invertible at a nonzero orbit in characteristic zero. -/
theorem lift_multiplicity [CharZero F] {r d : ℕ} {c : F} (hr : 0 < r)
    (hc : c ≠ 0) (hd : 0 < d) {P : F[X]} (hp : (X ^ r - C c) ^ d ∣ P)
    (he : (X ^ r - C c) ^ d ∣ euler F P) : (X ^ r - C c) ^ (d + 1) ∣ P := by
  let D := X ^ r - C c
  obtain ⟨Q, hq⟩ := hp
  change P = D ^ d * Q at hq
  change D ^ d ∣ euler F P at he
  rw [hq] at he
  have hder : X * derivative D = C (r : F) * X ^ r := by
    unfold D
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow,
      mul_left_comm, ← pow_succ', Nat.sub_add_cancel hr]
  have hprod : euler F (D ^ d * Q) =
      D ^ (d - 1) * (C ((d : F) * r) * X ^ r * Q) + D ^ d * derivative (X * Q) := by
    change derivative (X * (D ^ d * Q)) = _
    rw [mul_left_comm X, derivative_mul, derivative_pow, C_mul,
      mul_assoc (C (d : F)) (C (r : F)) (X ^ r), ← hder]
    ring
  rw [hprod] at he
  have hw : D ^ d ∣ D ^ (d - 1) * (C ((d : F) * r) * X ^ r * Q) := by
    have hsub := dvd_sub he (dvd_mul_right (D ^ d) (derivative (X * Q)))
    rw [add_sub_cancel_right] at hsub
    exact hsub
  have hcancel : D ∣ C ((d : F) * r) * X ^ r * Q := by
    have hn : D ≠ 0 := X_pow_sub_C_ne_zero hr c
    apply (mul_dvd_mul_iff_left (pow_ne_zero (d - 1) hn)).mp
    rwa [← pow_succ, Nat.sub_add_cancel hd]
  have hconstant : D ∣ C ((d : F) * r * c) * Q := by
    have hz : D ∣ C ((d : F) * r) * D * Q :=
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have heq : C ((d : F) * r * c) * Q =
        C ((d : F) * r) * X ^ r * Q - C ((d : F) * r) * D * Q := by
      rw [map_mul]
      unfold D
      ring
    rw [heq]
    exact dvd_sub hcancel hz
  have hn : (d : F) * r * c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (Nat.cast_ne_zero.mpr hr.ne')) hc
  have hdiv := dvd_mul_of_dvd_right hconstant (C ((d : F) * r * c)⁻¹)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul] at hdiv
  change D ^ (d + 1) ∣ P
  rw [hq, pow_succ]
  exact mul_dvd_mul_left _ hdiv

/-- An exact characterization of vanishing of all d layers on a single orbit. -/
theorem moments_zero_iff [CharZero F] {r : ℕ} {c : F} (hr : 0 < r) (hc : c ≠ 0)
    (d : ℕ) (P : F[X]) :
    (∀ t < r, ∀ j < d, moment r t j c P = 0) ↔ (X ^ r - C c) ^ d ∣ P := by
  constructor
  · induction d generalizing P with
    | zero => simp
    | succ d ih =>
      intro hp
      by_cases hd : d = 0
      · rw [hd, zero_add, pow_one]
        exact base_moments hr c P (fun t ht => hp t ht 0 (Nat.succ_pos _))
      apply lift_multiplicity hr hc (Nat.pos_of_ne_zero hd)
      · exact ih P (fun t ht j hj => hp t ht j (by omega))
      · apply ih
        intro t ht j hj
        have hv := hp t ht (j + 1) (by omega)
        rw [moment, LinearMap.comp_apply, pow_succ, mul_apply_eq_comp] at hv
        exact hv
  · intro hp t _ j hj
    have hv := moment_congr hr hj (P := P) (Q := 0) (c := c) (by rwa [sub_zero]) t
    rwa [map_zero] at hv

/-- All the moments on a single orbit, ordered by residue and derivative number. -/
def orbitVector (r d : ℕ) (c : F) : F[X] →ₗ[F] (Fin r × Fin d → F) :=
  LinearMap.pi fun i => moment r i.1.val i.2.val c

/-- The kernel of the vector map includes every multiplicity, with no choice of roots. -/
theorem orbit_vector_zero [CharZero F] {r : ℕ} {c : F} (hr : 0 < r) (hc : c ≠ 0)
    (d : ℕ) (P : F[X]) :
    orbitVector r d c P = 0 ↔ (X ^ r - C c) ^ d ∣ P := by
  rw [← moments_zero_iff hr hc d P]
  exact ⟨fun h t ht j hj => congrFun h (⟨t, ht⟩, ⟨j, hj⟩),
    fun h => funext fun i => h _ i.1.isLt _ i.2.isLt⟩

variable {ι : Type*}

/-- Joint vector over all prime orbits, with the size of each block retained in its type. -/
def gridVector (S : Finset ι) (r d : ι → ℕ) (c : ι → F) :
    F[X] →ₗ[F] ((Σ i : S, Fin (r i) × Fin (d i)) → F) :=
  LinearMap.pi fun i => moment (r i.1) i.2.1.val i.2.2.val (c i.1)

/-- The joint moment vector has kernel exactly the product ideal on separated orbits. -/
theorem grid_vector_zero [CharZero F] {S : Finset ι} {r : ι → ℕ} {c : ι → F}
    (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0) (hs : Separated S r c 1)
    (d : ι → ℕ) (P : F[X]) : gridVector S r d c P = 0 ↔ grid S r d c ∣ P := by
  constructor
  · intro he
    unfold grid
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hne
      exact (orbit_coprime (by simpa only [pow_one] using hs i hi j hj hne :
        c j ^ r i ≠ c i ^ r j)).pow
    · intro i hi
      apply (orbit_vector_zero (hr i hi) (hc i hi) (d i) P).mp
      exact funext fun x => congrFun he ⟨⟨i, hi⟩, x⟩
  · intro hp
    funext x
    obtain ⟨⟨i, hi⟩, y⟩ := x
    have hdiv := (dvd_prod_of_mem (fun k => (X ^ r k - C (c k)) ^ d k) hi).trans hp
    exact congrFun ((orbit_vector_zero (hr i hi) (hc i hi) (d i) P).mpr hdiv) y

/-- A complete vector of coordinates on a quotient ring represents every residual
observation by a fixed linear form, uniformly for all numerator polynomials. -/
theorem observation_row {D : F[X]} (hD : D.Monic) {A : Type*} [AddCommGroup A] [Module F A]
    (T : F[X] →ₗ[F] A) (ht : ∀ P, T P = 0 ↔ D ∣ P) (B : F[X]) (n : ℕ) :
    ∃ L : A →ₗ[F] F, ∀ P : F[X], residual D (B * P) n = L (T P) := by
  let U := degreeLT F D.natDegree
  let f := T.comp U.subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro P hP
    have he := (modByMonic_eq_zero_iff_dvd hD).mpr ((ht P.val).mp hP)
    rw [(modByMonic_eq_self_iff hD).mpr (by
      rw [degree_eq_natDegree hD.ne_zero]
      exact mem_degreeLT.mp P.property)] at he
    exact Subtype.ext he
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨(residualLinear D n).comp ((LinearMap.mulLeft F B).comp (U.subtype.comp g)), ?_⟩
  intro P
  let R : U := ⟨P %ₘ D, mem_degreeLT.mpr ((degree_modByMonic_lt _ hD).trans_le degree_le_natDegree)⟩
  have he : T P = f R := by
    change T P = T (P %ₘ D)
    rw [← sub_eq_zero, ← map_sub, ht, modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  have hgr : g (f R) = R := DFunLike.congr_fun hg R
  change residual D (B * P) n = residual D (B * (g (T P)).val) n
  rw [he, hgr]
  unfold residual
  rw [reduce_right hD B P]

end OddZeta.V3.Quotient

#lint+ docBlameThm
