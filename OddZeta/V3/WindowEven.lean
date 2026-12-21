module

import Batteries.Tactic.Lint
public import OddZeta.V3.WindowRecurrence

/-! # The top two circular coordinates on every even progression · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.EulerWindow

open Polynomial Finset Filter Topology IntermediateField

variable {K ι : Type} [Field K] [Algebra K ℂ]

local notation "φ₀" => algebraMap K ℂ

variable {s b h : ℕ}

/-- A pairing with coefficients in the ground field stays in the same extension. -/
theorem pair_in [Fintype ι] (E : IntermediateField K ℂ) (L : ι → K) {v : ι → ℂ}
    (hv : ∀ i, v i ∈ E) : pair L v ∈ E :=
  sum_mem fun i _ => mul_mem (E.algebraMap_mem _) (hv i)

/-- The noncritical member at each order. -/
def extra (s : ℕ) (j : Fin s) : ℂ := circleLimit s (side (s-j.val),j)

/-- It suffices to know one noncritical member and the matching power of pi. -/
theorem slot_in (E : IntermediateField K ℂ) (j : Fin s)
    (he : extra s j ∈ E) (hp : (Real.pi : ℂ) ^ (s-j.val) ∈ E) (t : Fin 2) :
    circleLimit s (t,j) ∈ E := by
  have hr : t = peak (s-j.val) ∨ t = side (s-j.val) := by
    fin_cases t <;> by_cases h : Even (s-j.val) <;> simp [peak, side, h]
  rcases hr with rfl | rfl
  · rw [peak_eq]
    exact mul_mem (SubfieldClass.ratCast_mem E _) hp
  · exact he

/-- The harmonic contribution uses only the two members at moment zero. -/
theorem harmonic_in (E : IntermediateField K ℂ) (hs : 1 < s)
    (h0 : ∀ t, circleLimit s (t,⟨0,by omega⟩) ∈ E) : riemannZeta s ∈ E := by
  rw [← harmonic_slot hs]
  exact mul_mem (SubfieldClass.ratCast_mem E _) (h0 1)

/-- The common circular frequency when the step is twice q. -/
def evenFilter (K : Type) [Field K] (s q : ℕ) : K[X] :=
  (X - C ((-1 : K)^q))^(s-1)

/-- The filter costs only s−1 observations. -/
theorem even_degree (K : Type) [Field K] (s q : ℕ) :
    (evenFilter K s q).natDegree = s-1 := by
  rw [evenFilter,natDegree_pow,natDegree_X_sub_C,mul_one]

/-- Its constant coefficient is a unit. -/
theorem even_unit (K : Type) [Field K] (s q : ℕ) :
    (evenFilter K s q).coeff 0 ≠ 0 := by
  simp [evenFilter,coeff_zero_eq_eval_zero]

/-- The substitution of the step removes all but one circular moment. -/
theorem even_drop (K : Type) [Field K] (s q : ℕ) :
    circle K (s-1) ∣ (evenFilter K s q).comp (X ^ (2*q)) := by
  rw [evenFilter, pow_comp, sub_comp, X_comp, C_comp, pow_mul, map_pow]
  exact pow_dvd_pow_of_dvd (sub_dvd_pow_sub_pow _ _ _) _


/-- Cancellation of an arbitrary multiple of the lower circular power. -/
theorem drop_residual (hs : 0 < s) (P : ℂ[X]) (n : ℕ) :
    residual (circle ℂ s) (circle ℂ (s-1) * P) n = residual (circle ℂ 1) P n := by
  have he : circle ℂ s = circle ℂ 1 * circle ℂ (s-1) := by
    unfold circle
    rw [← pow_add, show 1 + (s-1) = s by omega]
  rw [he]
  have h := residual_split (circle_monic 1) (circle_monic (s-1))
    (circle_zero 1) (circle_zero (s-1)) P 0 n
  rwa [mul_zero,add_zero,residual_zero (circle_monic (s-1)) (dvd_zero _),add_zero] at h

variable [CharZero K]

/-- A row of the simple pole uses exactly the two order-s circular values. -/
theorem simple_in (E : IntermediateField K ℂ) (hs : 0 < s)
    (h0 : ∀ t, circleLimit s (t,⟨0,hs⟩) ∈ E)
    (U : K[X]) (n : ℕ) {z : ℂ}
    (hz : Tendsto (fun M => residual (circle ℂ 1) (U.map φ₀ * input ℂ s M) n)
      atTop (𝓝 z)) : z ∈ E := by
  obtain ⟨L, hL⟩ := finite_circle 1 n U
  let u := fun j : Slots 1 => circleLimit s (j.1,⟨0,hs⟩)
  have ht : Tendsto (fun M => orbitVector 2 1 (-1 : ℂ) (input ℂ s M)) atTop (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    rintro ⟨a,j⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact tendsto_pi_nhds.mp (circleVector_tendsto s) (a,⟨0,hs⟩)
  simp_rw [hL] at hz
  rw [tendsto_nhds_unique hz (pair_limit L ht)]
  exact pair_in E L fun j => h0 j.1

/-- Even-step sequences cost s−1 initial values and the two order-s coordinates. -/
theorem even_in (E : IntermediateField K ℂ) (hs : 0 < s)
    (h0 : ∀ t, circleLimit s (t,⟨0,hs⟩) ∈ E) {U : K[X]} (hh : Even h)
    {y : ℕ → ℂ} (hy : ∀ j, Tendsto (fun M => residual (circle ℂ s)
      (U.map φ₀ * input ℂ s M) (b + j * h)) atTop (𝓝 (y j)))
    (hinit : ∀ j < s-1, y j ∈ E) (j : ℕ) : y j ∈ E := by
  rw [even_iff_two_dvd] at hh
  obtain ⟨q,rfl⟩ := hh
  apply convolve_mem (even_unit K s q) (by rwa [even_degree]) _ j
  intro t
  have hd : 0 < (circle K s).natDegree := by
    rw [circle,natDegree_pow,natDegree_X_pow_sub_C]
    omega
  have ht := convolve_limit (circle_monic s) (circle_zero s) hd
    (U := U) (y := y) (evenFilter K s q) s b (2*q) (fun j => by rw [map_circle]; exact hy j) t
  obtain ⟨W,hw⟩ := even_drop K s q
  have he (M n : ℕ) : residual ((circle K s).map φ₀)
      ((((evenFilter K s q).comp (X^(2*q)) * U).map φ₀) * input ℂ s M) n =
      residual (circle ℂ 1) ((W*U).map φ₀ * input ℂ s M) n := by
    rw [map_circle,hw,mul_assoc,Polynomial.map_mul,map_circle,mul_assoc,drop_residual hs]
  simp_rw [he] at ht
  exact simple_in E hs h0 (W*U) _ ht

end OddZeta.V3.Quotient.EulerWindow

#lint+ docBlameThm
