module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientSelector
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientWeak · v3.0.0

Uniform quotients §5.1. A uniform transfer of convergence from the
lower circle jets of P_h Q to all linear forms on P_h Q. Testing
against fixed linear forms avoids assigning a topology to polynomials
of unbounded degree.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

open Filter Topology

/-- Convergence to zero under all fixed complex linear observations. -/
def WeakZero (P : ℕ → ℂ[X]) : Prop :=
  ∀ L : ℂ[X] →ₗ[ℂ] ℂ, Tendsto (fun n => L (P n)) atTop (𝓝 0)

variable {P Q : ℕ → ℂ[X]}

/-- A fixed linear endomorphism preserves convergence to zero. -/
theorem WeakZero.map (hp : WeakZero P) (T : ℂ[X] →ₗ[ℂ] ℂ[X]) :
    WeakZero (fun n => T (P n)) := fun L => hp (L.comp T)

/-- Subtract converging polynomials. -/
theorem WeakZero.sub (hp : WeakZero P) (hq : WeakZero Q) :
    WeakZero (fun n => P n - Q n) := by
  intro L
  simpa only [map_sub, sub_zero] using (hp L).sub (hq L)

/-- Convergence survives a uniformly bounded scalar factor. -/
theorem WeakZero.bounded (hp : WeakZero P) {z : ℕ → ℂ} {C : ℝ}
    (hz : ∀ n, ‖z n‖ ≤ C) : WeakZero (fun n => z n • P n) := by
  intro L
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    (g := fun n => C * ‖L (P n)‖)
  · intro n
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (hz n) (norm_nonneg _)
  · simpa using ((hp L).norm.const_mul C)

/-- A finite sum of weakly null sequences is weakly null. -/
theorem WeakZero.sum {ι : Type*} (S : Finset ι) (P : ι → ℕ → ℂ[X])
    (hp : ∀ i ∈ S, WeakZero (P i)) : WeakZero (fun n => ∑ i ∈ S, P i n) := by
  intro L
  simp only [map_sum]
  have ht := tendsto_finsetSum S (fun i hi => hp i hi L)
  simpa using ht

/-- Interpolation of convergent jet coordinates gives convergence of
all linear observations of the interpolant. -/
theorem weak_interpolate {b : ℂ} (hb : b ^ 2 = -1) (m : ℕ)
    {w : ℕ → Bool × Fin m → ℂ} (hw : Tendsto w atTop (𝓝 0)) :
    WeakZero (fun n => interpolate hb m (w n)) := by
  intro L
  let R := L.comp (interpolate hb m)
  have ht := (R.continuous_of_finiteDimensional.tendsto 0).comp hw
  rw [map_zero] at ht
  exact ht

variable {ι : Type*} [Fintype ι] {x : ι → ℚ} {h : ℕ → ℕ}

/-- Every step-dependent filter sends a weakly null sequence to another. -/
theorem WeakZero.product (hp : WeakZero P) (r : ι → ℕ) (a : ℕ → ι → ℂ)
    (ha : ∀ i n, ‖a n i‖ ≤ 1) :
    WeakZero (fun n => Obstruction.product r (a n) * P n) := by
  classical
  unfold Obstruction.product
  suffices he : ∀ S : Finset ι, WeakZero (fun n =>
      (∏ i ∈ S, (1 - C (a n i) * X ^ r i)) * P n) from he univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hp
  | @insert i S hi ih =>
    have ht := (ih.map (LinearMap.mulLeft ℂ (X ^ r i))).bounded (ha i)
    convert ih.sub ht using 1
    funext n
    rw [prod_insert hi, mul_assoc, sub_mul, one_mul, mul_assoc (C (a n i)), C_mul']
    rfl

/-- A rational point inside the interval gives a strict norm bound. -/
theorem interior_norm {q : ℚ} (hq : 0 < q) (hq' : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_ratCast, abs_of_pos (by exact_mod_cast hq : (0 : ℝ) < q)]
  exact_mod_cast hq'

/-- Every mode of the cleared inverse has uniformly bounded scalar factor. -/
theorem WeakZero.cleared (hp : WeakZero P) (r : ι → ℕ) (m : ℕ)
    (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1) (h : ℕ → ℕ) :
    WeakZero (fun n => clearProduct m r (fun i => (x i : ℂ) ^ h n) * P n) := by
  classical
  simp only [expand_all]
  apply WeakZero.sum univ (fun p n => base x p ^ h n • (factor ℂ r p * P n))
  intro p _
  have hu : base x p ≤ 1 := prod_le_one₀
    (fun i _ => pow_nonneg (hx i).le _) (fun i _ => pow_le_one₀ (hx i).le (hx' i).le)
  have hv : 0 < base x p := prod_pos fun i _ => pow_pos (hx i) _
  have hz : ∀ n, ‖((base x p ^ h n : ℚ) : ℂ)‖ ≤ 1 := by
    intro n
    rw [Complex.norm_ratCast, abs_of_pos (by exact_mod_cast pow_pos hv (h n) :
      (0 : ℝ) < ((base x p ^ h n : ℚ) : ℝ))]
    exact_mod_cast pow_le_one₀ hv.le hu (n := h n)
  have he := (hp.map (LinearMap.mulLeft ℂ (factor ℂ r p))).bounded hz
  convert he using 1
  funext n
  rw [← algebraMap_smul ℂ]
  rfl

/-- Uniform lower bound on the scalar that cleared the circle inverse. -/
theorem scalar_bound (m : ℕ) (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1)
    {H : ℕ} (hh : 0 < H) :
    let c := ∏ i, (1 - ((x i : ℂ) ^ H) ^ 4) ^ m
    c ≠ 0 ∧ ‖c⁻¹‖ ≤ (∏ i, (1 - ‖(x i : ℂ)‖) ^ m)⁻¹ := by
  intro c
  have hpos : 0 < ∏ i, (1 - ‖(x i : ℂ)‖) ^ m :=
    prod_pos fun i _ => pow_pos (sub_pos.mpr (interior_norm (hx i) (hx' i))) _
  have hbound : (∏ i, (1 - ‖(x i : ℂ)‖) ^ m) ≤ ‖c‖ := by
    unfold c
    rw [norm_prod]
    apply prod_le_prod₀
    · exact fun i _ => pow_nonneg (sub_nonneg.mpr (interior_norm (hx i) (hx' i)).le) _
    intro i _
    rw [norm_pow]
    have hi := interior_norm (hx i) (hx' i)
    apply pow_le_pow_left₀ (sub_nonneg.mpr hi.le)
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_one, ← pow_mul, norm_pow]
    exact sub_le_sub_left (pow_le_of_le_one (norm_nonneg _) hi.le (by omega : H * 4 ≠ 0)) _
  have hne := hpos.trans_le hbound
  rw [norm_inv]
  exact ⟨norm_pos_iff.mp hne, (inv_le_inv₀ hne hpos).mpr hbound⟩

/-- An exact algebraic inversion, after applying the lower-jet interpolator. -/
theorem filtered_identity {b : ℂ} (hb : b ^ 2 = -1) (m : ℕ)
    (r : ι → ℕ) (a : ι → ℂ) {Q : ℂ[X]} (hq : Q.natDegree < 2 * m) :
    (clearProduct m r a * interpolate hb m (jets b m (product r a * Q))) %ₘ circle ℂ m =
      (∏ i, (1 - a i ^ 4) ^ m) • Q := by
  let c := ∏ i, (1 - a i ^ 4) ^ m
  let I := interpolate hb m (jets b m (product r a * Q))
  have hi : circle ℂ m ∣ I - product r a * Q :=
    (jets_eq hb _ _ _).mp (jets_interpolate hb _ _)
  have he : circle ℂ m ∣ clearProduct m r a * I - c • Q := by
    rw [smul_eq_C_mul, show clearProduct m r a * I - C c * Q =
      clearProduct m r a * (I - product r a * Q) +
        (clearProduct m r a * product r a - C c) * Q by ring]
    exact dvd_add (dvd_mul_of_dvd_right hi _) (dvd_mul_of_dvd_left (clear_all m r a) _)
  refine (modByMonic_eq_of_dvd_sub (circle_monic m) he).trans
    ((modByMonic_eq_self_iff (circle_monic m)).mpr ?_)
  rw [degree_eq_natDegree (circle_monic _).ne_zero, circle_degree]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (natDegree_smul_le c Q).trans_lt hq)

/-- The lower jets control all observations of an entire filtered polynomial
when its unfiltered factor Q has degree below the interpolation dimension. -/
theorem weak_transfer {b : ℂ} (hb : b ^ 2 = -1) (m : ℕ) (r : ι → ℕ)
    (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1) (hh : ∀ n, 0 < h n)
    (hq : ∀ n, (Q n).natDegree < 2 * m)
    (hj : Tendsto (fun n => jets b m (product r (fun i => (x i : ℂ) ^ h n) * Q n))
      atTop (𝓝 0)) :
    WeakZero (fun n => product r (fun i => (x i : ℂ) ^ h n) * Q n) := by
  have hw := ((weak_interpolate hb m hj).cleared r m hx hx' h).map
    (modByMonicHom (circle ℂ m))
  have hz := hw.bounded (fun n => (scalar_bound m hx hx' (hh n)).2)
  have hex : WeakZero Q := by
    convert hz using 1
    funext n
    change Q n = _ • ((clearProduct m r _ * interpolate hb m _) %ₘ circle ℂ m)
    rw [filtered_identity hb m r _ (hq n), inv_smul_smul₀ (scalar_bound m hx hx' (hh n)).1]
  apply hex.product
  intro i n
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (interior_norm (hx i) (hx' i)).le

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
