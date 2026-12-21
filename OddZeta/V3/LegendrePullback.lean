module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreForms
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendrePullback · v3.0.0

Substitution by the angular coordinate regularizes the endpoint
singularities. Both integrability and the transformed integrals are proved.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


/-- Substitution with possibly singular endpoint values in the original
integrand. A continuous transformed integrand proves genuine integrability. -/
theorem substitute {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u u' : ℝ → ℝ} {f g : ℝ → V} (ha : 0 ≤ a)
    (hu : ∀ x, HasDerivAt u (u' x) x) (hp : ∀ x ∈ Ioo 0 a, 0 ≤ u' x)
    (he : ∀ x ∈ Ioo 0 a, u' x • f (u x) = g x) (hg : Continuous g) :
    IntervalIntegrable f volume (u 0) (u a) ∧
      (∫ x in u 0..u a, f x) = ∫ x in 0..a, g x := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hn : ∀ x ∈ Ioo (min 0 a) (max 0 a), 0 ≤ u' x := by
    rwa [min_eq_left ha,max_eq_right ha]
  have he' : EqOn (fun x => u' x • (f ∘ u) x) g (uIoo 0 a) := by
    rw [uIoo_of_le ha]
    exact fun _ hx => he _ hx
  constructor
  · apply (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg
      hc.continuousOn (fun x _ => hu x) hn).mp
    exact (hg.intervalIntegrable ..).congr_uIoo he'.symm
  rw [← intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    hc.continuousOn (fun x _ => hu x) hn]
  exact intervalIntegral.integral_congr_uIoo he'

/-- Sine and cosine are both strictly positive on the open integration arc. -/
theorem sin_cos_pos (ha : a ∈ Ioo (0:ℝ) (π/2)) :
    0 < sin a ∧ 0 < cos a :=
  ⟨sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos]),
    cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],ha.2⟩⟩

/-- The angular change is monotone on the integration arc. -/
theorem X'_pos (ha : a ∈ Ioo (0:ℝ) (π/2)) : 0 < X' a := by
  obtain ⟨h₁,h₂⟩ := sin_cos_pos ha
  unfold X'
  positivity

/-- The angular factor is continuous globally. -/
theorem D_cont (m : ℝ) : Continuous (D m) := by
  unfold D X
  fun_prop

/-- The reciprocal angular factor is continuous globally for admissible m. -/
theorem inv_D_cont (hm : m ∈ Ioo (0:ℝ) 1) :
    Continuous (fun x => (D m x)⁻¹) :=
  (D_cont m).inv₀ (fun x => (D_pos hm x).ne')

/-- The signed ordinate satisfies the curve equation at every angle. -/
theorem Y_sq (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) : Y m a ^ 2 = poly m (X a) := by
  rw [Y,mul_pow,mul_pow,D_sq hm,poly,X,cos_sq']

/-- Along the closed first quadrant the ordinate is on the positive sheet. -/
theorem y_X (hm : m ∈ Ioo (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) (π/2)) :
    y m (X a) = Y m a := by
  have hs := sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2,pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show a ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  rw [y,← Y_sq hm,Real.sqrt_sq]
  exact mul_nonneg (mul_nonneg hs hc) (D_pos hm a).le

/-- Pullback of the differential of the first kind. -/
theorem pull_first (hm : m ∈ Ioo (0:ℝ) 1) (ha : a ∈ Ioo (0:ℝ) (π/2)) :
    X' a * omega m (X a) = (D m a)⁻¹ := by
  obtain ⟨hs,hc⟩ := sin_cos_pos ha
  rw [omega,y_X hm ⟨ha.1.le,ha.2.le⟩,X',Y]
  have hd := D_pos hm a
  field_simp

/-- Pullback of the differential of the second kind. -/
theorem pull_second (hm : m ∈ Ioo (0:ℝ) 1) (ha : a ∈ Ioo (0:ℝ) (π/2)) :
    X' a * eta m (X a) = D m a := by
  rw [eta,mul_left_comm,pull_first hm ha,← D_sq hm]
  have hd := D_pos hm a
  field_simp

/-- Pullback of the differential of the third kind. -/
theorem pull_third (hm : m ∈ Ioo (0:ℝ) 1) (t : ℝ) (ha : a ∈ Ioo (0:ℝ) (π/2)) :
    X' a * third m t (X a) = (D m a)⁻¹ / (1-m*t*X a) := by
  rw [third,← mul_div_assoc,pull_first hm ha]

/-- Applying the substitution on an arc ending at the given amplitude. -/
theorem substitute_X {f g : ℝ → ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (he : ∀ a ∈ Ioo (0:ℝ) (π/2), X' a * f (X a) = g a) (hg : Continuous g) :
    IntervalIntegrable f volume 0 s ∧
      (∫ x in 0..s, f x) = ∫ a in 0..angle s, g a := by
  have hsub := Ioo_subset_Ioo (le_refl (0:ℝ)) (angle_mem s).2
  have h := substitute (u := X) (u' := X') (f := f) (g := g) (angle_mem s).1 X_deriv
    (fun _ hx => (X'_pos (hsub hx)).le) (fun _ hx => he _ (hsub hx)) hg
  rwa [X_angle hs,show X 0 = 0 by simp [X]] at h

/-- The actual first integral including its two endpoint cases. -/
theorem F_eq (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (omega m) volume 0 s ∧
      F m s = ∫ a in 0..angle s, (D m a)⁻¹ :=
  substitute_X hs (fun _ ha => pull_first hm ha) (inv_D_cont hm)

/-- The actual second integral including its two endpoint cases. -/
theorem G_eq (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (eta m) volume 0 s ∧
      G m s = ∫ a in 0..angle s, D m a :=
  substitute_X hs (fun _ ha => pull_second hm ha) (D_cont m)

/-- The third angular coefficient is continuous since its poles stay off the arc. -/
theorem third_cont (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    Continuous (fun a => (D m a)⁻¹ / (1-m*t*X a)) := by
  apply (inv_D_cont hm).div _ (fun x => (third_pos hm ht (X_mem x)).ne')
  unfold X
  fun_prop

/-- The actual third integral including its two endpoint cases. -/
theorem P_eq (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (third m t) volume 0 s ∧
      P m s t = ∫ a in 0..angle s, (D m a)⁻¹ / (1-m*t*X a) :=
  substitute_X hs (fun _ ha => pull_third hm t ha) (third_cont hm ht)


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
