module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientMinorObservation
public import OddZeta.V3.QuotientCritical
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCircleJets · v3.0.0

Uniform quotients §§2,5. Logarithmic Hermite interpolation at the
two circle nodes in the unscaled powers of X∂.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

open Minor

variable {s m j h N : ℕ} {a : F}

/-- The two circle nodes in a fixed order. -/
def point (a : F) (t : Bool) : F := if t then a else -a

/-- A square root of −1 is nonzero. -/
theorem root_ne (ha : a ^ 2 = -1) : a ≠ 0 := by
  intro h
  simp [h] at ha

/-- Both nodes square to −1. -/
theorem point_sq (ha : a ^ 2 = -1) (t : Bool) : point a t ^ 2 = -1 := by
  cases t <;> simp [point, ha]

/-- A node is nonzero. -/
theorem point_ne (ha : a ^ 2 = -1) (t : Bool) : point a t ≠ 0 :=
  root_ne (point_sq ha t)

/-- The two linear circle factors are distinct. -/
theorem roots_ne [CharZero F] (ha : a ^ 2 = -1) : a ≠ -a := by
  intro e
  have he : 2 * a = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact e.symm
  exact mul_ne_zero (by norm_num) (root_ne ha) he

/-- Factorization at both nodes, including multiplicities. -/
theorem circle_factor (ha : a ^ 2 = -1) (m : ℕ) :
    circle F m = (X - C a) ^ m * (X - C (-a)) ^ m := by
  rw [circle, ← mul_pow, ← ha, map_pow, map_neg]
  ring

/-- The j-th unscaled logarithmic jet at z. -/
def jet (z : F) (j : ℕ) : F[X] →ₗ[F] F := (leval z).comp (theta F ^ j)

/-- Zeroth jet. -/
theorem jet_zero (z : F) (P : F[X]) : jet z 0 P = P.eval z := by
  rw [jet, pow_zero, LinearMap.comp_apply, one_apply_eq_self]
  rfl

/-- Advancing the jet order once. -/
theorem jet_next (z : F) (j : ℕ) (P : F[X]) : jet z (j + 1) P = jet z j (theta F P) := by
  rw [jet, pow_succ]
  rfl

/-- Evaluation of both Hermite jets simultaneously. -/
def jets (a : F) (m : ℕ) : F[X] →ₗ[F] (Bool × Fin m → F) :=
  LinearMap.pi fun i => jet (point a i.1) i.2.val

variable [CharZero F]

/-- Both logarithmic jets vanish exactly on the circle ideal. -/
theorem jets_zero (ha : a ^ 2 = -1) (m : ℕ) (P : F[X]) :
    jets a m P = 0 ↔ circle F m ∣ P := by
  have hc : ∀ d, 0 < d → d < m → (d : F) ≠ 0 :=
    fun _ hd _ => Nat.cast_ne_zero.mpr hd.ne'
  have hdiv : circle F m ∣ P ↔ ∀ t, (X - C (point a t)) ^ m ∣ P := by
    rw [circle_factor ha, Bool.forall_bool]
    simp only [point, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => ⟨(dvd_mul_left _ _).trans h, (dvd_mul_right _ _).trans h⟩,
      fun h => (distinct_coprime (roots_ne ha) _ _).mul_dvd h.2 h.1⟩
  rw [hdiv]
  constructor
  · intro h t
    apply (theta_zero (point_ne ha t) hc P).mp
    exact fun r hr => congrFun h (t, ⟨r, hr⟩)
  · intro h
    funext i
    exact (theta_zero (point_ne ha i.1) hc P).mpr (h i.1) i.2.val i.2.isLt

/-- Congruent polynomials have equal jets and conversely. -/
theorem jets_eq (ha : a ^ 2 = -1) (m : ℕ) (P Q : F[X]) :
    jets a m P = jets a m Q ↔ circle F m ∣ P - Q := by
  rw [← jets_zero ha, map_sub, sub_eq_zero]

/-- Interpolation in ordinary coefficient coordinates. -/
def hermite (a : F) (m : ℕ) : (Fin (2*m) → F) →ₗ[F] (Bool × Fin m → F) :=
  (jets a m).comp ((degreeLT F (2*m)).subtype.comp (degreeLTEquiv F (2*m)).symm.toLinearMap)

/-- The Hermite map is square and has zero kernel. -/
theorem hermite_bijective (ha : a ^ 2 = -1) (m : ℕ) : Function.Bijective (hermite a m) := by
  apply square_bijective
  · simp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  let P := (degreeLTEquiv F (2*m)).symm w
  have hd := (jets_zero ha m P.val).mp hw
  apply (degreeLTEquiv F (2*m)).symm.injective
  rw [map_zero]
  apply Subtype.ext
  change P.val = 0
  by_contra hp
  have hle := natDegree_le_of_dvd hd hp
  rw [circle_degree] at hle
  exact ((natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp P.property)).not_ge hle

/-- The linear inverse to the two circle jets, as a polynomial. -/
def interpolate (ha : a ^ 2 = -1) (m : ℕ) : (Bool × Fin m → F) →ₗ[F] F[X] :=
  (degreeLT F (2*m)).subtype.comp ((degreeLTEquiv F (2*m)).symm.toLinearMap.comp
    (LinearEquiv.ofBijective (hermite a m) (hermite_bijective ha m)).symm.toLinearMap)

/-- Exact interpolation of every prescribed pair of jets. -/
theorem jets_interpolate (ha : a ^ 2 = -1) (m : ℕ) (w : Bool × Fin m → F) :
    jets a m (interpolate ha m w) = w :=
  (LinearEquiv.ofBijective (hermite a m) (hermite_bijective ha m)).apply_symm_apply w

/-- Interpolation recovers any polynomial of degree below twice the jet length. -/
theorem interpolate_jets (ha : a ^ 2 = -1) (m : ℕ) {P : F[X]} (hp : P.natDegree < 2 * m) :
    interpolate ha m (jets a m P) = P := by
  have hj := (jets_eq ha _ _ _).mp (jets_interpolate ha m (jets a m P))
  apply sub_eq_zero.mp
  by_contra hn
  have hle := natDegree_le_of_dvd hj hn
  rw [circle_degree] at hle
  have hI : interpolate ha m (jets a m P) ∈ degreeLT F (2*m) :=
    ((degreeLTEquiv F (2*m)).symm
      ((LinearEquiv.ofBijective (hermite a m) (hermite_bijective ha m)).symm (jets a m P))).property
  have hP : P ∈ degreeLT F (2*m) :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hp))
  exact ((natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp
    ((degreeLT F (2*m)).sub_mem hI hP))).not_ge hle

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
