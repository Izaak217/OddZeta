module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSign

/-! # Vector polynomial maps on the original matrices · v3.0.0

Use linear functionals as coordinates. This makes products of
matrices regular in the forward and inverse entries of the old
action, without assuming the old matrices commute.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion


variable {K S X Y Z : Type} [Field K] [AddCommGroup S] [Module K S]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z]

/-- Regularity of a map into a vector space, in all linear coordinates. -/
def PolynomialMap (K : Type) [Field K] {S X : Type}
    [AddCommGroup S] [Module K S] [AddCommGroup X] [Module K X] (u : S → X) : Prop :=
  ∀ f : X →ₗ[K] K, Regular (fun t => f (u t))

namespace PolynomialMap

variable {u v : S → X} {w : S → Y}

/-- Constant vector maps are regular. -/
theorem const (v : X) : PolynomialMap K (fun _ : S => v) :=
  fun _ => .const _

/-- An arbitrary linear map is regular in vector coordinates. -/
theorem linear (L : S →ₗ[K] X) : PolynomialMap K (fun t => L t) :=
  fun f => .linear (f.comp L)

/-- Postcomposition by a linear transformation. -/
theorem map (hu : PolynomialMap K u) (L : X →ₗ[K] Y) :
    PolynomialMap K (fun t => L (u t)) :=
  fun f => hu (f.comp L)

/-- Sum of vector polynomial maps. -/
theorem add (hu : PolynomialMap K u) (hv : PolynomialMap K v) :
    PolynomialMap K (fun t => u t + v t) := by
  intro f
  simp only [map_add]
  exact (hu f).add (hv f)

/-- Difference of vector polynomial maps. -/
theorem sub (hu : PolynomialMap K u) (hv : PolynomialMap K v) :
    PolynomialMap K (fun t => u t - v t) := by
  intro f
  simp only [map_sub]
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (hu f).add ((Regular.const (-1 : K)).mul (hv f))

/-- A product of two vector polynomial maps. -/
theorem prod (hu : PolynomialMap K u) (hw : PolynomialMap K w) :
    PolynomialMap K (fun t => (u t,w t)) := by
  have h := (hu.map (LinearMap.inl K X Y)).add (hw.map (LinearMap.inr K X Y))
  simpa using h

/-- Bilinear substitution preserves regularity. -/
theorem pair [FiniteDimensional K X] (hu : PolynomialMap K u) (hw : PolynomialMap K w)
    (B : X →ₗ[K] Y →ₗ[K] Z) : PolynomialMap K (fun t => B (u t) (w t)) := by
  intro f
  let b := Module.finBasis K X
  have repr (x : X) : ∑ i, b.coord i x • b i = x := b.sum_repr x
  have he (t : S) :
      f (B (u t) (w t)) = ∑ i, b.coord i (u t) * f (B (b i) (w t)) := by
    calc
      _ = f (B (∑ i, b.coord i (u t) • b i) (w t)) := by rw [repr]
      _ = _ := by simp only [map_sum,map_smul,LinearMap.sum_apply,
        LinearMap.smul_apply,smul_eq_mul]
  simp only [he]
  apply Regular.sum Finset.univ (fun i (t : S) => b.coord i (u t) * f (B (b i) (w t)))
  intro i _
  exact (hu (b.coord i)).mul (hw (f.comp (B (b i))))

/-- A product in an arbitrary finite-dimensional coefficient algebra. -/
theorem mul {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A] {φ ψ : S → A}
    (hφ : PolynomialMap K φ) (hψ : PolynomialMap K ψ) :
    PolynomialMap K (fun t => φ t * ψ t) :=
  hφ.pair hψ (LinearMap.mul K A)

/-- Pull back a regular scalar test along a vector polynomial map. -/
theorem pull (hu : PolynomialMap K u) {f : X → K} (hf : Regular f) :
    Regular (fun t => f (u t)) := by
  induction hf with
  | const c => exact .const _
  | linear f => exact hu f
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

end PolynomialMap
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
