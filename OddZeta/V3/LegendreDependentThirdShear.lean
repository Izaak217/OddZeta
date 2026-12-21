module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdShearCoordinates
public import OddZeta.V3.LegendreDependentThirdExactTwice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Change of the normalized third-kind logarithms · v3.0.4

On the positive oval the two half-period corrections and their product
are removed by adding E/K times the product of the first-kind entries.
The same corrected table is used for every marked basis.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent.Shear

open Forms Forms.Abel
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J}

/-- The symmetric corrected table, independent of any choice of basis. -/
def U (D : Samples J) (p : Square J) : ℂ :=
  T D p + (E (D.m p.1):ℂ) / (K (D.m p.1):ℂ) * first D p.1 p.2.1 * first D p.1 p.2.2

/-- Exchange of the actual two arguments preserves the corrected table. -/
theorem U_swap (D : Samples J) (i : I) (j k : J i) :
    U D ⟨i,j,k⟩ = U D ⟨i,k,j⟩ := by
  simp only [U,swap D i j k]
  ring

variable [∀ i, Fintype (J i)] {s t : D.Selection}
variable {C : ∀ i k, Clearing s i k} {C' : ∀ i k, Clearing t i k}
variable {f : Principal C} {g : Principal C'}

/-- The first-kind factor on a basis, expressed using its rational winding. -/
theorem first_sum (hf : f.Closed) (i : I) (j : J i) :
    (∑ a : Fiber s i, (coord s i j a:ℂ) * first D i a) =
      first D i j - (hf.q i j:ℂ) * (K (D.m i):ℂ) := by
  have he := (hf.exact_reduction i j).choose_spec.2.1
  rw [show (hf.q i j:ℂ) * (K (D.m i):ℂ) = _ from he.symm,sub_sub_cancel]

/-- Interpolation of the added product factors into two first-kind sums. -/
theorem project_U (s : D.Selection) (i : I) (j k : J i) :
    project s (U D) ⟨i,j,k⟩ = quad s ⟨i,j,k⟩ +
      (E (D.m i):ℂ) / (K (D.m i):ℂ) *
      (∑ a : Fiber s i, (coord s i j a:ℂ) * first D i a) *
      (∑ b : Fiber s i, (coord s i k b:ℂ) * first D i b) := by
  simp only [project,interpolate,expand,U,Rat.smul_def,quad,mul_add,
    Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ?_
    exact Finset.sum_congr rfl fun a _ => by rw [swap D i a b]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact bilinear reduction of U. The only inputs from principal divisors
are the normalized functions and their data at the two branch points. -/
theorem normalized (hf : f.Closed) (p : Square J) :
    U D p = project s (U D) p + f.differential.total p := by
  obtain ⟨i,j,k⟩ := p
  rw [project_U,first_sum hf,first_sum hf]
  have hK : (K (D.m i):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (K_pos (D.hm i)).ne'
  simp only [U,hf.exact_twice]
  field_simp
  ring

/-- Expanding the new triangle in the old basis leaves precisely the
interpolation of the old combined logarithmic readings. -/
theorem change_reading (hf : f.Closed) (hg : g.Closed) (p : Square J) :
    g.differential.total p =
      f.differential.total p - project t f.differential.total p := by
  have hsum (x y : Square J → ℂ) : project t (x + y) p = project t x p + project t y p := by
    simp only [project,interpolate,expand,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  have hx : U D = project s (U D) + f.differential.total := funext (normalized hf)
  have he : project t (U D) p = project t (project s (U D) + f.differential.total) p :=
    congrArg (fun x => project t x p) hx
  rw [hsum,project_project] at he
  have hu := (normalized hf p).symm.trans (normalized hg p)
  rw [he] at hu
  linear_combination -hu

variable [∀ i, LinearOrder (J i)] [Fintype I]

/-- The evaluated logarithmic correction factors through the new symmetric row. -/
theorem reading_shear (hf : f.Closed) (hg : g.Closed) (p : Square J) :
    g.differential.total p = f.differential.total p -
      Fintype.linearCombination ℚ (f.differential.total ∘ mark t) (symmetricRow t p) := by
  rw [change_reading hf hg,project_eq t _ hf.symmetric]

/-- For any selected positions, the same relation in either symmetric kernel
gives exactly the same logarithmic reading, before passing to a ground field. -/
theorem reading_kernel (hf : f.Closed) (hg : g.Closed) {A : Type} [Fintype A]
    (b : A → Square J) (a : Kernel.Relations (symmetricRow t ∘ b)) :
    Kernel.evaluate (g.differential.total ∘ b) a.val =
      Kernel.evaluate (f.differential.total ∘ b) a.val := by
  have hz : ∑ u, a.val u • symmetricRow t (b u) = 0 := a.property
  change (∑ u, a.val u • g.differential.total (b u)) =
    ∑ u, a.val u • f.differential.total (b u)
  simp only [reading_shear hf hg,smul_sub,Finset.sum_sub_distrib,
    ← map_smul,← map_sum,hz,map_zero,sub_zero]

end OddZeta.V3.Legendre.Third.Dependent.Shear
end

#lint+ docBlameThm
