module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdExact
public import OddZeta.V3.LegendreDependentThirdTwice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

Exact two-variable correction on the oval. The quadratic term is
symmetric, hence the combined evaluated logarithms are symmetric as well.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {C : ∀ i k, Clearing s i k} {f : Principal C}

/-- Rational first-kind defect, measured in real half-periods. -/
def Principal.Closed.q (hf : f.Closed) (i : I) (k : J i) : ℚ :=
  (hf.exact_reduction i k).choose

/-- Both pole eliminations with all three half-period corrections. -/
theorem Principal.Closed.exact_twice (hf : f.Closed) (i : I) (j k : J i) :
    T D ⟨i,j,k⟩ = quad s ⟨i,j,k⟩ + f.differential.total ⟨i,j,k⟩ -
      (hf.q i k:ℂ) * (E (D.m i):ℂ) * first D i j -
      (hf.q i j:ℂ) * (E (D.m i):ℂ) * first D i k +
      (hf.q i j:ℂ) * (hf.q i k:ℂ) * (E (D.m i):ℂ) * (K (D.m i):ℂ) := by
  have hr (a b : J i) : T D ⟨i,a,b⟩ =
      (∑ c : Fiber s i, (coord s i b c:ℂ) * T D ⟨i,a,c⟩) +
      f.differential.L ⟨i,a,b⟩ - (hf.q i b:ℂ) * (E (D.m i):ℂ) * first D i a :=
    (hf.exact_reduction i b).choose_spec.2.2 a
  have he (b : Fiber s i) : T D ⟨i,j,b⟩ =
      (∑ a : Fiber s i, (coord s i j a:ℂ) * T D ⟨i,b,a⟩) +
      f.differential.L ⟨i,b,j⟩ - (hf.q i j:ℂ) * (E (D.m i):ℂ) * first D i b := by
    rw [swap D i j b]
    exact hr b j
  have hu : (∑ b : Fiber s i, (coord s i k b:ℂ) *
      ((hf.q i j:ℂ) * (E (D.m i):ℂ) * first D i b)) =
      (hf.q i j:ℂ) * (E (D.m i):ℂ) *
        (∑ b : Fiber s i, (coord s i k b:ℂ) * first D i b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hk : first D i k - (∑ b : Fiber s i, (coord s i k b:ℂ) * first D i b) =
      (hf.q i k:ℂ) * (K (D.m i):ℂ) := (hf.exact_reduction i k).choose_spec.2.1
  rw [hr j k]
  simp only [he,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    hu,quad,Differential.total]
  linear_combination (hf.q i j:ℂ) * (E (D.m i):ℂ) * hk

/-- The quadratic term is symmetric before applying any period comparison. -/
theorem quad_swap (s : D.Selection) (i : I) (j k : J i) :
    quad s ⟨i,j,k⟩ = quad s ⟨i,k,j⟩ := by
  simp only [quad,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [swap D i b a]
  ring

/-- The combined logarithmic readings obey exact symmetry on the positive oval. -/
theorem Principal.Closed.symmetric (hf : f.Closed) (i : I) (j k : J i) :
    f.differential.total ⟨i,j,k⟩ = f.differential.total ⟨i,k,j⟩ := by
  have he := swap D i j k
  rw [hf.exact_twice,hf.exact_twice,quad_swap s i j k] at he
  linear_combination he

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
