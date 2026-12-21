module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdKernel

/-! # Coordinates for a change of Legendre point basis · v3.0.4

Substitution of the actual point coordinates commutes with interpolation
in the two variables. The unordered rows include diagonal entries once.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent.Shear

open Forms Forms.Abel
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)]
variable {X : Type} [AddCommGroup X] [Module ℚ X]

/-- Rational substitution on a single list of marked points. -/
def expand (s : D.Selection) (i : I) (x : Fiber s i → X) (j : J i) : X :=
  ∑ a : Fiber s i, coord s i j a • x a

/-- The coordinate transition follows from the two marked point equations
and independence of the target basis in the rationalized group. -/
theorem coordinates (s t : D.Selection) (i : I) (j : J i) (a : Fiber t i) :
    (∑ b : Fiber s i, coord s i j b * coord t i b a) = coord t i j a := by
  let P (a : Fiber t i) := rationalPoint (D.hm i) (D.t i a)
  let c (a : Fiber t i) := (∑ b : Fiber s i, coord s i j b * coord t i b a) - coord t i j a
  have hc : ∑ a, c a • P a = 0 := by
    simp only [c, P, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, coord_eq, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (t.independent i) c hc a)

/-- Interpolating the same linear quantity twice has no further effect. -/
theorem expand_expand (s t : D.Selection) (i : I) (x : Fiber t i → X) (j : J i) :
    expand s i (fun b => expand t i x b) j = expand t i x j := by
  simp only [expand, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, coordinates]

/-- Exchange the two finite sums on possibly different bases. -/
theorem commute (s t : D.Selection) (i : I) (x : Fiber s i → Fiber t i → X) (j k : J i) :
    expand s i (fun a => expand t i (x a) k) j =
      expand t i (fun b => expand s i (fun a => x a b) j) k := by
  simp only [expand, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Interpolate a table on one basis in the two ordered variables. -/
def interpolate (s : D.Selection) (i : I) (x : Fiber s i → Fiber s i → X) (j k : J i) : X :=
  expand s i (fun b => expand s i (x b) j) k

/-- Restrict a table of actual endpoints to a basis and interpolate it back. -/
def project (s : D.Selection) (x : Square J → X) (p : Square J) : X :=
  interpolate s p.1 (fun b a => x ⟨p.1,a,b⟩) p.2.1 p.2.2

/-- Bilinear interpolation through a second marked basis cancels. -/
theorem interpolate_twice (s t : D.Selection) (i : I) (x : Fiber t i → Fiber t i → X)
    (j k : J i) :
    interpolate s i (fun b a => interpolate t i x a b) j k = interpolate t i x j k := by
  have hu (b : Fiber s i) :
      expand s i (fun a => expand t i (fun d => expand t i (x d) a) b) j =
      expand t i (fun d => expand t i (x d) j) b := by
    rw [commute s t i (fun a d => expand t i (x d) a) j b]
    simp only [expand_expand]
  simp only [interpolate, hu, expand_expand]

/-- Projection fixes every bilinear table interpolated on another basis. -/
theorem project_project (s t : D.Selection) (x : Square J → X) (p : Square J) :
    project s (project t x) p = project t x p := by
  obtain ⟨i,j,k⟩ := p
  exact interpolate_twice s t i (fun b a => x ⟨i,a,b⟩) j k

variable [∀ i, LinearOrder (J i)]

/-- An unordered label on a selected basis specifies an original ordered pair. -/
def mark (s : D.Selection) (u : Pair (Fiber s)) : Square J :=
  ⟨(upper u).1,(upper u).2.1,(upper u).2.2⟩

omit [∀ i, Fintype (J i)] [AddCommGroup X] [Module ℚ X] in
/-- Orientation of the representatives has no effect on symmetric tables. -/
theorem mark_eq (s : D.Selection) (x : Square J → X)
    (h : ∀ i (j k : J i), x ⟨i,j,k⟩ = x ⟨i,k,j⟩) (i : I) (b a : Fiber s i) :
    x (mark s ⟨i,Sym2.mk b a⟩) = x ⟨i,a,b⟩ := by
  change x ⟨i,(min b a).val,(max b a).val⟩ = _
  rcases le_total b a with hl|hl
  · rw [min_eq_left hl,max_eq_right hl,h i b a]
  rw [min_eq_right hl,max_eq_left hl]

/-- The symmetric coefficient row is the interpolation of the coordinate
vectors of unordered pairs. -/
theorem row_eq (s : D.Selection) (i : I) (j k : J i) :
    symmetricRow s ⟨i,j,k⟩ = interpolate s i
      (fun b a => Pi.single (⟨i,Sym2.mk b a⟩ : Pair (Fiber s)) (1 : ℚ)) j k := by
  funext u
  simp only [symmetricRow,interpolate,expand,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Pi.single_apply]

/-- Both orders of an off-diagonal pair contribute to the same label. -/
theorem row_swap (s : D.Selection) (i : I) (j k : J i) :
    symmetricRow s ⟨i,j,k⟩ = symmetricRow s ⟨i,k,j⟩ := by
  rw [row_eq,row_eq,interpolate,interpolate,commute]
  congr 1
  funext a
  congr 1
  funext b
  rw [Sym2.eq_swap]

/-- The first basis rows transform by ordinary bilinear substitution. -/
theorem project_row (s t : D.Selection) (p : Square J) :
    project s (symmetricRow t) p = symmetricRow t p := by
  obtain ⟨i,j,k⟩ := p
  simp only [project,row_eq,interpolate_twice]

variable [Fintype I]

/-- Evaluating the genuine symmetric row on an arbitrary symmetric table
agrees with the ordered double sum, including for an empty basis. -/
theorem project_eq (s : D.Selection) (x : Square J → X)
    (h : ∀ i (j k : J i), x ⟨i,j,k⟩ = x ⟨i,k,j⟩) (p : Square J) :
    project s x p = Fintype.linearCombination ℚ (x ∘ mark s) (symmetricRow s p) := by
  obtain ⟨i,j,k⟩ := p
  rw [row_eq]
  simp only [project,interpolate,expand,map_sum,map_smul,Fintype.linearCombination_apply_single,
    one_smul,Function.comp_apply,mark_eq s x h]

/-- A linear change of coordinates sends each first symmetric row to the second. -/
theorem row_transport (s t : D.Selection) (p : Square J) :
    Fintype.linearCombination ℚ (symmetricRow t ∘ mark s) (symmetricRow s p) =
      symmetricRow t p :=
  (project_eq s _ (row_swap t) p).symm.trans (project_row s t p)

/-- Every rational relation among selected symmetric rows is independent
of the point basis, even with repetitions and several curves. -/
theorem kernel_eq (s t : D.Selection) {A : Type} [Fintype A] (b : A → Square J) :
    LinearMap.ker (Kernel.evaluate (symmetricRow s ∘ b)) =
      LinearMap.ker (Kernel.evaluate (symmetricRow t ∘ b)) := by
  have step (u v : D.Selection) : LinearMap.ker (Kernel.evaluate (symmetricRow u ∘ b)) ≤
      LinearMap.ker (Kernel.evaluate (symmetricRow v ∘ b)) := by
    intro c hc
    have he : ∑ a, c a • symmetricRow u (b a) = 0 := hc
    change ∑ a, c a • symmetricRow v (b a) = 0
    simpa only [map_sum,map_smul,row_transport,map_zero] using
      congrArg (Fintype.linearCombination ℚ (symmetricRow v ∘ mark u)) he
  exact le_antisymm (step s t) (step t s)

end OddZeta.V3.Legendre.Third.Dependent.Shear
end

#lint+ docBlameThm
