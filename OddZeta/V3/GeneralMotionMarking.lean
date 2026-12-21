module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionArithmetic
public import OddZeta.V3.FrobeniusSpectrum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! # Rational centers and scalar extension · v3.0.0

The projected span contradiction is applied over the rational
dyadic field. An eigenvalue calculation finds a rational center
for the Frobenius action there. Only then are the displacements
transported to the chosen coefficient field and moved to the
given splitting of the endpoint line.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module
open Frobenius (Scale Homogeneous)

variable {Γ R I K X : Type} [Group Γ] [Fintype R] [Fintype I]
    [Field K] [Algebra ℚ_[2] K] [AddCommGroup X] [Module K X]

/-- Inclusion of rational coordinates followed by a split change of basis. -/
def extend (e : (R → K) ≃ₗ[K] X) (v : R → ℚ_[2]) : X :=
  e (fun i => algebraMap ℚ_[2] K (v i))

/-- The rational action and path readings in the chosen extended basis. -/
structure Marking (D : Arithmetic Γ R I) (ρ : Γ →* End K X) (x : Γ → X) where
  /-- The marked change of basis on the compact module. -/
  e : (R → K) ≃ₗ[K] X
  /-- The chosen splitting of the rational endpoint. -/
  origin : X
  /-- Equivariance of the compact comparison. -/
  compact : ∀ g v, ρ g (extend e v) = extend e (D.ρ g v)
  /-- The relative comparison of the chosen splitting. -/
  path : ∀ g, x g = extend e (D.x g) + ρ g origin - origin

namespace Marking

variable {D : Arithmetic Γ R I} {ρ : Γ →* End K X} {x : Γ → X} (M : Marking D ρ x)

omit [Fintype R] in
/-- Faithfulness of the scalar extension. -/
theorem injective (e : (R → K) ≃ₗ[K] X) : Function.Injective (extend e) := by
  intro u v h
  funext i
  exact (algebraMap ℚ_[2] K).injective (congrFun (e.injective h) i)

omit [Fintype R] in
/-- The scalar extension respects addition. -/
theorem add (e : (R → K) ≃ₗ[K] X) (u v : R → ℚ_[2]) :
    extend e (u + v) = extend e u + extend e v := by
  unfold extend
  rw [← map_add]
  congr 1
  funext i
  exact map_add _ _ _

omit [Fintype R] in
/-- The scalar extension respects subtraction. -/
theorem sub (e : (R → K) ≃ₗ[K] X) (u v : R → ℚ_[2]) :
    extend e (u - v) = extend e u - extend e v := by
  unfold extend
  rw [← map_sub]
  congr 1
  funext i
  exact map_sub _ _ _

omit [Fintype R] in
/-- Extending a scalar multiple uses the structural embedding of fields. -/
theorem smul (e : (R → K) ≃ₗ[K] X) (a : ℚ_[2]) (v : R → ℚ_[2]) :
    extend e (a • v) = algebraMap ℚ_[2] K a • extend e v := by
  unfold extend
  rw [← map_smul]
  congr 1
  funext i
  exact map_mul _ _ _

/-- Every vector in the extended space belongs to the span of the
extended rational vectors, without a finite extension condition on K. -/
theorem full (e : (R → K) ≃ₗ[K] X) (V : Submodule K X)
    (hv : ∀ v, extend e v ∈ V) : V = ⊤ := by
  classical
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← Finset.univ_sum_single x,map_sum]
  apply V.sum_mem
  intro i _
  have he : e (Pi.single i (x i)) = x i • extend e (Pi.single i 1) := by
    rw [extend,← map_smul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  rw [he]
  exact V.smul_mem _ (hv _)

/-- Changing the chosen relative section only changes the center. -/
theorem transport (v : R → ℚ_[2]) (g : Γ) :
    centered ρ x (extend M.e v - M.origin) g = extend M.e (centered D.ρ D.x v g) := by
  rw [centered,centered,M.path,map_sub,M.compact,sub,add]
  abel

/-- The rational spanning result gives full span over the coefficient field. -/
theorem span (hi : LinearIndependent ℤ D.points) (v : R → ℚ_[2]) :
    Submodule.span K (Set.range (centered ρ x (extend M.e v-M.origin))) = ⊤ := by
  let V := Submodule.span K (Set.range (centered ρ x (extend M.e v-M.origin)))
  apply full M.e
  intro y
  have hy : y ∈ Submodule.span ℚ_[2] (Set.range (centered D.ρ D.x v)) := by
    rw [D.span hi]
    exact Submodule.mem_top
  change extend M.e y ∈ V
  induction hy using Submodule.span_induction with
  | mem y he =>
    obtain ⟨g,rfl⟩ := he
    rw [← M.transport]
    exact Submodule.subset_span ⟨g,rfl⟩
  | zero =>
    have he : extend M.e 0 = 0 := by simp [extend]; rfl
    rw [he]
    exact V.zero_mem
  | add _ _ _ _ ih ik => rw [add]; exact V.add_mem ih ik
  | smul c _ _ ih => rw [smul]; exact V.smul_mem _ ih

include M in
/-- Weight one excludes the eigenvalue one even on the rational
space. Hence the affine Frobenius has a rational fixed point. -/
theorem center [CharZero K] {W : Scale K} (γ : Γ) (h : Homogeneous W (ρ γ) (-1)) :
    ∃ v : R → ℚ_[2], centered D.ρ D.x v γ = 0 := by
  have he : extend M.e 0 = 0 := by simp [extend]; rfl
  have hin : Function.Injective (1-D.ρ γ : End ℚ_[2] (R → ℚ_[2])) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    have hz : v - D.ρ γ v = 0 := hv
    by_contra hn
    have hi : extend M.e v ≠ 0 := fun h0 => hn (injective M.e (h0.trans he.symm))
    have ha : (ρ γ).HasEigenvalue 1 := by
      apply End.hasEigenvalue_of_hasEigenvector (x := extend M.e v)
      refine ⟨End.mem_eigenspace_iff.mpr ?_,hi⟩
      rw [M.compact,one_smul,← sub_eq_zero.mp hz]
    have hs := Scale.unique W.unit (h 1 ha)
    norm_num at hs
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hin (D.x γ)
  change v-D.ρ γ v = D.x γ at hv
  exact ⟨v,by rw [centered,← hv,sub_add_cancel,sub_self]⟩

include M in
/-- The same origin, transported through both comparison and section,
annihilates the chosen Frobenius displacement in split coordinates. -/
theorem fixed [CharZero K] {W : Scale K} (γ : Γ) (h : Homogeneous W (ρ γ) (-1))
    (hi : LinearIndependent ℤ D.points) :
    ∃ w : X, centered ρ x w γ = 0 ∧ Submodule.span K (Set.range (centered ρ x w)) = ⊤ := by
  obtain ⟨v,hv⟩ := M.center γ h
  exact ⟨_,by rw [M.transport,hv]; simp [extend]; rfl,M.span hi v⟩

end Marking
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
