module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusPath
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Spectral reading of matrix powers · v3.0.0

From the Weil weights of a Frobenius operator we recover the
trajectory of all of its powers with the required sign. Generalized
eigenspaces suffice, including when there are nontrivial Jordan blocks.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Frobenius

open Module

variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    {W : Scale K} {T : End K X} {a s : K}

/-- A scalar coordinate of the trajectory of a vector. -/
def track (T : End K X) (f : X →ₗ[K] K) (v : X) (n : ℕ) := f ((T^n) v)

/-- The shift on the trajectory is the original operator acting on its source. -/
theorem track_delta (T : End K X) (f : X →ₗ[K] K) (v : X) (a : K) :
    delta a (track T f v) = track T f ((T-a • 1) v) := by
  funext n
  change f ((T^(n+1)) v) - a*f ((T^n) v) = f ((T^n) (T v - a • v))
  rw [pow_succ,mul_apply_eq_comp,map_sub,map_smul,map_sub,map_smul,smul_eq_mul]

/-- Every generalized eigenvector gives a generalized scalar wave. -/
theorem track_wave (f : X →ₗ[K] K) {v : X} (hv : v ∈ T.maxGenEigenspace a) :
    track T f v ∈ waves a := by
  obtain ⟨m,hm⟩ := (End.mem_maxGenEigenspace T a v).mp hv
  have he (k : ℕ) : (delta a ^ k) (track T f v) = track T f (((T-a • 1)^k) v) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,track_delta]
  refine mem_waves.mpr ⟨m,?_⟩
  rw [he,hm]
  funext n
  simp [track]

/-- The common sign condition on the actual eigenvalues. -/
def Homogeneous (W : Scale K) (T : End K X) (s : K) : Prop :=
  ∀ a, T.HasEigenvalue a → a ∈ band W s

/-- Spectral decomposition used by the parity argument. -/
theorem trajectory [IsAlgClosed K] [FiniteDimensional K X]
    (h : Homogeneous W T s) (v : X) : Path W (fun n => (T^n) v) (s • v) := by
  have hv : v ∈ ⨆ a, T.maxGenEigenspace a := by
    rw [T.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | zero =>
    simp only [map_zero,smul_zero]
    exact Path.const _
  | add _ _ _ _ ih ik =>
    simp only [map_add,smul_add]
    exact ih.add ik
  | mem a v hv =>
    by_cases hz : v = 0
    · simp only [hz,map_zero,smul_zero]
      exact Path.const _
    have he : T.HasEigenvalue a :=
      End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one
        (by
          intro hb
          change T.maxGenEigenspace a = ⊥ at hb
          rw [hb] at hv
          exact hz hv)
    apply Path.of_reads
    intro f
    have hh := Signed.wave (h a he) (track_wave f hv)
    rw [map_smul,smul_eq_mul]
    simp only [track,pow_zero,one_apply_eq_self] at hh
    exact hh

/-- Left multiplication has no additional eigenvalues. -/
theorem Homogeneous.left (h : Homogeneous W T s) :
    Homogeneous W (LinearMap.mul K (End K X) T) s := by
  intro a ha
  obtain ⟨L,hL⟩ := ha.exists_hasEigenvector
  obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! hn
    exact hL.2 (LinearMap.ext hn)
  apply h
  apply End.hasEigenvalue_of_hasEigenvector (x := L v)
  refine ⟨End.mem_eigenspace_iff.mpr ?_,hv⟩
  exact DFunLike.congr_fun hL.apply_eq_smul v

/-- Read the matrix itself, so the same sign applies in every
polynomial involving the original representation entries. -/
theorem powers [IsAlgClosed K] [FiniteDimensional K X] (h : Homogeneous W T s) :
    Path W (fun n => T^n) (s • (1 : End K X)) := by
  let L := LinearMap.mul K (End K X) T
  have he (n : ℕ) : (L^n) (1 : End K X) = T^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,ih]
      rfl
  have hp : Path W (fun n => (L^n) (1 : End K X)) (s • (1 : End K X)) :=
    trajectory h.left 1
  simp only [he] at hp
  exact hp

end Frobenius
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
