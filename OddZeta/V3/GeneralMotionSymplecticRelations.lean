module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticWords
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The homogeneous quotient under all compact translates · v3.0.0

Evaluating a linear combination at m and at its negative separates
its two parity groups. Vanishing under the symplectic group therefore
implies vanishing under all scalar multiples, and conversely.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open GeneralMotion (Regular)

variable {K V D : Type} [Field K] [AddCommGroup V] [Module K V]
    {degree : D → ℕ}

namespace Words

variable [Fintype D] (W : Words K V degree)

/-- Evaluation of the whole padded list as a linear functional. -/
def value (m : End K V) : (D → K) →ₗ[K] K :=
  ∑ d, W.padded d m • LinearMap.proj d

/-- Action of the evaluation row on a coefficient vector. -/
theorem value_apply (m : End K V) (z : D → K) :
    W.value m z = ∑ d, W.padded d m * z d := by
  simp only [value,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply]

/-- A fixed column gives a regular scalar function of the compact matrix. -/
theorem value_regular (z : D → K) : Regular (fun m => W.value m z) := by
  simp only [W.value_apply]
  exact Regular.sum Finset.univ (fun d m => W.padded d m * z d)
    (fun d _ => (W.padded_regular d).mul (.const _))

/-- The vanishing space before choosing a basis of the homogeneous quotient. -/
def relations (S : Set (End K V)) : Submodule K (D → K) :=
  ⨅ m ∈ S, LinearMap.ker (W.value m)

/-- Membership in the kernel is a simultaneous evaluation identity. -/
theorem mem_relations (S : Set (End K V)) (z : D → K) :
    z ∈ W.relations S ↔ ∀ m ∈ S, W.value m z = 0 := by
  simp only [relations,Submodule.mem_iInf,LinearMap.mem_ker]

/-- Evaluating at m and minus m separates the two homogeneous blocks
and evaluates them at any scalar multiple of m. -/
theorem doubled (a : K) (m : End K V) (z : D → K) :
    2 * W.value (a • m) z =
      (a^blockDegree degree 0 + a^blockDegree degree 1) * W.value m z +
      (a^blockDegree degree 0 - a^blockDegree degree 1) * W.value (-m) z := by
  simp only [W.value_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [W.padded_scale,W.padded_neg]
  rcases show degree d % 2 = 0 ∨ degree d % 2 = 1 by omega with h|h <;> rw [h] <;> ring

variable [CharZero K]

/-- Both parity groups vanish at every scalar multiple if they vanish
jointly on the signed pair. -/
theorem scale_zero (a : K) {m : End K V} {z : D → K}
    (hm : W.value m z = 0) (hn : W.value (-m) z = 0) :
    W.value (a • m) z = 0 := by
  have he := W.doubled a m z
  rw [hm,hn,mul_zero,mul_zero,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

/-- All scalar multiples give precisely the same kernel as a sign-stable set. -/
theorem relations_iff (S : Set (End K V)) (neg : ∀ m ∈ S, -m ∈ S) (z : D → K) :
    z ∈ W.relations S ↔ ∀ m ∈ S, ∀ a : K, W.value (a • m) z = 0 := by
  rw [W.mem_relations]
  exact ⟨fun h m hm a => W.scale_zero a (h m hm) (h _ (neg m hm)),
    fun h m hm => by simpa only [one_smul] using h m hm 1⟩

/-- Conversely, vanishing at the same nonzero scalar times every
symplectic matrix suffices to enter the quotient kernel. -/
theorem relations_scaled (S : Set (End K V)) (neg : ∀ m ∈ S, -m ∈ S)
    (z : D → K) {a : K} (ha : a ≠ 0) (h : ∀ m ∈ S, W.value (a • m) z = 0) :
    z ∈ W.relations S := by
  apply (W.mem_relations S z).mpr
  intro m hm
  have hn : W.value (-(a • m)) z = 0 := by rw [← smul_neg]; exact h _ (neg m hm)
  have he := W.scale_zero a⁻¹ (h m hm) hn
  rwa [inv_smul_smul₀ ha] at he

end Words
end OddZeta.V3.Symplectic

#lint+ docBlameThm
