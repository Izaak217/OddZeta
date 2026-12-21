module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Abel

/-! # Sah's central element argument on simultaneous elliptic representations · v3.0.0

There may be several points on each two-dimensional factor. Slopes
and coefficients are in a common field. A single central scalar in
the linear image detects a cocycle which is zero on the simultaneous
linear kernel. No splitting of the representation group is needed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

/-- Two coordinates of a Tate module after extension to the coefficient field. -/
abbrev V (K : Type) := K × K

/-- One vector for every point of every curve. -/
abbrev Block (K : Type) {I : Type} (J : I → Type) := ∀ i, J i → V K

/-- A simultaneous family of linear representations in marked frames. -/
abbrev Action (Γ K I : Type) [Group Γ] [Field K] := I → Γ →* (V K ≃ₗ[K] V K)

variable {Γ K I : Type} [Group Γ] [Field K] {J : I → Type}
  (ρ : Action Γ K I) (c : Γ → Block K J)

/-- The kernel of all linear factors, before imposing any condition
from a previous family of coordinates. -/
def kernel : Subgroup Γ := ⨅ i, (ρ i).ker

/-- The simultaneous linear kernel is read one factor at a time. -/
theorem mem_kernel {g : Γ} : g ∈ kernel ρ ↔ ∀ i, ρ i g = 1 :=
  Subgroup.mem_iInf

/-- Natural linear action on every point column at once. -/
def act (g : Γ) : Module.End K (Block K J) where
  toFun x i j := ρ i g (x i j)
  map_add' _ _ := by funext i j; exact map_add _ _ _
  map_smul' a x := by funext i j; exact map_smul (ρ i g) a (x i j)

/-- Ordinary left cocycle convention for the affine representation. -/
def Crossed : Prop := ∀ g h i j, c (g*h) i j = c g i j + ρ i g (c h i j)

/-- The centrality hypothesis is imposed only in the linear image. -/
def Center : Prop := ∃ z : Γ, ∃ a : K, a ≠ 1 ∧ ∀ i v, ρ i z v = a • v

/-- An upper unipotent supported on a single curve. -/
def UpperAt (i : I) (g : Γ) (a : K) : Prop :=
  (∀ v, ρ i g v = (v.1 + a*v.2, v.2)) ∧ ∀ k, k ≠ i → ρ k g = 1

/-- A lower unipotent supported on a single curve. -/
def LowerAt (i : I) (g : Γ) (a : K) : Prop :=
  (∀ v, ρ i g v = (v.1, v.2 + a*v.1)) ∧ ∀ k, k ≠ i → ρ k g = 1

/-- The only elements needed from the open image theorem. -/
structure OpenImage : Prop where
  /-- A common nontrivial homothety. -/
  center : Center ρ
  /-- One nonidentity upper elementary transformation per curve. -/
  upper : ∀ i, ∃ g a, a ≠ 0 ∧ UpperAt ρ i g a
  /-- One nonidentity lower elementary transformation per curve. -/
  lower : ∀ i, ∃ g a, a ≠ 0 ∧ LowerAt ρ i g a

/-- If a crossed map is zero on the simultaneous kernel, its values
depend only on the linear image. -/
theorem constant_on_kernel (i : I) (d : Γ → V K)
    (hd : ∀ g h, d (g*h) = d g + ρ i g (d h))
    (hz : ∀ g ∈ kernel ρ, d g = 0) {g h : Γ} (he : ∀ k, ρ k g = ρ k h) :
    d g = d h := by
  have hm : g⁻¹*h ∈ kernel ρ := by
    apply (mem_kernel ρ).mpr
    intro k
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have ht := hd g (g⁻¹*h)
  rw [mul_inv_cancel_left, hz _ hm, map_zero, add_zero] at ht
  exact ht.symm

/-- Sah's identity turns vanishing on the linear kernel into a concrete
coboundary in the original group. -/
theorem sah (hc : Center ρ) (i : I) (d : Γ → V K)
    (hd : ∀ g h, d (g*h) = d g + ρ i g (d h))
    (hz : ∀ g ∈ kernel ρ, d g = 0) :
    ∃ v : V K, ∀ g, d g = ρ i g v - v := by
  obtain ⟨z,a,ha,hs⟩ := hc
  refine ⟨(a-1)⁻¹ • d z, fun g => ?_⟩
  have he : ∀ k, ρ k (g*z) = ρ k (z*g) := by
    intro k
    rw [map_mul, map_mul]
    apply LinearEquiv.ext
    intro v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hs, hs, map_smul]
  have h := constant_on_kernel ρ i d hd hz he
  rw [hd, hd, hs] at h
  have hh : ρ i g (d z) - d z = (a-1) • d g := by
    rw [sub_smul, one_smul]
    calc
      _ = d g + ρ i g (d z) - d z - d g := by abel
      _ = _ := by rw [h]; abel
  rw [map_smul, ← smul_sub, hh, inv_smul_smul₀ (sub_ne_zero.mpr ha)]

variable [∀ i, Fintype (J i)]

/-- A coefficient combination within one curve. -/
def combination (i : I) (b : J i → K) (g : Γ) := ∑ j, b j • c g i j

/-- The exact cohomological consequence of Mordell–Weil injection and
independent points on each curve. -/
def KummerIndependent : Prop :=
  ∀ i (b : J i → K) v, (∀ g, combination c i b g = ρ i g v - v) → b = 0

/-- A linear combination of the cocycles has the same cocycle law. -/
theorem combination_mul (hc : Crossed ρ c) (i : I) (b : J i → K) (g h : Γ) :
    combination c i b (g*h) = combination c i b g + ρ i g (combination c i b h) := by
  simp only [combination, hc g h i, smul_add, Finset.sum_add_distrib, map_sum, map_smul]

/-- Even when the other curves are present, the kernel of the entire
linear action detects every nonzero combination on this curve. -/
theorem kernel_separates (hc : Crossed ρ c) (ho : Center ρ) (hi : KummerIndependent ρ c)
    (i : I) (b : J i → K) (hz : ∀ g ∈ kernel ρ, combination c i b g = 0) : b = 0 := by
  obtain ⟨v,hv⟩ := sah ρ ho i _ (combination_mul ρ c hc i b) hz
  exact hi i b v hv

end OddZeta.V3.Elliptic

#lint+ docBlameThm
