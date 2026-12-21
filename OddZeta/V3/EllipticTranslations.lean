module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticSah
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.GroupTheory.Index

/-! # Elliptic translations and commutators · v3.0.0

The simultaneous kernel of the linear part acts by translations.
Conjugation acts on these translations through the linear part.
Restricting to a normal subgroup therefore leaves an invariant span.
In the derived series the next span contains the differences obtained
by applying group elements from the preceding step.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open scoped commutatorElement

variable {Γ K I : Type} [Group Γ] [Field K] {J : I → Type}
  {ρ : Action Γ K I} {c : Γ → Block K J}

/-- A kernel element remains in the simultaneous kernel after any conjugation. -/
theorem kernel_conj (g : Γ) {h : Γ} (hh : h ∈ kernel ρ) : g*h*g⁻¹ ∈ kernel ρ := by
  apply (mem_kernel ρ).mpr
  intro i
  rw [map_mul, map_mul, (mem_kernel ρ).mp hh, map_inv, mul_one, mul_inv_cancel]

/-- The commutator with a translation is another translation. -/
theorem kernel_comm (g : Γ) {h : Γ} (hh : h ∈ kernel ρ) : ⁅g,h⁆ ∈ kernel ρ :=
  (kernel ρ).mul_mem (kernel_conj g hh) ((kernel ρ).inv_mem hh)

namespace Crossed

variable (hc : Crossed ρ c)

include hc in
/-- The affine law on the full product of vector spaces. -/
theorem mul (g h : Γ) : c (g*h) = c g + act ρ g (c h) :=
  funext fun i => funext fun j => hc g h i j

include hc in
/-- Kernel elements act by additive translations on the left. -/
theorem add {h : Γ} (hh : h ∈ kernel ρ) (g : Γ) : c (h*g) = c h + c g := by
  funext i j
  rw [hc h g, (mem_kernel ρ).mp hh]
  rfl

include hc in
/-- No translational displacement at the identity. -/
theorem one : c 1 = 0 := by
  have h := hc.add (h := 1) ((kernel ρ).one_mem) 1
  rwa [one_mul, left_eq_add] at h

include hc in
/-- Ordinary powers scale translations by integers. -/
theorem pow {h : Γ} (hh : h ∈ kernel ρ) (n : ℕ) : c (h^n) = n • c h := by
  induction n with
  | zero => rw [pow_zero, hc.one, zero_smul]
  | succ n ih => rw [pow_succ', hc.add hh, ih, succ_nsmul, add_comm]

include hc in
/-- Conjugation by an arbitrary group element on the translation subgroup. -/
theorem conj (g : Γ) {h : Γ} (hh : h ∈ kernel ρ) : c (g*h*g⁻¹) = act ρ g (c h) := by
  have h' := hc.add (kernel_conj g hh) g
  rw [inv_mul_cancel_right, hc.mul g h, add_comm (c g)] at h'
  exact (add_right_cancel h').symm

include hc in
/-- The actual commutator translation is the difference of two translates. -/
theorem comm (g : Γ) {h : Γ} (hh : h ∈ kernel ρ) : c ⁅g,h⁆ = act ρ g (c h) - c h := by
  have h' := hc.add (kernel_comm g hh) h
  rw [commutatorElement_def, inv_mul_cancel_right, hc.conj g hh] at h'
  exact eq_sub_iff_add_eq.mpr h'.symm

end Crossed

/-- A subspace stable under the simultaneous linear part. -/
def Stable (ρ : Action Γ K I) (W : Submodule K (Block K J)) : Prop :=
  ∀ g x, x ∈ W → act ρ g x ∈ W

/-- Span of the actual translations coming from a specified subgroup. -/
def translations (ρ : Action Γ K I) (c : Γ → Block K J) (L : Subgroup Γ) :
    Submodule K (Block K J) :=
  Submodule.span K (Set.range fun g : {g : Γ // g ∈ kernel ρ ∧ g ∈ L} => c g.val)

/-- Every indicated translation is in this span. -/
theorem mem_translations {L : Subgroup Γ} {g : Γ} (hg : g ∈ kernel ρ) (hl : g ∈ L) :
    c g ∈ translations ρ c L :=
  Submodule.subset_span ⟨⟨g,hg,hl⟩,rfl⟩

/-- The span over any normal subgroup is stable under all factors,
including elements outside that subgroup. -/
theorem stable_translations (hc : Crossed ρ c) (L : Subgroup Γ) [hL : L.Normal] :
    Stable ρ (translations ρ c L) := by
  intro g x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨h,hh,hl⟩,rfl⟩ := hy
    change act ρ g (c h) ∈ _
    rw [← hc.conj g hh]
    exact mem_translations (kernel_conj g hh) (hL.conj_mem h hl g)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- If the span over a group is full, differences under all of its
elements belong to the translation span over the derived subgroup. -/
theorem derived_difference (hc : Crossed ρ c) {L : Subgroup Γ}
    (ht : translations ρ c L = ⊤) {g : Γ} (hg : g ∈ L) (x : Block K J) :
    act ρ g x - x ∈ translations ρ c ⁅L,L⁆ := by
  let f : Module.End K (Block K J) := act ρ g - LinearMap.id
  have he : translations ρ c L ≤ (translations ρ c ⁅L,L⁆).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨h,hh,hl⟩,rfl⟩
    change act ρ g (c h) - c h ∈ translations ρ c ⁅L,L⁆
    rw [← hc.comm g hh]
    exact mem_translations (kernel_comm g hh) (Subgroup.commutator_mem_commutator hg hl)
  exact he (show x ∈ translations ρ c L by rw [ht]; exact Submodule.mem_top)

end OddZeta.V3.Elliptic

#lint+ docBlameThm
