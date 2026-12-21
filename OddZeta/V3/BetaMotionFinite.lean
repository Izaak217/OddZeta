module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionClosure
public import OddZeta.V3.BetaMotionKernel

/-! # Joint orbit test at all finite extensions · v3.0.0

We use the normal core of the requested subgroup inside the pure
kernel. Positive powers put each original first motion in this
smaller group up to a nonzero scalar. The conclusion fixes the old
action only in polynomial identities, with no assumption that its
discrete kernel realizes arbitrary displacements.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {Γ K A S C X : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [CommGroup S] [AddCommGroup X] [Module K X] {L : C → Type}
    {π : Γ →* S} {τ : Γ →* Kˣ} {x : Γ → X} {σ : Γ →* A}

/-- An old filtration may be used on every smaller pure subgroup. -/
def TateLayers.restrict {N M : Subgroup Γ} (T : TateLayers N σ τ) (h : M ≤ N) :
    TateLayers M σ τ where
  depth := T.depth
  layer := T.layer
  down := T.down
  final := T.final
  initial g hg := T.initial g (h hg)
  mul := T.mul
  weight := T.weight
  graded := T.graded

namespace Split

variable (D : Split π τ x L)

include D in
/-- Arithmetic powers of a pure-kernel element scale its first translation. -/
theorem pow {g : Γ} (hg : g ∈ π.ker) (n : ℕ) : x (g^n) = n • x g := by
  induction n with
  | zero =>
    have he := D.add π.ker.one_mem 1
    rw [one_mul, left_eq_add] at he
    rw [pow_zero, he, zero_smul]
  | succ n ih => rw [pow_succ', D.add hg, ih, succ_nsmul, add_comm]

/-- Full first rank after passing to any finite-index subgroup. -/
theorem finite_top [CharZero K] [Fintype C] [∀ a, Fintype (L a)] (hi : D.Independent)
    (H : Subgroup Γ) (hh : H.index ≠ 0) :
    Submodule.span K (x '' ((π.ker ⊓ H : Subgroup Γ) : Set Γ)) = ⊤ := by
  apply top_unique
  rw [← D.kernel_top hi]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨n,hn,_,hm⟩ := H.exists_pow_mem_of_index_ne_zero hh g
  let W := Submodule.span K (x '' ((π.ker ⊓ H : Subgroup Γ) : Set Γ))
  have hv : x (g^n) ∈ W := Submodule.subset_span ⟨_,⟨π.ker.pow_mem hg n,hm⟩,rfl⟩
  rw [D.pow hg, ← Nat.cast_smul_eq_nsmul K] at hv
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change x g ∈ W
  simpa only [inv_smul_smul₀ hn'] using W.smul_mem (n : K)⁻¹ hv

end Split

variable {I : Type} [Fintype I] {q : I → ℕ} {J : I → Type}
    [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)] {P : ∀ i, Polarization K (q i)}
    {p : Γ → First K q J} {r : Γ → Centre K q J}
    [CharZero K] [Fintype C] [∀ a, Fintype (L a)]

/-- All pure coordinates and all old mixed Tate coefficients may be
held at their identity readings in a polynomial identity. -/
theorem finite_visible (D : Split π τ p L) (hi : D.Independent)
    (T : TateLayers π.ker σ τ) (h : Law π.ker p r (cross P))
    (H : Subgroup Γ) (hh : H.index ≠ 0) (v : First K q J) (w : Centre K q J) :
    Visible K (π.ker ⊓ H) σ p r 0 v w := by
  have : H.FiniteIndex := ⟨hh⟩
  have hc := D.finite_top hi H.normalCore Subgroup.index_ne_zero
  have hN : π.ker ⊓ H.normalCore ≤ π.ker := inf_le_left
  have hv := joint (T.restrict hN) (h.restrict hN) D.nonTate
    (fun g k hk => D.conjugate g k hk.1) hc v w
  intro f hf hz
  exact hv f hf (fun g hg => hz g ⟨hg.1,H.normalCore_le hg.2⟩)

/-- Identity test in old increment coordinates, allowing arbitrary finite restriction. -/
theorem finite_identity (D : Split π τ p L) (hi : D.Independent)
    (T : TateLayers π.ker σ τ) (h : Law π.ker p r (cross P))
    (H : Subgroup Γ) (hh : H.index ≠ 0)
    {f : A → First K q J → Centre K q J → K} (hf : Test f)
    (hz : ∀ g ∈ π.ker ⊓ H, f (σ g-1) (p g) (r g) = 0)
    (v : First K q J) (w : Centre K q J) : f 0 v w = 0 :=
  finite_visible D hi T h H hh v w f hf hz

end OddZeta.V3.Beta

#lint+ docBlameThm
