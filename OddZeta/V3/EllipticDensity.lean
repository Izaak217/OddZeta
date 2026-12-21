module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticPerfect
public import OddZeta.V3.EllipticKummer

/-! # Independent special linear motions over solvable coefficients · v3.0.0

Every simultaneous polynomial identity on the arithmetic image with
the old factors fixed holds on the full product of the special linear
groups. This remains true on every finite-index restriction, including
subgroups which are not normal. The first translation span can be
taken on the very same arithmetic subgroup.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open scoped commutatorElement

variable {Γ K I : Type} [Group Γ] [Field K] {ρ : Action Γ K I}
    {H L : Subgroup Γ}

/-- Visibility persists on enlarging the subgroup. -/
theorem Visible.mono {a : Frame K I} (ha : Visible ρ H a) (h : H ≤ L) :
    Visible ρ L a :=
  fun f hf hz => ha f hf (fun g hg => hz g (h hg))

/-- Elementary directions persist on enlarging the subgroup. -/
theorem Elementary.mono (ha : Elementary ρ H) (h : H ≤ L) : Elementary ρ L :=
  ⟨fun i t => (ha.upper i t).mono h, fun i t => (ha.lower i t).mono h⟩

variable [CharZero K]

/-- Both elementary directions independently at any derived depth
and inside any fixed finite-index subgroup. -/
theorem OpenImage.derived (ho : OpenImage ρ) (n : ℕ) (hh : H.index ≠ 0) :
    Elementary ρ (Subgroup.derivedSeries Γ n ⊓ H) := by
  induction n with
  | zero =>
    change Elementary ρ (⊤ ⊓ H)
    rw [top_inf_eq]
    exact ho.elementary hh
  | succ n ih =>
    apply ih.comm.mono
    exact le_inf (Subgroup.commutator_mono inf_le_left inf_le_left)
      ((Subgroup.commutator_le_self _).trans inf_le_right)

/-- The product of the special linear groups satisfies every polynomial
identity on an arbitrarily deep arithmetic derived subgroup. -/
theorem derived_density [Fintype I] (ho : OpenImage ρ) (n : ℕ)
    {f : (I → Mat K) → K} (hf : Regular f)
    (hz : ∀ g ∈ Subgroup.derivedSeries Γ n, f (fun i => point (ρ i g)) = 0)
    (M : I → Mat K) (hd : ∀ i, det (M i) = 1) : f M = 0 :=
  (ho.derived n (H := ⊤) (by simp)).vanish hf (fun g hg => hz g hg.1) M hd

variable {S : Type} [Group S] [Group.IsSolvable S]

/-- Both elementary directions remain visible with the old action killed. -/
theorem OpenImage.solvable (ho : OpenImage ρ) (σ : Γ →* S) (hh : H.index ≠ 0) :
    Elementary ρ (σ.ker ⊓ H) := by
  obtain ⟨n,hn⟩ := kills_derived σ
  exact (ho.derived n hh).mono (inf_le_inf hn le_rfl)

/-- Simultaneous determinant-one specializations with all solvable
coefficients fixed and arbitrary finite extensions allowed. -/
theorem solvable_density [Fintype I] (ho : OpenImage ρ) (σ : Γ →* S)
    (H : Subgroup Γ) (hh : H.index ≠ 0) {f : (I → Mat K) → K} (hf : Regular f)
    (hz : ∀ g ∈ σ.ker ⊓ H, f (fun i => point (ρ i g)) = 0)
    (M : I → Mat K) (hd : ∀ i, det (M i) = 1) : f M = 0 :=
  (ho.solvable σ hh).vanish hf hz M hd

/-- The two input properties for the simultaneous period argument,
on one and the same restricted arithmetic image. -/
theorem motions [Fintype I] {J : I → Type} [∀ i, Fintype (J i)] {c : Γ → Block K J}
    (hc : Crossed ρ c) (ho : OpenImage ρ) (hi : KummerIndependent ρ c)
    (σ : Γ →* S) (H : Subgroup Γ) (hh : H.index ≠ 0) :
    Elementary ρ (σ.ker ⊓ H) ∧ translations ρ c (σ.ker ⊓ H) = ⊤ :=
  ⟨ho.solvable σ hh, solvable_finite_top hc ho hi σ H hh⟩

end OddZeta.V3.Elliptic

#lint+ docBlameThm
