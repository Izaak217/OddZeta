module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionAvailable
public import OddZeta.V3.BetaMotionSpan
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # All first and rotated central displacements with the old system fixed · v3.0.0

Commuting two visible lifts gives the full bracket on the retained
rotations. The central subgroup of the polynomial closure is a vector
space, again by powers. Each first-coordinate lift can therefore be
corrected without changing the old coefficient system.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {Γ K A X Z : Type} [Group Γ] [Field K] [CharZero K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]
    {N : Subgroup Γ} {σ : Γ →* A} {x : Γ → X} {z : Γ → Z}
    {B : X →ₗ[K] X →ₗ[K] Z} {v y : X} {w u : Z}

namespace Visible

/-- Invert a visible lift at the old identity by specializing the power polynomial. -/
theorem invert (ha : Visible K N σ x z 0 v w) (h : Law N x z B) :
    Visible K N σ x z 0 (-v) (-w + B v v) := by
  have hb : bin 2 (-1 : K) = 1 := by
    rw [bin, descPochhammer_succ_eval 1, descPochhammer_one, Polynomial.eval_X]
    norm_num [Nat.factorial]
  have he := ha.scale h (m := 0) (by simp) (-1)
  simpa only [rise_split, Finset.range_zero, Finset.sum_empty, smul_zero, add_zero,
    neg_one_smul, hb, one_smul] using he

/-- Two lifts with the same first coordinate give their pure central difference. -/
theorem difference (ha : Visible K N σ x z 0 v w) (hb : Visible K N σ x z 0 v u)
    (h : Law N x z B) : Visible K N σ x z 0 0 (w-u) := by
  have he := ha.mul (hb.invert h) h
  rw [add_zero, mul_zero, add_zero, add_neg_cancel, map_neg] at he
  rwa [add_assoc, add_assoc (-u), add_neg_cancel, add_zero, ← sub_eq_add_neg] at he

/-- The commutator of two visible lifts realizes exactly their bracket. -/
theorem comm (ha : Visible K N σ x z 0 v w) (hb : Visible K N σ x z 0 y u)
    (h : Law N x z B) : Visible K N σ x z 0 0 (B v y - B y v) := by
  have hf := ha.mul hb h
  have hg := hb.mul ha h
  rw [add_zero, mul_zero, add_zero] at hf
  rw [add_zero, mul_zero, add_zero, add_comm y, add_comm u] at hg
  simpa only [add_sub_add_left_eq_sub] using hf.difference hg h

end Visible

/-- The pure central directions visible with the old action fixed. -/
def central (σ : Γ →* A) (h : Law N x z B) : Submodule K Z where
  carrier := {w | Visible K N σ x z 0 0 w}
  zero_mem' := Visible.zero h
  add_mem' := by
    intro w u hw hu
    change Visible K N σ x z 0 0 w at hw
    change Visible K N σ x z 0 0 u at hu
    change Visible K N σ x z 0 0 (w+u)
    simpa using hw.mul hu h
  smul_mem' := by
    intro a w hw
    change Visible K N σ x z 0 0 w at hw
    change Visible K N σ x z 0 0 (a • w)
    simpa [rise_split] using hw.scale h (m := 0) (by simp) a

variable {I : Type} [Fintype I] {q : I → ℕ} {J : I → Type}
    [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)] {P : ∀ i, Polarization K (q i)}
    {p : Γ → First K q J} {r : Γ → Centre K q J}

/-- Arbitrary first lifts at the old identity imply the full retained centre. -/
theorem central_top (h : Law N p r (cross P))
    (hf : ∀ v, ∃ w, Visible K N σ p r 0 v w) : central σ h = ⊤ := by
  apply brackets_full P
  intro a b
  obtain ⟨u,hu⟩ := hf a
  obtain ⟨v,hv⟩ := hf b
  exact hu.comm hv h

/-- Joint polynomial density with the old increment set to zero. -/
theorem joint [N.Normal] {τ : Γ →* Kˣ} {D : Γ →* Module.End K (First K q J)}
    (T : TateLayers N σ τ) (h : Law N p r (cross P)) (hd : NonTate D τ)
    (hx : ∀ g k, k ∈ N → p (g*k*g⁻¹) = D g (p k))
    (ht : Submodule.span K (p '' (N : Set Γ)) = ⊤) (v : First K q J) (w : Centre K q J) :
    Visible K N σ p r 0 v w := by
  have hf := T.fixed_old D h hd hx ht
  obtain ⟨u,hu⟩ := hf v
  have hm : w-u ∈ central σ h := by rw [central_top h hf]; exact Submodule.mem_top
  have hc : Visible K N σ p r 0 0 (w-u) := hm
  simpa only [add_zero, mul_zero, map_zero, LinearMap.zero_apply, zero_add, sub_add_cancel]
    using hc.mul hu h

end OddZeta.V3.Beta

#lint+ docBlameThm
