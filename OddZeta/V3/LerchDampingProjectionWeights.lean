module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingRestriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extracting an eigencomponent of an arbitrary coefficient relation · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {N M Q : ℕ} [NeZero N] [NeZero Q]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Unnormalized character projection along the rotations of a radical.
The coefficient at a label is a Fourier coefficient of its entire orbit. -/
def component (M : ℕ) (w : ZMod Q → ℂ) (s : ZMod N) (b : ZMod Q) : ℂ :=
  ∑ j : ZMod N, stdAddChar (j * s) * w (orbitPoint M b j)

omit [NeZero Q] in
/-- A nonzero label has a nonzero Fourier coefficient. -/
theorem component_exists (N : ℕ) [NeZero N] (M : ℕ) (w : ZMod Q → ℂ) {b : ZMod Q}
    (hb : w b ≠ 0) : ∃ s : ZMod N, component M w s b ≠ 0 := by
  by_contra! h
  let f : ZMod N → ℂ := fun j => w (orbitPoint M b j)
  have hf : f = 0 := by
    apply dft.injective
    rw [map_zero]
    ext1 s
    simpa only [dft_apply, smul_eq_mul, Pi.zero_apply, component, mul_neg] using h (-s)
  have ht := congrFun hf 0
  simp only [f, orbitPoint, val_zero, Nat.cast_zero, mul_zero, add_zero, Pi.zero_apply] at ht
  exact hb ht

/-- A shift by one rotation can be absorbed into the orbit index. -/
theorem orbit_add_one (hQ : Q = N * M) (b : ZMod Q) (j : ZMod N) :
    orbitPoint M (b + (M : ZMod Q)) j = orbitPoint M b (j + 1) := by
  apply injective_stdAddChar
  rw [orbit_phase hQ, orbit_phase hQ, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul, rotation_generator hQ, mul_assoc, mul_comm (stdAddChar (1 : ZMod N))]

/-- Every projection is an eigenarray with the inverse character convention. -/
theorem component_shift (hQ : Q = N * M) (w : ZMod Q → ℂ) (s : ZMod N) (b : ZMod Q) :
    component M w s (b + M) = (stdAddChar s)⁻¹ * component M w s b := by
  have hn : stdAddChar s ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
  rw [component, component]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
    (fun j => stdAddChar (j * s) * w (orbitPoint M b j)), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Equiv.coe_addRight, orbit_add_one hQ, add_mul, one_mul, AddChar.map_add_eq_mul,
    ← mul_assoc, mul_left_comm (stdAddChar s)⁻¹, inv_mul_cancel₀ hn, mul_one]

omit [NeZero N] in
/-- A relation in the rotation-fixed subspace is unchanged by every
nonnegative power of the generating rotation. -/
theorem fixed_translate (w : ZMod Q → ℂ) (x : ZMod Q → V) (U : Submodule ℂ V)
    (hU : (∑ b, w b • x b) ∈ U) (ρ : V →ₗ[ℂ] V) (hρ : ∀ y ∈ U, ρ y = y)
    (hx : ∀ b, ρ (x b) = x (b + M)) (n : ℕ) :
    (∑ b, w b • x (b + (M : ZMod Q) * n)) = ∑ b, w b • x b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := congrArg ρ ih
    rw [hρ _ hU, map_sum] at he
    simpa only [_root_.map_smul, hx, Nat.cast_succ, mul_add, mul_one, add_assoc] using he

/-- Translating the weights by j translates the brackets in the opposite
direction. No inverse endomorphism on the entire ambient space is needed. -/
theorem translate_weights (hQ : Q = N * M) (w : ZMod Q → ℂ) (x : ZMod Q → V)
    (U : Submodule ℂ V) (hU : (∑ b, w b • x b) ∈ U)
    (ρ : V →ₗ[ℂ] V) (hρ : ∀ y ∈ U, ρ y = y) (hx : ∀ b, ρ (x b) = x (b + M))
    (j : ZMod N) : (∑ b, w (orbitPoint M b j) • x b) = ∑ b, w b • x b := by
  have he (b : ZMod Q) : orbitPoint M (orbitPoint M b j) (-j) = b := by
    apply injective_stdAddChar
    rw [orbit_phase hQ, orbit_phase hQ, mul_assoc, ← AddChar.map_add_eq_mul,
      add_neg_cancel, AddChar.map_zero_eq_one, mul_one]
  refine Eq.trans ?_ (fixed_translate w x U hU ρ hρ hx (-j).val)
  change _ = ∑ b, w b • x (orbitPoint M b (-j))
  rw [← Equiv.sum_comp (Equiv.addRight ((M : ZMod Q) * j.val))
    (fun b => w b • x (orbitPoint M b (-j)))]
  refine sum_congr rfl fun b _ => ?_
  change w (orbitPoint M b j) • x b = w (orbitPoint M b j) • x (orbitPoint M (orbitPoint M b j) (-j))
  rw [he]

/-- Every Fourier component is itself a relation modulo the fixed subspace.
This includes the invariant component and does not divide by its order. -/
theorem component_mem (hQ : Q = N * M) (w : ZMod Q → ℂ) (x : ZMod Q → V)
    (U : Submodule ℂ V) (hU : (∑ b, w b • x b) ∈ U)
    (ρ : V →ₗ[ℂ] V) (hρ : ∀ y ∈ U, ρ y = y) (hx : ∀ b, ρ (x b) = x (b + M))
    (s : ZMod N) : (∑ b, component M w s b • x b) ∈ U := by
  simp only [component, sum_smul, mul_smul]
  rw [sum_comm]
  apply Submodule.sum_mem
  intro j _
  rw [← Finset.smul_sum, translate_weights hQ w x U hU ρ hρ hx]
  exact U.smul_mem _ hU


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
