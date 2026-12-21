module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed cyclotomic symmetries of a logarithmic relation · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {q : Nat.Primes} {e L Q : ℕ} [NeZero e] [NeZero Q]
    {χ : AddChar (ZMod e) ℂ} {w : ZMod Q → ℂ}

/-- Affine action on the root labels. -/
def affine (u : (ZMod Q)ˣ) (d : ZMod Q) : ZMod Q ≃ ZMod Q where
  toFun b := b * u.val + d
  invFun b := (b - d) * (u⁻¹).val
  left_inv b := by
    change (b * u.val + d - d) * (u⁻¹).val = b
    rw [add_sub_cancel_right, mul_assoc, Units.mul_inv, mul_one]
  right_inv b := by
    change (b - d) * (u⁻¹).val * u.val + d = b
    rw [mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]

/-- Transport the coefficient array by a signed phase action. -/
def moved (w : ZMod Q → ℂ) (u : (ZMod Q)ˣ) (d : ZMod Q) : ZMod Q → ℂ :=
  w ∘ (affine u d).symm

/-- The residue action on the Fourier array is diagonal up to permuting
columns. The sign is evaluated at the original integer exponent. -/
theorem W_moved (w : ZMod Q → ℂ) (u : (ZMod Q)ˣ) (d v : ZMod Q) :
    W (moved w u d) v = stdAddChar d ^ v.val * W w (u.val * v) := by
  rw [W, ← Equiv.sum_comp (affine u d), W, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [moved, Function.comp_apply, Equiv.symm_apply_apply]
  change w b * stdAddChar ((b * u.val + d) * v) = _
  rw [add_mul, AddChar.map_add_eq_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    natCast_zmod_val, mul_comm v d, mul_assoc b]
  ring

omit [NeZero Q] [NeZero e] in
/-- A multiplier congruent to one on the rotation group preserves the
character even when the sign is negative. -/
theorem Eigen.moved (hw : Eigen L χ w) (u : (ZMod Q)ˣ) (d : ZMod Q)
    (hu : (L : ZMod Q) * u.val = L) : Eigen L χ (Primitive.moved w u d) := by
  intro b
  have hi : (L : ZMod Q) * (u⁻¹).val = L := by
    calc
      _ = L * u.val * (u⁻¹).val := by rw [hu]
      _ = _ := by rw [mul_assoc, Units.mul_inv, mul_one]
  change w ((b + L - d) * (u⁻¹).val) = (χ 1)⁻¹ * w ((b - d) * (u⁻¹).val)
  rw [add_sub_right_comm, add_mul, hi, hw _]

/-- A sign is specified by how the given automorphism acts on the e-th
power of the radial root. -/
def Signed (q : Nat.Primes) (e : ℕ) [NeZero e] (u : (ZMod Q)ˣ) (d : ZMod Q) : Prop :=
  ∃ σ : Gamma, (∀ b : ZMod Q, σ (Ordinary.ph b) = Ordinary.ph (b * u.val)) ∧
    σ (Ordinary.rad q.val (2 * e)) ^ e = (Ordinary.rad q.val (2 * e) * Ordinary.ph d) ^ e

/-- Any residual ambiguity in the conjugate radical can be absorbed by
a rotation of the original labels. -/
theorem Signed.lift {u : (ZMod Q)ˣ} {d : ZMod Q} (hs : Signed q e u d) (hQ : Q = e * L) :
    ∃ (σ : Gamma) (j : ZMod e), ∀ b : ZMod Q,
      σ (Ordinary.rad q.val (2 * e) * Ordinary.ph (orbitPoint L b j)) =
        Ordinary.rad q.val (2 * e) * Ordinary.ph (affine u d b) := by
  obtain ⟨σ, hσ, hr⟩ := hs
  let a := Ordinary.rad q.val (2 * e)
  have hn : a ≠ 0 := fun h =>
    radial_ne_zero q.property.one_lt _ (congrArg Subtype.val h)
  have hne : σ a ≠ 0 := by simpa only [map_zero] using σ.injective.ne hn
  change σ a ^ e = (a * Ordinary.ph d) ^ e at hr
  have hv : σ.symm (a * Ordinary.ph d / σ a) ^ e = 1 := by
    rw [← map_pow, div_pow, ← hr, div_self (pow_ne_zero _ hne), map_one]
  obtain ⟨j, hj⟩ := Ordinary.ph_exists hv
  have hj' : σ a * σ (Ordinary.ph j) = a * Ordinary.ph d := by
    rw [hj, AlgEquiv.apply_symm_apply, mul_div_cancel₀ _ hne]
  refine ⟨σ, j, fun b => ?_⟩
  have hor : Ordinary.ph (orbitPoint L b j) = Ordinary.ph b * Ordinary.ph j :=
    Subtype.ext (orbit_phase hQ b j)
  have haf : Ordinary.ph (affine u d b) = Ordinary.ph (b * u.val) * Ordinary.ph d :=
    Subtype.ext (AddChar.map_add_eq_mul _ _ _)
  rw [hor, haf, map_mul, map_mul, hσ b, mul_comm (Ordinary.ph (b * u.val)), ← mul_assoc]
  change σ a * σ (Ordinary.ph j) * _ = _
  rw [hj']
  unfold a
  ring

/-- Signed phase transport preserves the entire logarithmic kernel.
The action is on the arguments and keeps the scalar coefficients fixed. -/
theorem Kernel.moved (h : Kernel q e w) (hQ : Q = e * L) (hw : Eigen L χ w)
    (u : (ZMod Q)ˣ) (d : ZMod Q) (hs : Signed q e u d) :
    Kernel q e (Primitive.moved w u d) := by
  obtain ⟨σ, j, hσ⟩ := hs.lift hQ
  intro g
  have hz := h (σ.trans g)
  rw [← Equiv.sum_comp (Equiv.addRight ((L : ZMod Q) * j.val))] at hz
  rw [← Equiv.sum_comp (affine u d)]
  refine (mul_eq_zero.mp ?_).resolve_left (AddChar.val_isUnit χ⁻¹ j).ne_zero
  rw [mul_sum, ← hz]
  refine sum_congr rfl fun b _ => ?_
  rw [Primitive.moved, Function.comp_apply, Equiv.symm_apply_apply]
  change _ = w (orbitPoint L b j) * Ordinary.logValue
    (g (σ (Ordinary.rad q.val (2 * e) * Ordinary.ph (orbitPoint L b j))))
  rw [hσ, orbit_weight χ w hw, point]
  ring


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
