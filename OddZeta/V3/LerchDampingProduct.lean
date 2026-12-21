module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingPlace
public import OddZeta.V3.LerchDampingNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The product of the primitive ideal norms divides the denominator power · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

variable {d e M Q : ℕ} [NeZero e] [NeZero Q]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A lift in the complete rotation orbit above the label of b. -/
def orbitPoint (M : ℕ) (b : ZMod Q) (j : ZMod e) : ZMod Q :=
  b + (M : ZMod Q) * j.val

/-- Different rotations in one orbit give different phase indices. -/
theorem orbit_injective (hQ : Q = e * M) (b : ZMod Q) :
    Function.Injective (orbitPoint (e := e) M b) := by
  have hM : M ≠ 0 := by intro h; exact NeZero.ne Q (by rw [hQ, h, mul_zero])
  intro i j h
  rw [orbitPoint, orbitPoint] at h
  have hm := add_left_cancel h
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, hQ, mul_comm e,
    Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt i.val_lt,
    Nat.mod_eq_of_lt j.val_lt] at hm
  exact ZMod.val_injective _ (mul_left_cancel₀ hM hm)

omit [NeZero Q] in
/-- Propagate the eigenarray identity from a generator to all lifts. -/
theorem orbit_weight (χ : AddChar (ZMod e) ℂ) (w : ZMod Q → ℂ)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b) (b : ZMod Q) (j : ZMod e) :
    w (orbitPoint M b j) = w b * χ⁻¹ j := by
  have ht (n : ℕ) : w (b + (M : ZMod Q) * n) = w b * χ⁻¹ n := by
    induction n with
    | zero => rw [Nat.cast_zero, Nat.cast_zero, mul_zero, add_zero, AddChar.map_zero_eq_one, mul_one]
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ, mul_add, mul_one, ← add_assoc, hc, ih,
        AddChar.map_add_eq_mul, AddChar.inv_apply' χ 1]
      ring
  simpa only [orbitPoint, ZMod.natCast_zmod_val] using ht j.val

/-- A normalized primitive place for one nonzero label. Only the labels with
nonzero coefficient need to be isolated. The fixed subspace consists of units
at this place. -/
def PrimitiveTest (e M c a : ℕ) [NeZero e] (w : ZMod Q → ℂ) (x : ZMod Q → V)
    (U : Submodule ℂ V) : Prop :=
  ∃ b : ZMod Q, ∃ L : V →ₗ[ℂ] ℂ, ∃ D : LocalValues e c a,
    w b ≠ 0 ∧ (∀ y ∈ U, L y = 0) ∧
    (∀ j : ZMod e, L (x (orbitPoint M b j)) = D.f j) ∧
    ∀ i, w i ≠ 0 → i ∉ Set.range (orbitPoint (e := e) M b) → L (x i) = 0

/-- Applying the primitive place to a putative relation leaves a single orbit.
The local Fourier estimate then bounds the ideal exponent by that of e. -/
theorem local_exponent {c a : ℕ} (hQ : Q = e * M) (χ : AddChar (ZMod e) ℂ)
    (hi : Function.Injective χ) (w : ZMod Q → ℂ)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (x : ZMod Q → V) (U : Submodule ℂ V) (hU : (∑ b, w b • x b) ∈ U)
    (ht : PrimitiveTest e M c a w x U) : c ≤ a := by
  obtain ⟨b, L, D, hb, hu, hl, ho⟩ := ht
  have he := hu _ hU
  simp only [map_sum, map_smul, smul_eq_mul] at he
  let f := orbitPoint (e := e) M b
  have hout (i : ZMod Q) (_ : i ∈ univ) (h : i ∉ univ.image f) :
      w i * L (x i) = 0 := by
    by_cases hz : w i = 0
    · rw [hz, zero_mul]
    · rw [ho i hz (by simpa only [mem_image, mem_univ, true_and, Set.mem_range] using h), mul_zero]
  rw [← sum_subset (subset_univ _) hout, sum_image (orbit_injective hQ b).injOn] at he
  have hi' : Function.Injective (χ⁻¹ : AddChar (ZMod e) ℂ) := fun _ _ h => neg_injective (hi h)
  apply D.bound χ⁻¹ hi'
  apply (mul_eq_zero.mp (show w b * (∑ j, χ⁻¹ j * (D.f j : ℂ)) = 0 from ?_)).resolve_left hb
  rw [mul_sum, ← he]
  refine sum_congr rfl fun j _ => ?_
  rw [hl, orbit_weight χ w hc, mul_assoc]

/-- The total divisibility conclusion with no growth hypothesis. It also
applies at e = 1 and at arbitrary archimedean absolute values. -/
theorem product_dvd (hQ : Q = e * M) (χ : AddChar (ZMod e) ℂ)
    (hi : Function.Injective χ) (w : ZMod Q → ℂ)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (x : ZMod Q → V) (U : Submodule ℂ V) (hU : (∑ b, w b • x b) ∈ U)
    (D : Ideals d) (S : Finset ℕ) (ord : D.I → ℕ) (hS : ∀ i ∈ D.places, ord i ∈ S)
    (ht : ∀ i ∈ D.places, PrimitiveTest e M (D.count i) (e.factorization (D.base i)) w x U) :
    (∏ m ∈ S, D.part ord m) ∣ e ^ d := by
  rw [← D.mass_eq_prod ord S hS]
  exact D.mass_dvd (NeZero.pos _) fun i h =>
    local_exponent hQ χ hi w hc x U hU (ht i h)


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
