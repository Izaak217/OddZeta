module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingExtract
public import OddZeta.V3.LerchDampingReindex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction to a faithful character on the least supported phase level · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A compressed nonzero eigenrelation, retaining the original radical power,
the exact rotation order e and the order m of a specified active label. -/
structure Reduced (N e m : ℕ) (v : ℂ → V) (t : ℂ) (U : Submodule ℂ V) where
  /-- Size of the kernel. -/
  h : ℕ
  /-- Least label denominator. -/
  M : ℕ
  /-- Full new phase level. -/
  Q : ℕ
  /-- The phase level is positive. -/
  [qpos : NeZero Q]
  /-- The original level is the character order times the kernel size. -/
  level : N = e * h
  /-- The new level is the product of the two reduced indices. -/
  full : Q = e * M
  /-- Character at the exact order. -/
  χ : AddChar (ZMod e) ℂ
  /-- Faithfulness. -/
  faithful : Function.Injective χ
  /-- Compressed coefficients. -/
  w : ZMod Q → ℂ
  /-- At least one coefficient survives. -/
  nonzero : w ≠ 0
  /-- The generator acts by the inverse character. -/
  shift : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b
  /-- No superfluous phase factors remain. -/
  minimal : supportLCM e w = M
  /-- The chosen label order is still in the support. -/
  active : m ∈ orders e w
  /-- Exact relation, with no change of the subspace of fixed units. -/
  relation : (∑ b, w b • v (1 - t ^ h * stdAddChar b)) ∈ U

attribute [instance] Reduced.qpos

variable {N M Q : ℕ} [NeZero N] [NeZero Q]

/-- Compress a specified nonzero Fourier coefficient of the original weights.
The conclusion is valid for arbitrary absolute value of the original radical. -/
theorem reduce_component (hQ : Q = N * M) {v : ℂ → V} (hv : IsBracket v)
    {t : ℂ} (ht : Radical t) (ha : t ∈ algebraicClosure ℚ ℂ)
    (w : ZMod Q → ℂ) (U : Submodule ℂ V)
    (hU : (∑ b, w b • v (1 - t * stdAddChar b)) ∈ U)
    (ρ : V →ₗ[ℂ] V) (hρ : ∀ y ∈ U, ρ y = y)
    (hx : ∀ b : ZMod Q, ρ (v (1 - t * stdAddChar b)) =
      v (1 - t * stdAddChar (b + (M : ZMod Q))))
    (s : ZMod N) (b : ZMod Q) (hb : component M w s b ≠ 0) :
    Nonempty (Reduced N (frequencyOrder s) (labelOrder N b) v t U) := by
  let e := frequencyOrder s
  have he : 0 < e := frequency_pos s
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => NeZero.ne Q (by rw [hQ, h, mul_zero])
  obtain ⟨h, hN⟩ := frequency_dvd s
  have hh : h ≠ 0 := fun hz => NeZero.ne N (by rw [hN, hz, mul_zero])
  have : NeZero h := ⟨hh⟩
  have : NeZero e := ⟨he.ne'⟩
  have : NeZero (e * M) := ⟨(Nat.mul_pos he hM).ne'⟩
  obtain ⟨χ, y, hi, _, hn, hs, _, hm, hr⟩ :=
    extract hQ hv ht ha w U hU ρ hρ hx s b hb (e := e) rfl hN (T := e * M) rfl
  let m := supportLCM e y
  have : NeZero (e * m) := ⟨(support_level_pos e y).ne'⟩
  have hd : e * m ∣ e * M := Nat.mul_dvd_mul_left _ (supportLCM_dvd rfl y)
  have ho := orders_restrict hd (show e * m = e * m from rfl) y (dvd_refl m)
  refine ⟨{
    h := h, M := m, Q := e * m, level := hN, full := rfl,
    χ := χ, faithful := hi, w := y ∘ inclusion hd,
    nonzero := restriction_nonzero hd rfl y (dvd_refl m) hn,
    shift := restriction_weight hd rfl rfl χ y hs,
    minimal := ?_, active := ?_, relation := ?_ }⟩
  · rw [supportLCM, ho]
    rfl
  · rw [ho]
    exact hm
  · have hsum := sum_restrict hd (show e * m = e * m from rfl) y (dvd_refl m)
      (fun j => v (1 - t ^ h * stdAddChar j))
    simp only [Function.comp_apply, phase_inclusion] at hsum
    exact hsum.symm ▸ hr


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
