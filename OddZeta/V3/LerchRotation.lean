module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBoundaryRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive eigenvalues of the nonendpoint rotation · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset


namespace Index

variable (i : Index) {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The order of rotation is the reduced denominator of twice the shift. -/
def period : ℕ := (2 * i.a).den

/-- The rotation has nonzero period. -/
theorem period_pos : 0 < i.period := (2 * i.a).den_pos

/-- Reducedness of the chosen rotation frequency. -/
theorem coprime : i.h.Coprime i.period := by
  have hp := Rat.num_pos.mpr (show 0 < 2 * i.a by have := i.ha; positivity)
  have he : (2 * i.a).num.natAbs = (2 * i.a).num.toNat := by omega
  rw [h, period, ← he]
  exact (2 * i.a).reduced

/-- Trivial rotation occurs at precisely the two endpoints. -/
theorem period_one : i.period = 1 ↔ i.Endpoint := by
  have hl : i.level = 2 * i.period := rfl
  constructor
  · intro he
    rw [he, mul_one] at hl
    have hp := i.h_pos
    have hb := i.h_le
    have ht := i.shift_eq
    rw [hl] at hb ht
    rcases (show i.h = 1 ∨ i.h = 2 by omega) with h | h
    · left
      rw [h] at ht
      norm_num at ht
      apply (Rat.cast_inj (α := ℝ)).mp
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using ht
    · right
      rw [h] at ht
      norm_num at ht
      exact_mod_cast ht
  · intro he
    have h := (i.endpoint_data he).1
    omega

/-- The fundamental character of one full rotation of the p-th radical. -/
def frequency : ℂ := ZMod.stdAddChar (2 : ZMod i.level) ^ i.h

/-- A power kills this character exactly at multiples of the reduced period. -/
theorem frequency_pow (n : ℕ) : i.frequency ^ n = 1 ↔ i.period ∣ n := by
  rw [frequency, ← pow_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := i.level)),
    ZMod.injective_stdAddChar.eq_iff, ← Nat.cast_two, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, Nat.mul_comm _ 2,
    show i.level = 2 * i.period by rfl, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  exact ⟨i.coprime.symm.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

/-- The eigenvalue remembers the exact reduced denominator. -/
theorem frequency_order : orderOf i.frequency = i.period := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_iff_pow_eq_one.mpr ((i.frequency_pow _).mpr (dvd_refl _))
  · exact (i.frequency_pow _).mp (pow_orderOf_eq_one _)

/-- A nonendpoint can be detected by a difference of rotations. -/
theorem frequency_ne (hi : ¬i.Endpoint) : i.frequency ≠ 1 := by
  intro he
  have h := i.frequency_order
  rw [he, orderOf_one] at h
  exact hi (i.period_one.mp h.symm)

/-- Reindex a full sign fiber by the primitive rotation of order e. -/
def turn : i.Phases ≃ i.Phases :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (2 : ZMod i.level))

/-- A finite weighted orbit with the reciprocal factor in its coefficients. -/
theorem rotate_sum {I : Type} [Fintype I] (T : V →ₗ[ℂ] V) (s : I ≃ I)
    (w : I → ℂ) (f : I → V) (z : ℂ) (ht : ∀ b, T (f b) = f (s b))
    (hw : ∀ b, w b = z * w (s b)) :
    T (∑ b, w b • f b) = z • ∑ b, w b • f b := by
  rw [map_sum, smul_sum]
  conv_rhs => rw [← Equiv.sum_comp s]
  refine sum_congr rfl fun b _ => ?_
  rw [map_smul, ht, hw b, mul_smul]

/-- Reindexing one sign coordinate gives the reciprocal phase on each coefficient. -/
theorem turn_weight {m n : ℕ} [NeZero m] [NeZero n] (a : ℂ)
    (j : ZMod m) (u r : ZMod n) (h : ℕ) :
    a * (phaseRoot j u ^ h)⁻¹ =
      ZMod.stdAddChar r ^ h * (a * (phaseRoot j (u + r) ^ h)⁻¹) := by
  have hu : ZMod.stdAddChar r ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
  have he : phaseRoot j (u + r) = phaseRoot j u * ZMod.stdAddChar r := by
    rw [phaseRoot, phaseRoot, AddChar.map_add_eq_mul, mul_assoc]
  rw [he, mul_pow, mul_inv, ← mul_assoc a, mul_comm _ ((ZMod.stdAddChar r ^ h)⁻¹),
    mul_inv_cancel_left₀ (pow_ne_zero _ hu)]

/-- Rotating the individual bracket arguments multiplies the complete column by
the predicted primitive character, with the inverse phase in the Fourier weight. -/
theorem rotate_class (v : ℂ → V) (T : V →ₗ[ℂ] V)
    (ht : ∀ b, T (v (1 - i.radical b)) = v (1 - i.radical (i.turn b))) :
    T (i.baseClass v) = i.frequency • i.baseClass v := by
  exact rotate_sum T i.turn
    (fun b => coefficients i.f i.χ b.1 * (phaseRoot b.1 b.2 ^ i.h)⁻¹)
    (fun b => v (1 - i.radical b)) i.frequency ht
    (fun b => turn_weight _ b.1 b.2 2 i.h)

end Index

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
