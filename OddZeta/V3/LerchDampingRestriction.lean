module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reindexing the eigenarray at the least phase denominator · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {e m M T Q : ℕ} [NeZero T] [NeZero Q]

/-- Inclusion of phases along a divisibility of the full levels. -/
def inclusion (h : T ∣ Q) (j : ZMod T) : ZMod Q :=
  (phase_unique (show stdAddChar j ^ Q = 1 by
    obtain ⟨k, rfl⟩ := h
    rw [pow_mul, phase_pow_period, one_pow])).choose

/-- Extending the phase index leaves its numerical phase unchanged. -/
theorem phase_inclusion (h : T ∣ Q) (j : ZMod T) :
    stdAddChar (inclusion h j) = stdAddChar j :=
  (phase_unique (show stdAddChar j ^ Q = 1 by
    obtain ⟨k, rfl⟩ := h
    rw [pow_mul, phase_pow_period, one_pow])).choose_spec.1

/-- The extension of phase indices is injective. -/
theorem inclusion_injective (h : T ∣ Q) : Function.Injective (inclusion h) := by
  intro j k h'
  exact injective_stdAddChar (by rw [← phase_inclusion h j, ← phase_inclusion h k, h'])

/-- After extension, the label order remains the same. -/
theorem order_inclusion (h : T ∣ Q) (e : ℕ) (j : ZMod T) :
    labelOrder e (inclusion h j) = labelOrder e j := by
  rw [labelOrder, labelOrder, label, label, phase_inclusion]

/-- Reducing the phase denominator does not lose any nonzero coefficient. -/
theorem supported_in_range (h : T ∣ Q) (hT : T = e * m)
    (w : ZMod Q → ℂ) (hs : supportLCM e w ∣ m) (b : ZMod Q) (hb : w b ≠ 0) :
    b ∈ Set.range (inclusion h) := by
  have ho : labelOrder e b ∣ supportLCM e w :=
    Finset.dvd_lcm (mem_orders.mpr ⟨b, hb, rfl⟩)
  have hp : stdAddChar b ^ T = 1 := by
    rw [hT, pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp (ho.trans hs)
  obtain ⟨j, hj, _⟩ := phase_unique hp
  exact ⟨j, injective_stdAddChar ((phase_inclusion h j).trans hj)⟩

/-- The reindexed array is nonzero. -/
theorem restriction_nonzero (h : T ∣ Q) (hT : T = e * m)
    (w : ZMod Q → ℂ) (hs : supportLCM e w ∣ m) (hw : w ≠ 0) :
    w ∘ inclusion h ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hw
  obtain ⟨j, rfl⟩ := supported_in_range h hT w hs b hb
  exact fun hz => hb (congrFun hz j)

/-- The order list is unchanged on restriction to a level containing the support. -/
theorem orders_restrict (h : T ∣ Q) (hT : T = e * m)
    (w : ZMod Q → ℂ) (hs : supportLCM e w ∣ m) :
    orders e (w ∘ inclusion h) = orders e w := by
  ext r
  rw [mem_orders, mem_orders]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, hj, order_inclusion h e j⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨j, rfl⟩ := supported_in_range h hT w hs b hb
    exact ⟨j, hb, (order_inclusion h e j).symm⟩

/-- The reindexed relation is exactly the same vector. -/
theorem sum_restrict {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : T ∣ Q) (hT : T = e * m) (w : ZMod Q → ℂ) (hs : supportLCM e w ∣ m)
    (x : ZMod Q → V) :
    (∑ j, (w ∘ inclusion h) j • (x ∘ inclusion h) j) = ∑ b, w b • x b := by
  have ho (b) (_ : b ∈ univ) (hb : b ∉ univ.image (inclusion h)) : w b • x b = 0 := by
    by_cases hn : w b = 0
    · rw [hn, zero_smul]
    · obtain ⟨j, rfl⟩ := supported_in_range h hT w hs b hn
      exact (hb (mem_image_of_mem _ (mem_univ j))).elim
  rw [← sum_subset (subset_univ _) ho, sum_image (inclusion_injective h).injOn]
  rfl

variable [NeZero e]

omit [NeZero T] in
/-- The generator of the order-e rotations is independent of the phase denominator. -/
theorem rotation_generator (hQ : Q = e * M) :
    stdAddChar (M : ZMod Q) = stdAddChar (1 : ZMod e) := by
  have : NeZero M := ⟨fun h => NeZero.ne Q (by rw [hQ, h, mul_zero])⟩
  rw [Nat.mul_comm] at hQ
  subst Q
  simpa only [Nat.cast_one, mul_one] using Character.Distribution.phase_mul M e 1

/-- Restriction commutes with translation by the rotation generator. -/
theorem inclusion_add (h : T ∣ Q) (hQ : Q = e * M) (hT : T = e * m) (j : ZMod T) :
    inclusion h (j + m) = inclusion h j + M := by
  apply injective_stdAddChar
  rw [phase_inclusion, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    phase_inclusion, rotation_generator hQ, rotation_generator hT]

/-- Both the character and the coefficient convention are unchanged. -/
theorem restriction_weight (h : T ∣ Q) (hQ : Q = e * M) (hT : T = e * m)
    (χ : AddChar (ZMod e) ℂ) (w : ZMod Q → ℂ)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b) (j : ZMod T) :
    (w ∘ inclusion h) (j + m) = (χ 1)⁻¹ * (w ∘ inclusion h) j := by
  rw [Function.comp_apply, inclusion_add h hQ hT, hc, Function.comp_apply]

/-- Restriction preserves the linear action of the same rotation. -/
theorem restriction_action {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : T ∣ Q) (hQ : Q = e * M) (hT : T = e * m) (x : ZMod Q → V)
    (ρ : V →ₗ[ℂ] V) (hx : ∀ b, ρ (x b) = x (b + M)) (j : ZMod T) :
    ρ ((x ∘ inclusion h) j) = (x ∘ inclusion h) (j + m) := by
  rw [Function.comp_apply, Function.comp_apply, inclusion_add h hQ hT, hx]


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
