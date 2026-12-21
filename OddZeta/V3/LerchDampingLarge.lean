module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingRank
public import OddZeta.V3.LerchDampingPrimitive
public import OddZeta.V3.LerchDampingOrbitMass
public import OddZeta.V3.LerchDampingReindex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Large-base rank on the actual support · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

variable {d e M Q : ℕ} [NeZero Q] {t : ℂ} {A : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The common finite table of prime ideals for the selected support orbits,
together with their conjugate norms, local rings and primitive places. -/
structure Table (d e : ℕ) (A : ℝ) (t : ℂ) (w : ZMod Q → ℂ) (x : ZMod Q → V)
    (U : Submodule ℂ V) where
  /-- All primitive prime ideals in the selected factors, counted once. -/
  ideals : Ideals d
  /-- The residue order at each prime ideal. -/
  ord : ideals.I → ℕ
  /-- Only divisibility-maximal orders are used. -/
  maximal : ∀ i ∈ ideals.places, ord i ∈ maxOrders e w
  /-- Compatible normalized places detecting one nonzero label. -/
  place : ∀ i ∈ ideals.places, PlaceAt e (ord i) (ideals.base i) (ideals.count i) t w x U
  /-- The ideal and archimedean norm factorizations at each maximal order. -/
  mass : ∀ m ∈ maxOrders e w, OrbitMass d m (ideals.part ord m) A

namespace Table

variable {w : ZMod Q → ℂ} {x : ZMod Q → V} {U : Submodule ℂ V} (C : Table d e A t w x U)

/-- For singleton quadratic orbits at 3 or 6, the ramified prime 3 is excluded.
The general threshold has no such qualification. -/
def Large : Prop :=
  1 + (16 : ℝ) ^ d ≤ A ∨ (d = 2 ∧ 22 ≤ A ∧
    ∀ m, ∀ h : m ∈ maxOrders e w,
      (C.mass m h).size = 1 → m = 3 ∨ m = 6 → 3 ∉ (C.mass m h).bad)

/-- At least the elementary contraction threshold is available. -/
theorem large_modulus (hd : 0 < d) (h : C.Large) : 8 / 3 < A := by
  rcases h with h | ⟨_, h, _⟩
  · have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) hd
    rw [pow_one] at hp
    linarith
  · linarith

/-- The lower bound for each maximal order now follows from the norm data. -/
theorem lower (h : C.Large) (m : ℕ) (hm : m ∈ maxOrders e w) :
    (3 * (m : ℝ)) ^ d ≤ (C.ideals.part C.ord m : ℝ) := by
  have hm' := order_pos (mem_filter.mp hm).1
  rcases h with h | ⟨hd, hA, hs⟩
  · exact (C.mass m hm).general hm' h
  · subst d
    exact (C.mass m hm).quadratic hm' hA (hs m hm)

variable [NeZero e]

/-- Primitive places already force the large denominator before any choice
of an archimedean embedding. This covers e = 1 without a logarithm hypothesis. -/
theorem denominator (hQ : Q = e * M) (hd : 0 < d) (h : C.Large) (ht : Radical t)
    (χ : AddChar (ZMod e) ℂ) (hi : Function.Injective χ) (hw : w ≠ 0)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (hU : (∑ b, w b • x b) ∈ U) : 3 * (supportLCM e w : ℝ) ≤ e := by
  have hp := primitive_product_dvd hQ ht χ hi w hc x U hU
    C.ideals C.ord C.maximal C.place
  exact maximal_mass hd (NeZero.pos e) (by norm_num : (1 : ℝ) ≤ 3)
    _ (maxOrders_nonempty e hw) (fun _ hm => order_pos (mem_filter.mp hm).1)
    (by rw [maxOrders_lcm]) _ (C.lower h) hp

/-- The large-base theorem for a reduced nonzero eigenarray on the least level.
All estimates are proved from the orbit norm identities and unramified valuations. -/
theorem rank (hQ : Q = e * M) (hd : 0 < d) (h : C.Large) (ht : Radical t)
    (χ : AddChar (ZMod e) ℂ) (hi : Function.Injective χ) (hw : w ≠ 0)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (hM : supportLCM e w = M)
    (ρ : V →ₗ[ℂ] V) (hρ : ∀ y ∈ U, ρ y = y) (hx : ∀ b, ρ (x b) = x (b + M))
    (hl : ∀ u : (ZMod Q)ˣ, ∃ (s : ℂ) (a : ℝ), LogOrbit e x u s ∧ ‖s‖ ^ e = a⁻¹ ∧ A ≤ a) :
    (∑ b, w b • x b) ∉ U := by
  intro hU
  have he := C.denominator hQ hd h ht χ hi hw hc hU
  rw [hM] at he
  refine arch_rank hQ (by norm_num : (2 : ℝ) ≤ 3) he χ hi w hw hc x U ρ hρ hx ?_ hU
  intro u
  obtain ⟨s, a, hL, hs, ha⟩ := hl u
  have ha' := (C.large_modulus hd h).trans_le ha
  have hs' : ‖s‖ ≤ 1 := by
    by_contra! h1
    have hp := one_le_pow₀ h1.le (n := e)
    rw [hs] at hp
    exact (inv_lt_one_of_one_lt₀ (by linarith : 1 < a)).not_ge hp
  exact ⟨s, a, hL, by rw [disk, ite_eq_left hs', hs], by linarith,
    tailRatio_lt_one ha' (by norm_num)⟩

end Table


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
