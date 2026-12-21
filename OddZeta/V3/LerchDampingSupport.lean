module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingResidue
public import OddZeta.V3.LerchDampingSupportLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Divisibility-maximal orders on the actual support · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

variable {e M Q m d : ℕ} [NeZero Q]

/-- The orders of the labels whose eigenarray coefficient is nonzero. -/
def orders (e : ℕ) (w : ZMod Q → ℂ) : Finset ℕ :=
  (univ.filter (fun b => w b ≠ 0)).image (labelOrder e)

/-- The orders maximal for divisibility on the actual support. -/
def maxOrders (e : ℕ) (w : ZMod Q → ℂ) : Finset ℕ :=
  (orders e w).filter fun m => ∀ n ∈ orders e w, m ∣ n → n = m

/-- The least phase denominator of the supporting labels. -/
def supportLCM (e : ℕ) (w : ZMod Q → ℂ) : ℕ := (orders e w).lcm id

/-- A support order has a specific nonzero label as witness. -/
theorem mem_orders {w : ZMod Q → ℂ} : m ∈ orders e w ↔ ∃ b, w b ≠ 0 ∧ labelOrder e b = m := by
  simp [orders]

/-- Each support order divides the initial phase denominator. -/
theorem order_dvd (hQ : Q = e * M) {w : ZMod Q → ℂ} (h : m ∈ orders e w) : m ∣ M := by
  obtain ⟨b, _, rfl⟩ := mem_orders.mp h
  exact label_order_dvd hQ b

/-- Any support order is positive, since it divides the full phase modulus. -/
theorem order_pos {w : ZMod Q → ℂ} (h : m ∈ orders e w) : 0 < m := by
  obtain ⟨b, _, rfl⟩ := mem_orders.mp h
  refine Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one ?_) (NeZero.pos Q)
  rw [label, ← pow_mul, Nat.mul_comm, pow_mul, phase_pow_period, one_pow]

/-- The actual least phase denominator divides the original denominator. -/
theorem supportLCM_dvd (hQ : Q = e * M) (w : ZMod Q → ℂ) : supportLCM e w ∣ M :=
  lcm_dvd fun _ h => order_dvd hQ h

/-- The least phase denominator is positive, with value one for empty support. -/
theorem supportLCM_pos (e : ℕ) (w : ZMod Q → ℂ) : 0 < supportLCM e w :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ h => (order_pos h).ne')

/-- Each label order on the support divides a maximal order. -/
theorem below_maximal {w : ZMod Q → ℂ} (h : m ∈ orders e w) :
    ∃ n ∈ maxOrders e w, m ∣ n := by
  let S := (orders e w).filter fun n => m ∣ n
  obtain ⟨n, hn, hm⟩ := exists_max_image S id ⟨m, mem_filter.mpr ⟨h, dvd_refl m⟩⟩
  obtain ⟨hn', hd⟩ := mem_filter.mp hn
  refine ⟨n, mem_filter.mpr ⟨hn', ?_⟩, hd⟩
  intro k hk hn
  exact le_antisymm (hm k (mem_filter.mpr ⟨hk, hd.trans hn⟩)) (Nat.le_of_dvd (order_pos hk) hn)

/-- Discarding nonmaximal orders leaves the same least common multiple. -/
theorem maxOrders_lcm (e : ℕ) (w : ZMod Q → ℂ) :
    (maxOrders e w).lcm id = supportLCM e w := by
  apply Nat.dvd_antisymm
  · exact lcm_dvd fun _ h => dvd_lcm (mem_filter.mp h).1
  · apply Finset.lcm_dvd
    intro m h
    obtain ⟨n, hn, hd⟩ := below_maximal h
    exact hd.trans (dvd_lcm hn)

/-- A nonzero array always has a maximal supporting order. -/
theorem maxOrders_nonempty (e : ℕ) {w : ZMod Q → ℂ} (hw : w ≠ 0) :
    (maxOrders e w).Nonempty := by
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hw
  obtain ⟨n, hn, _⟩ := below_maximal
    (show labelOrder e b ∈ orders e w from mem_orders.mpr ⟨b, hb, rfl⟩)
  exact ⟨n, hn⟩

/-- A chosen maximal order has a witness and no larger occurring multiple. -/
theorem maximal_label {w : ZMod Q → ℂ} (h : m ∈ maxOrders e w) :
    (∃ b, w b ≠ 0 ∧ labelOrder e b = m) ∧
      ∀ i, w i ≠ 0 → m ∣ labelOrder e i → labelOrder e i = m := by
  obtain ⟨hm, hmax⟩ := mem_filter.mp h
  exact ⟨mem_orders.mp hm, fun i hi => hmax _ (mem_orders.mpr ⟨i, hi, rfl⟩)⟩

variable [NeZero e] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Product divisibility on exactly the maximal support orders. This applies
without any restriction on e beyond positivity, including the trivial character. -/
theorem support_product_dvd (hQ : Q = e * M) (χ : AddChar (ZMod e) ℂ)
    (hi : Function.Injective χ) (w : ZMod Q → ℂ)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (x : ZMod Q → V) (U : Submodule ℂ V) (hU : (∑ b, w b • x b) ∈ U)
    (D : Ideals d) (ord : D.I → ℕ) (hS : ∀ i ∈ D.places, ord i ∈ maxOrders e w)
    (ht : ∀ i ∈ D.places, PrimitiveTest e M (D.count i) (e.factorization (D.base i)) w x U) :
    (∏ m ∈ maxOrders e w, D.part ord m) ∣ e ^ d :=
  product_dvd hQ χ hi w hc x U hU D _ ord hS ht


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
