module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveRotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reducing interior rank to a single active band of finite conductor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {I V P : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  {J : Finset Index} {q : Nat.Primes} {e M Q : ℕ} [NeZero e] [NeZero Q]
  {x : I → Index} {c : I → ℂ}

/-- A finite group of distinct active entries after rotation projection.
Only the indexing and coefficient support are specified here. -/
structure Band (J : Finset Index) (q : Nat.Primes) (e M Q : ℕ) [NeZero e] [NeZero Q]
    (x : I → Index) (c : I → ℂ) where
  /-- The rotation is nontrivial. -/
  period : 1 < e
  /-- The total level retains both signs. -/
  full : Q = 2 * e * M
  /-- An active nonconstant conductor. -/
  u : I
  /-- At least one nonordinary term is present. -/
  nonordinary : (x u).f ≠ 1
  /-- Entries do not repeat. -/
  distinct : Function.Injective x
  /-- The original finite family. -/
  source : ∀ i, x i ∈ J
  /-- The damping prime is common. -/
  prime : ∀ i, (x i).prime = q
  /-- All entries have the same weight. -/
  weight : ∀ i, (x i).k = (x u).k
  /-- All levels equal twice the rotation period. -/
  level : ∀ i, (x i).level = 2 * e
  /-- All shifts give the same character on rotations. -/
  frequency : ∀ i, (x i).frequency = (x u).frequency
  /-- Entries with zero coefficient were dropped. -/
  active : ∀ i, c i ≠ 0
  /-- Use exactly the least common multiple of the remaining conductors. -/
  least : univ.lcm (fun i => (x i).f) = M

namespace Band

variable (B : Band J q e M Q x c)

/-- The complete coefficient array on the reduced circle. -/
def w (_B : Band J q e M Q x c) : ZMod Q → ℂ := total (2 * e) x c

include B in
/-- The same total level expressed as a rotation period times a label count. -/
theorem full' : Q = e * (2 * M) := by rw [B.full]; ring

include B in
/-- All occurring conductors divide the phase level. -/
theorem divides (i : I) : (x i).f ∣ M := by
  rw [← B.least]
  exact dvd_lcm (mem_univ i)

/-- Nonzero labels have exactly the orders of the active conductors. -/
theorem orders_eq : orders (2 * e) B.w = univ.image (fun i => (x i).f) := by
  rw [w, supported B.full x c B.distinct B.level B.divides B.prime B.weight]
  rw [filter_true_of_mem (fun i _ => B.active i)]

/-- The prescribed conductor level is minimal even after all cancellations
within the Fourier array. -/
theorem minimal : supportLCM (2 * e) B.w = M := by
  rw [supportLCM, B.orders_eq]
  apply Nat.dvd_antisymm
  · refine lcm_dvd fun m hm => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    exact B.divides i
  · refine B.least ▸ ?_
    exact lcm_dvd fun i hi => dvd_lcm (mem_image_of_mem _ hi)

/-- The set of orders contains a nontrivial element. -/
theorem nontrivial : (x B.u).f ∈ orders (2 * e) B.w := by
  rw [B.orders_eq]
  exact mem_image_of_mem _ (mem_univ B.u)

/-- Both sign lifts are retained, and the combined array is nonzero. -/
theorem nonzero : B.w ≠ 0 := by
  obtain ⟨b, hb, _⟩ := mem_orders.mp B.nontrivial
  exact fun h => hb (congrFun h b)

/-- An actual faithful additive character for the band. -/
theorem eigen : ∃ χ : AddChar (ZMod e) ℂ, Function.Injective χ ∧
    ∀ b, B.w (b + ((2 * M : ℕ) : ZMod Q)) = (χ 1)⁻¹ * B.w b := by
  have hp : (x B.u).period = e := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (B.level B.u)
  obtain ⟨χ, hi, he⟩ := character _ hp
  exact ⟨χ, hi, by rw [he]; exact total_shift B.full x c B.level B.u B.frequency⟩

/-- Each bracket is evaluated at an actual root of the damped argument. -/
def point (_B : Band J q e M Q x c) (v : ℂ → V) (b : ZMod Q) : V :=
  v (1 - radial q.val (2 * e) * stdAddChar b)

/-- A relation of the original columns becomes a relation on this full circle. -/
theorem relation (v : ℂ → V) (h : (∑ i, c i • (x i).baseClass v) = 0) :
    (∑ b, B.w b • B.point v b) = 0 :=
  (total_sum B.full v x c q.val (fun i => congrArg Subtype.val (B.prime i))
    B.level B.divides).trans h

end Band


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
