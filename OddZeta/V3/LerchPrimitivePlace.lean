module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveDepth
public import OddZeta.V3.LerchDampingPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Isolation of one sign orbit at a maximal primitive conductor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {e m ℓ Q M : ℕ} [NeZero e] [NeZero Q] {t : ℂ}
    {V : Type} [AddCommGroup V] [Module ℂ V]

omit [NeZero e] in
/-- Squaring the close sign gives the residual condition on the primitive
phase. -/
theorem square_close (A : Adic ℓ) (ht : t ≠ 0) (hu : A.v t = 0) (b : ZMod Q)
    (h : A.Close (t ^ e * label e b)) : A.Close (t ^ (2 * e) * label (2 * e) b) := by
  have hh : A.Close ((t * stdAddChar b) ^ e) := by rw [mul_pow]; exact h
  have h₀ := mul_ne_zero ht (phase_nonzero b)
  have h₁ := A.phase_unit ht hu b
  have hr := A.close_pow (pow_ne_zero e h₀) (by rw [A.pow h₀, h₁, mul_zero]) hh 2
  rw [← pow_mul, Nat.mul_comm e 2, mul_pow] at hr
  exact hr

omit [NeZero e] in
/-- At a maximal phase order the square labels first coincide, then the
signs coincide by prime-to-2m reduction. This avoids imposing maximality
on the order of the unsquared label. -/
theorem sign_isolate (A : Adic ℓ) (ht : t ≠ 0) (hu : A.v t = 0)
    (w : ZMod Q → ℂ) (hm : m ∈ maxOrders (2 * e) w) (hℓ : ¬ℓ ∣ 2 * m)
    (b : ZMod Q) (ho : labelOrder (2 * e) b = m) (hb : A.Close (t ^ e * label e b))
    {i : ZMod Q} (hi : w i ≠ 0) (h : A.Close (t ^ e * label e i)) :
    label e i = label e b := by
  have hp := order_pos (mem_filter.mp hm).1
  have hs := A.isolate_label (pow_ne_zero (2 * e) ht)
    (by rw [A.pow ht, hu, mul_zero]) hp (fun hd => hℓ (dvd_mul_of_dvd_right hd 2))
    w b ho (square_close A ht hu b hb) (maximal_label hm).2 hi (square_close A ht hu i h)
  have hi' : labelOrder (2 * e) i = m := by rw [labelOrder, hs]; exact ho
  exact A.unique_close (pow_ne_zero e ht) (by rw [A.pow ht, hu, mul_zero])
    (Nat.mul_pos (by decide : 0 < 2) hp) hℓ (sign_order hi') (sign_order ho) h hb

/-- A place on one chosen sign. It is enough to specify reduction to one.
The exponent at that sign and vanishing on all competing orbits are proved
by the local calculation. -/
def AtSign (v : ℂ → V) (q : Nat.Primes) (e m ℓ : ℕ) (b : ZMod Q) : Prop :=
  ∃ (A : Adic ℓ) (L : Module.Dual ℂ V), ¬ℓ ∣ q.val ∧ ¬ℓ ∣ 2 * m ∧
    A.Close (radial q.val (2 * e) ^ e * label e b) ∧
    ∀ i : ZMod Q, L (v (1 - radial q.val (2 * e) * stdAddChar i)) =
      A.v (1 - radial q.val (2 * e) * stdAddChar i)

/-- A single surviving sign over a maximal phase order gives the primitive
Fourier test, with its full initial exponent. -/
theorem sign_test (hQ : Q = e * M) (v : ℂ → V) (q : Nat.Primes)
    (w : ZMod Q → ℂ) (hm : m ∈ maxOrders (2 * e) w)
    (b : ZMod Q) (hw : w b ≠ 0) (ho : labelOrder (2 * e) b = m)
    (h : AtSign v q e m ℓ b) :
    PrimitiveTest e M ((q.val ^ m - 1).factorization ℓ) (e.factorization ℓ)
      w (fun i => v (1 - radial q.val (2 * e) * stdAddChar i)) ⊥ := by
  obtain ⟨A, L, hq, hℓ, hred, hL⟩ := h
  let t := radial q.val (2 * e)
  have ht : Radical t := radial_radical _ _
  have hu : A.v t = 0 := radial_unit q _ A hq
  have hn : (t * stdAddChar b) ^ e ≠ 1 := by
    rw [mul_pow]
    exact (ht.pow (NeZero.pos e)).mul_ne (NeZero.pos Q)
      (by rw [← pow_mul, Nat.mul_comm, pow_mul, phase_pow_period, one_pow])
  have hc : A.v (1 - (t * stdAddChar b) ^ e) = (q.val ^ m - 1).factorization ℓ := by
    rw [mul_pow]
    exact sign_depth q A hu (order_pos (mem_filter.mp hm).1) hℓ b ho hred
  refine ⟨b, L, A.values (mul_ne_zero ht.1 (phase_nonzero b)) (A.phase_unit ht.1 hu b)
    hn hc, hw, ?_, ?_, ?_⟩
  · intro y hy
    rw [show y = 0 from hy, map_zero]
  · intro j
    rw [hL, orbit_phase hQ, ← mul_assoc]
    rfl
  · intro i hi hne
    rw [hL, Complex.ofReal_eq_zero]
    by_contra hv
    have hi0 := mul_ne_zero ht.1 (phase_nonzero i)
    have hiu := A.phase_unit ht.1 hu i
    have hclose := A.close_pow hi0 hiu (A.close_of_nonzero hi0 hiu hv) e
    rw [mul_pow, ← label] at hclose
    exact hne ((same_label hQ b i).mp (sign_isolate A ht.1 hu w hm hℓ b ho hred hi hclose))


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
