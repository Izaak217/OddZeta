module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite inequality test for primitive logarithmic columns · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {I V P : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  {D : Places V P} {e M Q : ℕ} [NeZero e] [NeZero Q]

/-- Finite complex weight on the complementary phase table, with the
error evaluated before any coefficient summation. -/
def entry (Q : ℕ) [NeZero Q] (e : ℕ) (i : Index) (f : ZMod Q → ℂ) : ℂ :=
  ∑ b, weight (2 * e) i b * f b

/-- Twice the exact logarithmic reading. -/
def reading (q : Nat.Primes) (e Q : ℕ) [NeZero e] [NeZero Q] (g : Gamma) (i : Index) : ℂ :=
  entry Q e i (fun b => 2 * Ordinary.logValue (point q e g b))

/-- Its finite polynomial approximation. -/
def finiteReading (q : Nat.Primes) (e Q : ℕ) [NeZero e] [NeZero Q]
    (n : ℕ) (g : Gamma) (i : Index) : ℂ :=
  entry Q e i (fun b => approximation (point q e g b) n)

/-- Uniform absolute error, computed solely from the finite data. -/
def seriesAllowance (q : Nat.Primes) (e Q n : ℕ) [NeZero Q] (i : Index) : ℝ :=
  ∑ b : ZMod Q, ‖weight (2 * e) i b‖ * error ‖radial q.val (2 * e)‖ n

/-- A linear combination of approximations gives an enclosure with the
sum of the weighted error bounds. -/
theorem reading_error (q : Nat.Primes) (e Q : ℕ) [NeZero e] [NeZero Q]
    (n : ℕ) (g : Gamma) (i : Index) :
    ‖reading q e Q g i - finiteReading q e Q n g i‖ ≤ seriesAllowance q e Q n i := by
  rw [reading, finiteReading, entry, entry, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [← mul_sub, norm_mul, ← point_norm (e := e) q g b]
  exact mul_le_mul_of_nonneg_left (approximation_error _ (by
    rw [point_norm]; exact radial_norm_lt_one q.property.one_lt _) _) (norm_nonneg _)

/-- Algebraic finite test. Each row consists of finitely many embeddings
and algebraic multipliers. Only finite sums, products and absolute values
enter the tested inequality. -/
def Check (q : Nat.Primes) (e Q : ℕ) [NeZero e] [NeZero Q] (x : I → Index) : Prop :=
  ∀ i, ∃ (n k : ℕ) (g : Fin k → Gamma) (a : Fin k → AlgNumbers),
    (∑ j, (‖(if j = i then (1 : ℂ) else 0) -
        ∑ r, (a r : ℂ) * finiteReading q e Q n (g r) (x j)‖ +
      ∑ r, ‖(a r : ℂ)‖ * seriesAllowance q e Q n (x j))) < 1

/-- The tested finite row is within distance strictly less than one of
the corresponding coordinate row after passing to exact logarithms. -/
theorem Check.realized {q : Nat.Primes} {x : I → Index} (H : Check q e Q x) (i : I) :
    ∃ (k : ℕ) (g : Fin k → Gamma) (a : Fin k → AlgNumbers),
      (∑ j, ‖(if j = i then (1 : ℂ) else 0) -
        ∑ r, (a r : ℂ) * reading q e Q (g r) (x j)‖) < 1 := by
  obtain ⟨n, k, g, a, h⟩ := H i
  refine ⟨k, g, a, lt_of_le_of_lt (sum_le_sum fun j _ => ?_) h⟩
  have tri (u y z : ℂ) : ‖u - z‖ ≤ ‖u - y‖ + ‖z - y‖ := by
    rw [norm_sub_rev z y, ← sub_add_sub_cancel u y z]
    exact norm_add_le _ _
  refine (tri _ (∑ r, (a r : ℂ) * finiteReading q e Q n (g r) (x j)) _).trans
    (add_le_add le_rfl ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (reading_error q e Q n (g r) (x j)) (norm_nonneg _)

/-- The finite tests exclude any relation killed by all conjugate
logarithm functionals. -/
theorem Check.vanish {q : Nat.Primes} {x : I → Index} (H : Check q e Q x)
    (c : I → ℂ) (hz : ∀ g, (∑ i, c i * reading q e Q g (x i)) = 0) :
    ∀ i, c i = 0 := by
  intro i
  by_contra hi
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i => ‖c i‖) ⟨i, mem_univ _⟩
  have hp := (norm_pos_iff.mpr hi).trans_le (hj i (mem_univ i))
  obtain ⟨k, g, a, h⟩ := H.realized j
  let r (l : I) := (if l = j then (1 : ℂ) else 0) -
    ∑ u, (a u : ℂ) * reading q e Q (g u) (x l)
  have he : (∑ l, c l * r l) = c j := by
    have hs : (∑ l, c l * ∑ u, (a u : ℂ) * reading q e Q (g u) (x l)) = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun u _ => ?_
      simp_rw [mul_left_comm (c _) (a u : ℂ), ← mul_sum, hz, mul_zero]
    simp only [r, mul_sub, sum_sub_distrib, hs, sub_zero]
    simp
  have hu : ‖c j‖ ≤ ‖c j‖ * ∑ l, ‖r l‖ := by
    conv_lhs => rw [← he]
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hj l (mem_univ l)) (norm_nonneg _)
  exact (not_lt_of_ge hu) (by simpa only [mul_one] using mul_lt_mul_of_pos_left h hp)

/-- A certified group of columns is independent in the original bracket
space, using precisely one real-logarithm functional per embedding. -/
theorem Check.independent {q : Nat.Primes} {x : I → Index} (C : Check q e Q x)
    (H : Ordinary.Archimedean D) (hQ : Q = 2 * e * M) (hp : ∀ i, (x i).prime = q)
    (hl : ∀ i, (x i).level = 2 * e) (hf : ∀ i, (x i).f ∣ M) :
    LinearIndependent ℂ (fun i => (x i).baseClass D.v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply C.vanish c
  intro g
  obtain ⟨L, hL⟩ := point_test H q e Q g
  have hr (i) : reading q e Q g (x i) = 2 * L ((x i).baseClass D.v) := by
    rw [class_sum hQ D.v _ q.val (congrArg Subtype.val (hp i)) (hl i) (hf i),
      map_sum, mul_sum, reading, entry]
    refine sum_congr rfl fun b _ => ?_
    rw [_root_.map_smul, smul_eq_mul, hL]
    ring
  simp_rw [hr, mul_left_comm (c _) 2, ← mul_sum]
  have he := congrArg L hc
  simp only [map_sum, _root_.map_smul, smul_eq_mul, map_zero] at he
  rw [he, mul_zero]


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
