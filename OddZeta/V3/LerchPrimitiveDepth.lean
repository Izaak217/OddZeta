module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact primitive exponent of a chosen real sign · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Polynomial

variable {e m ℓ Q : ℕ} [NeZero e] [NeZero Q] {t : ℂ}

/-- The two possible signs over a phase give the same square label. -/
theorem square (e : ℕ) (b : ZMod Q) : label e b ^ 2 = label (2 * e) b := by
  rw [label, label, ← pow_mul, Nat.mul_comm]

omit [NeZero e] in
/-- An active sign above a phase of order m has order dividing 2m. -/
theorem sign_order {b : ZMod Q} (h : labelOrder (2 * e) b = m) :
    label e b ^ (2 * m) = 1 := by
  rw [pow_mul, square, ← h]
  exact pow_orderOf_eq_one _

/-- A positive real damping radical is nonzero and nontorsion. -/
theorem radial_radical (q : Nat.Primes) (N : ℕ) [NeZero N] : Radical (radial q.val N) := by
  refine ⟨radial_ne_zero q.property.one_lt _, fun n hn he => ?_⟩
  have h := congrArg norm he
  rw [norm_pow, norm_one] at h
  exact (pow_lt_one₀ (norm_nonneg _) (radial_norm_lt_one q.property.one_lt _) hn.ne').ne h

/-- Local unit normalization follows from the prime being away from the
damping denominator. -/
theorem radial_unit (q : Nat.Primes) (N : ℕ) [NeZero N] (A : Adic ℓ)
    (hq : ¬ℓ ∣ q.val) : A.v (radial q.val N) = 0 := by
  have h := A.pow (radial_ne_zero q.property.one_lt N) N
  rw [radial_pow, A.inv (Nat.cast_ne_zero.mpr q.property.ne_zero), A.natural _ q.property.pos,
    Nat.factorization_eq_zero_of_not_dvd hq, Nat.cast_zero, neg_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (NeZero.ne _)

/-- The complete product over the 2m signs is the rational integer
p^m minus one, before any valuation is applied. -/
theorem sign_product (q : Nat.Primes) (e m : ℕ) [NeZero e] [NeZero m] :
    (∏ z ∈ nthRootsFinset (2 * m) (1 : ℂ), ((radial q.val (2 * e) ^ e)⁻¹ - z)) =
      ((q.val ^ m - 1 : ℕ) : ℂ) := by
  have hh := X_pow_sub_one_eq_prod (NeZero.pos (2 * m)) (Character.Distribution.phase_one (2 * m))
  have he := congrArg (Polynomial.eval (radial q.val (2 * e) ^ e)⁻¹) hh
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at he
  rw [← he, inv_pow, ← pow_mul, show e * (2 * m) = 2 * e * m by ring, pow_mul, radial_pow,
    inv_pow, inv_inv, Nat.cast_sub (one_le_pow₀ q.property.pos), Nat.cast_pow, Nat.cast_one]

/-- The depth at a chosen sign reducing to one is the entire exponent
of p^m minus one. The residue characteristic is prime to 2m. -/
theorem sign_depth (q : Nat.Primes) (A : Adic ℓ) (hu : A.v (radial q.val (2 * e)) = 0)
    (hm : 0 < m) (hℓ : ¬ℓ ∣ 2 * m) (b : ZMod Q) (hb : labelOrder (2 * e) b = m)
    (h : A.Close (radial q.val (2 * e) ^ e * label e b)) :
    A.v (1 - radial q.val (2 * e) ^ e * label e b) = (q.val ^ m - 1).factorization ℓ := by
  have : NeZero m := ⟨hm.ne'⟩
  have ho := NeZero.pos (2 * m)
  have h₁ := (radial_radical q (2 * e)).pow (NeZero.pos e)
  have h₂ : A.v (radial q.val (2 * e) ^ e) = 0 := by
    rw [A.pow (radial_radical q (2 * e)).1, hu, mul_zero]
  have hv := A.orbit_exponent h₁ h₂ ho hℓ (nthRootsFinset (2 * m) (1 : ℂ))
    (fun z hz => (mem_nthRootsFinset ho (1 : ℂ)).mp hz)
    ((mem_nthRootsFinset ho (1 : ℂ)).mpr (sign_order hb)) h
  rw [sign_product, A.natural _ (Nat.sub_pos_of_lt (one_lt_pow₀ q.property.one_lt hm.ne'))] at hv
  exact hv.symm


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
