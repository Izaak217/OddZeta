module

import Batteries.Tactic.Lint
public import OddZeta.UnitInversion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.UnitRestricted · v0.3.1

Averaging the simultaneous unit mask on an arbitrary prescribed
pattern of excluded primes, with an explicit divisor-count loss.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve.Units

open Finset Filter
open scoped Topology

open Curve Asym

variable {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
    {G : Finset (ι × ι)} {T : Finset (ι → ℤ)} {Q S : Finset Nat.Primes}
    {A : ξ → ι → ℤ} {d : ι → ℕ} {L K : ℕ} {V : ℝ}

/-- Impose the unit conditions on each row of T. -/
def restrict (S : Finset Nat.Primes) (d : ι → ℕ) (T : Finset (ι → ℤ)) :
    Finset (ι → ℤ) := by
  classical
  exact T.filter (mask (primeBase S) d)

omit [Fintype ι] [DecidableEq ι] in
/-- Membership in the restricted set. -/
theorem mem_restrict {x : ι → ℤ} : x ∈ restrict S d T ↔ x ∈ T ∧ mask (primeBase S) d x := by
  classical
  exact mem_filter

/-- Collecting the number of divisors in each coordinate. -/
def cost (r k : ℕ) (S : Finset Nat.Primes) : ℝ :=
  ((primeBase S).divisors.card:ℝ)^r * (k:ℝ) * 3

/-- The signed divisibility sum inside a bad-prime pattern. -/
theorem restricted (h : LatticeBounds G T A d L K V)
    (hd : ∀ i, 0 < d i) (ha : ∀ j i, (d i:ℤ) ∣ A j i)
    (ht : ∀ z ∈ T, ∀ i, (d i:ℤ) ∣ z i)
    (hd' : ∀ p ∈ Q, ∀ i, ¬ p.val ∣ d i) (hq : modulus Q ≤ L)
    (hs : ∀ p ∈ Q, p ∉ S) :
    |((events G Q (restrict S d T)).card:ℝ) -
       partDensity S ^ Fintype.card ι * (events G Q T).card| * L ≤
       prob G Q * (cost (Fintype.card ι) (Fintype.card ξ) S * V) * modulus Q := by
  classical
  let B := primeBase S
  let U := events G Q T
  let R := choices ι B
  let W (b : ι → ℕ) := ∑ x ∈ U, if multiple d b x then (1:ℝ) else 0
  have hswap : events G Q (restrict S d T) = U.filter (mask B d) := by
    ext z
    simp only [U,B,mem_events,mem_restrict,mem_filter,and_assoc,and_comm]
  have htotal : ((events G Q (restrict S d T)).card:ℝ) = ∑ b ∈ R, coeff b * W b := by
    rw [hswap,← sum_boole]
    have he (x:ι → ℤ) : (if mask B d x then (1:ℝ) else 0) =
        ∑ b ∈ R, coeff b * (if multiple d b x then 1 else 0) :=
      mask_sum (primeBase_pos S) d x
    simp_rw [he]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
  have hmain : partDensity S ^ Fintype.card ι * (events G Q T).card =
      ∑ b ∈ R, coeff b * ((U.card:ℝ) / ∏ i, (b i:ℝ)) := by
    rw [← density, sum_mul]
    exact sum_congr rfl fun b _ => by unfold U; ring
  have hc : (modulus Q).Coprime B :=
    Nat.Coprime.prod_left fun p hp => (Curve.Plane.prime_coprime S p).mpr (hs p hp)
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr ((modulus_pos _).trans_le hq)
  rw [htotal, hmain, ← sum_sub_distrib, ← le_div_iff₀ hl]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _b ∈ R, (Fintype.card ξ:ℝ) * (3 * prob G Q * V * modulus Q / L) := by
      refine sum_le_sum fun b hb => ?_
      have hi (i) : b i ∈ B.divisors := (Fintype.mem_piFinset.mp hb) i
      have hu (i) := Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors (hi i)) hc
      have hv (i) := Nat.pos_of_mem_divisors (hi i)
      rw [← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (coeff_le b)).trans
        (divisor_pattern h hd ha ht hd' hq hu hv)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      unfold R B cost
      rw [choices_card,Nat.cast_pow]
      ring

omit [Fintype ι] [DecidableEq ι] in
/-- Exact local parts in the nonzero coordinates of the scaled lattice. -/
theorem mask_iff {x : ι → ℤ} (hd : ∀ i, sPart S (d i) = d i)
    (hx : ∀ i, (d i:ℤ) ∣ x i) (hn : ∀ i, x i ≠ 0) :
    mask (primeBase S) d x ↔ ∀ i, sPart S (x i).natAbs = d i := by
  apply forall_congr'
  intro i
  have he := Int.mul_ediv_cancel' (hx i)
  have ha := Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul ((fun h => hn i (he.symm.trans h)) :
    (d i:ℤ) * (x i / (d i:ℤ)) ≠ 0))
  rw [Nat.coprime_comm, ← sPart_exact S (hd i) ha]
  rw [show d i * (x i / (d i:ℤ)).natAbs = (x i).natAbs by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs he]

end OddZeta.GraphSieve.Units
end

#lint+ docBlameThm
