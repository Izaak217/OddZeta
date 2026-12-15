module

import Batteries.Tactic.Lint
public import Mathlib.RingTheory.Coprime.Lemmas
public import OddZeta.Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # OddZeta.BlockDigits · v0.3.0

Deterministic recovery of two bounded integers from congruences with
arbitrary errors outside a specified set of pairwise coprime moduli.
-/

@[expose] public section

namespace OddZeta.BlockDigits

/-- The weighted Euclidean box singles out the integer encoded on a
sufficiently large divisor of the modulus. -/
theorem weighted {G M H b r u v : ℤ}
    (hG : G ∣ M) (hr : G ∣ r - b) (hv : M ∣ u * r - v)
    (hb : b ^ 2 ≤ H ^ 2) (hH : 0 < H) (hu : u ^ 2 * H ≤ M)
    (hw : v ^ 2 ≤ M * H) (hgap : 4 * M * H < G ^ 2) :
    u * b = v := by
  have hd : G ∣ u * b - v := by
    have he := dvd_sub (dvd_trans hG hv) (dvd_mul_of_dvd_right hr u)
    convert he using 1
    ring
  have hu' : (u * b)^2 ≤ M * H := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg u)).trans
      (by simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_right hu hH.le)
  have hs : (u * b - v)^2 < G^2 := by
    have he : (u*b-v)^2 ≤ 2*(u*b)^2+2*v^2 := by
      nlinarith only [sq_nonneg (u*b+v)]
    linarith only [he, hu', hw, hgap]
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
  exact sq_lt_sq.mp hs

/-- The first lift is read modulo p. The second is read only after
the first decoded integer has been substituted, now modulo p squared.
The assumptions permit both lifts to be arbitrary off the good set. -/
theorem two_digits {S : Finset ℤ} {M H b c r s u v t z m : ℤ}
    {A B C : ℤ → ℤ}
    (hc : (S : Set ℤ).Pairwise (fun p q => IsCoprime p q))
    (hp : ∀ p ∈ S, p ≠ 0)
    (hB : ∀ p ∈ S, IsCoprime p (B p)) (hC : ∀ p ∈ S, IsCoprime p (C p))
    (hG : (∏ p ∈ S, p) ∣ M)
    (hgap : 4 * M * H < (∏ p ∈ S, p) ^ 2)
    (hH : 0 < H) (hb : b^2 ≤ H^2) (hc' : c^2 ≤ H^2)
    (hsignal : ∀ p ∈ S, p^2 ∣ A p + B p * b + p * C p * c)
    (hfirst : ∀ p ∈ S, p ∣ A p + B p * r)
    (hline : M ∣ u * r - v) (hu : u ^ 2 * H ≤ M) (hv : v ^ 2 ≤ M * H)
    (hu0 : u ≠ 0) (hm : u * m = v)
    (hsecond : ∀ p ∈ S, p^2 ∣ A p + B p * m + p * C p * s)
    (hline' : M ∣ t * s - z) (ht : t ^ 2 * H ≤ M) (hz : z ^ 2 ≤ M * H) :
    m = b ∧ t * c = z := by
  have hr : (∏ p ∈ S, p) ∣ r - b := by
    apply Finset.prod_dvd_of_coprime (s := fun x : ℤ => x) hc
    intro p h
    apply (hB p h).dvd_of_dvd_mul_left
    obtain ⟨i, hi⟩ := hfirst p h
    obtain ⟨j, hj⟩ := hsignal p h
    refine ⟨i-p*j+C p*c, ?_⟩
    linear_combination hi - hj
  have hmb : m = b := mul_left_cancel₀ hu0
    (hm.trans (weighted hG hr hline hb hH hu hv hgap).symm)
  subst m
  refine ⟨rfl, weighted hG ?_ hline' hc' hH ht hz hgap⟩
  apply Finset.prod_dvd_of_coprime (s := fun x : ℤ => x) hc
  intro p h
  apply (hC p h).dvd_of_dvd_mul_left
  obtain ⟨i, hi⟩ := hsecond p h
  obtain ⟨j, hj⟩ := hsignal p h
  refine ⟨i-j, mul_left_cancel₀ (hp p h) ?_⟩
  linear_combination hi - hj

end OddZeta.BlockDigits

#lint+ docBlameThm
