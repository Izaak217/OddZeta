module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowMoving
/-! # OddZeta.SingleRowMovingOrders · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

variable {p n N k : ℕ} [hp : Fact p.Prime]

/-- The doubled double-grid denominator has valuation 5c at every
eligible prime. -/
theorem double_order (hn : 0<n) (hd : ¬p ∣ n) (hs : 2*n<p*p) :
    (base n n).factorization p = 5*n.centralBinom.factorization p := by
  rw [base_order hn hd (by omega : n+n < p*p),carry_index hs,← two_mul]
  split <;> omega

/-- At an uncarried free start the exact raw order follows from the
smaller positive row. This also applies outside the strip N<3n. -/
theorem moving_regular (hl : n≤N) (hk : 0<k) (hb : orderScale k < p)
    (hs : N+n < p*p) (hu : p ≤ N+n) (hd : ¬p ∣ N)
    (hc : n%p+N%p < p) (hr : p ∉ smallPrimes k (n/p) (N/p)) :
    Good p ((p:ℚ)^(k+3)*R k N n) := by
  have h₁ := Nat.div_add_mod N p
  have h₂ := Nat.div_add_mod n p
  have h₃ : n/p ≤ N/p := Nat.div_le_div_right hl
  have hm := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hd)
  have ht : 0 < N/p := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at h₁
    rw [Nat.eq_zero_of_le_zero (h₃.trans h),mul_zero] at h₂
    omega
  have hp' : 2 < p := (Nat.le_mul_of_pos_right 2
    (by positivity : 0 < (k+1)*(k+2))).trans_lt hb
  have hg : Good p (scale k) := by rw [← scale_eq]; exact Good.small (scale_positive _) hb
  apply Agree.good (no_carry_descent (ℓ:=N/p) hp' hg (by omega) hs (by omega)
    (by rw [Nat.mul_succ]; omega))
  apply good_outside (smaller_bounds hk (by omega) (by omega)).1.ne'
  intro h
  apply hr
  rw [smallPrimes,ite_eq_right ht.ne']
  exact mem_union_right _ h

/-- No integer correction can affect a raw order strictly above five. -/
theorem moving_order {d : ℕ} (hn : 0<n) (hd : ¬p ∣ n) (hs : 2*n<p*p)
    (hd' : 5<d) (hg : Good p ((p:ℚ)^d*R k N n)) (a : ℤ) :
    (moving k n N a).den.factorization p = d := by
  have hc : (base n n).factorization p < d := by
    rw [double_order hn hd hs]
    have ht := central_cap hs
    omega
  apply good_exact (by omega)
  rw [moving,mul_add]
  apply Agree.good _ hg
  simpa only [add_zero] using hg.refl.add (correction_neutral hn hc a)

/-- The possible residue obstruction at a carried prime anywhere
in the strip. -/
def movingZeros (n N : ℕ) : Finset ℕ :=
  (N+n).primesLE.filter fun p => N%p ∈ fixedZeros p (n%p)

/-- Exact order at every retained prime not selected by the fixed-b
zero test. Both no-carry and carry orders are above five for s≥6. -/
theorem moving_exact (hn : 0<n) (hl : n≤N) (hk : 3≤k) (hb : orderScale k < p)
    (hs : N+n < p*p) (hdn : ¬p ∣ n) (hdN : ¬p ∣ N)
    (hr : p ∉ smallPrimes k (n/p) (N/p)) (hz : p ∉ movingZeros n N) (a : ℤ) :
    (moving k n N a).den.factorization p = (numCenter (k+3) (N+n) n).factorization p := by
  have hs' : 2*n < p*p := by omega
  rcases lt_or_ge (N+n) p with h | h
  · have ht := (coarse_cap hb hs).2 h
    have hq := ((Nat.factorization_le_iff_dvd (Rat.den_ne_zero _)
      (coarse_pos k (N+n)).ne').mpr (moving_coarse hn hl k a)) p
    have hw := ((Nat.factorization_le_iff_dvd (numCenter_pos (by omega : n≤N+n) (k+3)).ne'
      (coarse_pos k (N+n)).ne').mpr (numCenter_coarse (by omega) k)) p
    omega
  rw [numCenter_on hl hs h]
  split
  next hc =>
    have hsmall : k+2<p := by
      have := Nat.le_mul_of_pos_left (k+2) (by omega : 0<k+1)
      unfold orderScale at hb
      omega
    have hg : Good p (seed k (N/p) (n/p+1)) :=
      good_outside (band_pos (Nat.succ_pos _) _ _).ne'
        (fun hm => hr (mem_union_left _ hm))
    have he : (carrySum p (n%p) (N%p):ZMod p) ≠ 0 := by
      intro he
      exact hz (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h,hp.out⟩,
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.out.pos),by omega,he⟩⟩)
    rw [← Nat.add_assoc]
    exact moving_order hn hdn hs' (by omega) (carry_good hsmall
      (Nat.mod_lt n hp.out.pos) (Nat.mod_lt N hp.out.pos) (Nat.div_add_mod _ _).symm
      (Nat.div_add_mod _ _).symm (by omega) hs' hs hg he) a
  next hc =>
    exact moving_order hn hdn hs' (by omega)
      (moving_regular hl (by omega) hb hs h hdN (not_le.mp hc) hr) a

end OddZeta.SingleRow

#lint+ docBlameThm

