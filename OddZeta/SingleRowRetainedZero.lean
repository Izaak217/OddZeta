module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowDiagPairs
public import OddZeta.SingleRowLost
public import OddZeta.Congruences
/-! # OddZeta.SingleRowRetainedZero · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

variable {p n e k : ℕ}

/-- The original frame excludes a wrap of the delay at the starting digit. -/
theorem diag_no_wrap (hp : 0<p) (hf : ¬p ∣ frame 1 n (span 1 1 e)) : n%p+e<p := by
  have hd := Nat.div_add_mod n p
  by_contra! h
  apply hf
  have hm := Nat.mod_lt n hp
  exact crossing_dvd (x:=n) (j:=p*(n/p+1)) (Or.inl rfl)
    (by rw [Nat.mul_succ]; omega) (by rw [Nat.mul_succ,span]; omega) (dvd_mul_right _ _)

variable [hp : Fact p.Prime]

/-- A missing digit on the signed reading scale vanishes on the raw
carry scale after multiplication by the fourth power of the pole factor. -/
theorem missing_vanish (hn : 0<n) (hk : k+2<p) (hs : 2*n<p*p) (hc : p≤2*(n%p))
    (hm : Missing p k 1 e n) :
    Agree p ((p:ℚ)^(k+4+n.centralBinom.factorization p)*R k (n+e) n) 0 := by
  have hg := gain_good hs (by omega) hc
  rw [← factor_gain] at hg
  have ht := (hg.refl.pow 4).mul hm.zero
  rw [mul_zero,readScale,row,one_mul] at ht
  rw [← vanish_mul_iff (carry_unit hk hs)]
  have hp' : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  convert ht using 1
  rw [← base_factor n hn,pow_add (p:ℚ) (k+4),pow_add (p:ℚ) k,mul_pow]
  field_simp

/-- Every surviving missing prime on the double grid is a genuine
diagonal zero. -/
theorem retained_zero (hn : 0<n) (hb : orderScale k < p)
    (hs : (1+1)*n+e < p*p) (hf : ¬p ∣ frame 1 n (span 1 1 e))
    (hr : p ∉ smallPrimes k (n/p) (1*n/p)) (hm : p ∈ lost k e n) :
    n%p ∈ diagZeros p e := by
  have hk : k+2<p := by
    have h := Nat.le_mul_of_pos_left (k+2) (by omega : 0<k+1)
    unfold orderScale at hb
    omega
  have hs' : 2*n<p*p := by omega
  obtain ⟨hw,hd⟩ := mem_inter.mp hm
  have ht := (mem_failed.mp hw).2
  have hc : p≤2*(n%p) := by
    have hu := (Nat.mem_primeFactors.mp hd).2.1
    rw [dvd_iff_multiplicity_ne_zero (Nat.centralBinom_ne_zero _),central_value hs'] at hu
    split at hu <;> first | assumption | contradiction
  have hg : Good p (seed k (n/p) (n/p+1)) := by
    rw [one_mul] at hr
    exact good_outside (band_pos (Nat.succ_pos _) _ _).ne'
      (fun h => hr (mem_union_left _ h))
  have he := diag_no_wrap hp.out.pos hf
  have hn' := (Nat.div_add_mod n p).symm
  have hN : n+e=p*(n/p)+(n%p+e) := by omega
  have hz := (carry_zero_iff hk (Nat.mod_lt n hp.out.pos) he hn' hN
    (by omega) hs' (by omega) hg).mp (missing_vanish hn hk hs' hc ht)
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),he,by omega,hz⟩

end OddZeta.SingleRow

#lint+ docBlameThm

