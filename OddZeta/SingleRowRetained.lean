module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowPool
public import OddZeta.SingleRowOrders
/-! # OddZeta.SingleRowRetained · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

variable {p A n k e : ℕ} [hp : Fact p.Prime]

omit hp in
/-- The shift cannot cross a multiple of p near the right endpoint.
The frame contains the original endpoint as well as every intervening one. -/
theorem no_cross (hf : ¬p ∣ frame A n (span A 1 e)) (j : ℕ) (hl : (A+1)*n ≤ j)
    (hu : j ≤ (A+1)*n+e) : ¬p ∣ j := by
  rw [Nat.succ_mul] at hl hu
  exact fun hd => hf (crossing_dvd (x:=n+A*n) (Or.inr (Or.inr (Or.inr rfl)))
    (by omega) (by unfold span; omega) hd)

omit hp in
/-- The starting point is a unit away from its frame. -/
theorem start_unit (hf : ¬p ∣ frame A n (span A 1 e)) : ¬p ∣ A*n :=
  fun hd => hf (crossing_dvd (Or.inr (Or.inr (Or.inl rfl))) le_rfl
    (Nat.le_add_right _ _) hd)

omit hp in
/-- The right-endpoint test places every uncarried shift inside the
same uncarried range as the initial row. -/
theorem start_window (hf : ¬p ∣ frame A n (span A 1 e))
    (hc : n%p+(A*n)%p < p) : A*n+e+n%p ≤ p*(A*n/p+1) := by
  have h1 := Nat.div_add_mod n p
  have h2 := Nat.div_add_mod (A*n) p
  by_contra! h
  rw [Nat.mul_add,Nat.mul_one] at h
  exact no_cross hf (p*(A*n/p+1+n/p))
    (by rw [Nat.succ_mul,Nat.mul_add,Nat.mul_succ]; omega)
    (by rw [Nat.succ_mul,Nat.mul_add,Nat.mul_succ]; omega)
    (dvd_mul_right _ _)

/-- The uncarried order is exactly k+3 in every correction, from the
actual lower row and its actual prime support. -/
theorem regular_order (hA : 0 < A) (hn : 0 < n) (hk : 0 < k) (hb : orderScale k < p)
    (hs : (A+1)*n+e < p*p) (hh : p ≤ (A+1)*n)
    (hf : ¬p ∣ frame A n (span A 1 e)) (hc : n%p+(A*n)%p < p)
    (hr : p ∉ smallPrimes k (n/p) (A*n/p)) (a : ℤ) :
    (corrected k A e n a).den.factorization p = k+3 := by
  have hy := Nat.mul_pos hA hn
  have h2 : 2*n < p*p := (Nat.mul_le_mul_right _ (by omega : 2 ≤ A+1)).trans_lt (by omega)
  have h3 : 2 < p := (Nat.le_mul_of_pos_right 2 (by positivity : 0 < (k+1)*(k+2))).trans_lt hb
  have hb' : Good p (scale k) := by rw [← scale_eq]; exact Good.small (scale_positive _) hb
  have ht := start_unit hf
  have hmod := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp ht)
  have hdiv := Nat.div_add_mod (A*n) p
  have hle : n/p ≤ A*n/p := Nat.div_le_div_right (Nat.le_mul_of_pos_left n hA)
  have hℓ : 0 < A*n/p := by
    have hdiv' := Nat.div_add_mod n p
    rw [Nat.succ_mul] at hh
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hdiv
    rw [Nat.eq_zero_of_le_zero (hle.trans h),mul_zero] at hdiv'
    omega
  have hu : Good p (R k (A*n/p+1) (n/p)) := by
    apply good_outside (smaller_bounds hk (by omega) (by omega)).1.ne'
    intro hm
    apply hr
    rw [smallPrimes,ite_eq_right hℓ.ne']
    exact mem_union_right _ hm
  have hl := start_window hf hc
  rw [Nat.succ_mul] at hs
  have hg := base_order hy ht (by omega : A*n+n < p*p)
  rw [ite_eq_right (not_le.mpr hc)] at hg
  have hcap := central_cap h2
  have hz := correction_neutral hy (by omega : (base n (A*n)).factorization p < k+3) a
  apply good_exact (by omega)
  rw [corrected,row,mul_add]
  apply Agree.good _ hu
  simpa only [add_zero] using (no_carry_descent h3 hb' h2 (by omega) (by omega) hl).add hz

/-- In the carried case the shorter band length is the quotient plus one. -/
theorem carried_cut (hd : ¬p ∣ A*n) (hc : p ≤ n%p+(A*n)%p) :
    Cut p (A*n) (n+1) (A*n/p) (n/p+1) := by
  have hmod := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hd)
  have hn := Nat.div_add_mod n p
  have hy := Nat.div_add_mod (A*n) p
  have h1 := Nat.mod_lt n hp.out.pos
  have h2 := Nat.mod_lt (A*n) hp.out.pos
  constructor <;> first | omega | (simp only [Nat.mul_add,Nat.mul_one]; omega)

/-- A failure of the carried order gives the same prime test for all
integer corrections. In particular the witness set is independent of a. -/
theorem carried_missing (hA : 0 < A) (hn : 0 < n) (hk : 0 < k) (hb : orderScale k < p)
    (hs : (A+1)*n+e < p*p) (hf : ¬p ∣ frame A n (span A 1 e))
    (hc : p ≤ n%p+(A*n)%p) (hr : p ∉ smallPrimes k (n/p) (A*n/p)) (a : ℤ)
    (hbad : (corrected k A e n a).den.factorization p ≠
      k+(4+n.centralBinom.factorization p)) : Missing p k A e n := by
  let d := 4+n.centralBinom.factorization p
  have hy := Nat.mul_pos hA hn
  have ht := start_unit hf
  have h3 : 2 < p := (Nat.le_mul_of_pos_right 2 (by positivity : 0 < (k+1)*(k+2))).trans_lt hb
  have hupper := ((Nat.factorization_le_iff_dvd (corrected k A e n a).den_ne_zero
    (sharp_pos k _ n).ne').mpr (sharp_corrected hA hn (le_refl ((A+1)*n+e)) k a)) p
  have hd : ¬ p^(k+d) ∣ (corrected k A e n a).den := by
    rw [hp.out.pow_dvd_iff_le_factorization (corrected k A e n a).den_ne_zero]
    exact not_le.mpr (lt_of_le_of_ne (hupper.trans (sharp_cap hb hs n)) hbad)
  rw [Nat.succ_mul] at hs
  have hg := base_order hy ht (by omega : A*n+n < p*p)
  rw [ite_eq_left hc] at hg
  have hgrid : (base n (A*n)).factorization p = d := by unfold d; omega
  have hd' : p^d ∣ base n (A*n) :=
    (hp.out.pow_dvd_iff_le_factorization (base_pos n hy).ne').mpr hgrid.ge
  have hz := (lower_order hd).sub (correction_neutral hy
    (by omega : (base n (A*n)).factorization p < k+d) a)
  rw [corrected,mul_add,add_sub_cancel_right,sub_zero] at hz
  have hcut := carried_cut ht hc
  refine ⟨hp.out,h3,missing_scale h3 hd' hz,A*n/p,n/p+1,hcut,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=p)
    have := hcut.right
    omega
  · exact good_outside (band_pos (Nat.succ_pos _) _ _).ne'
      (fun h => hr (mem_union_left _ h))

/-- The finite set of actual failing prime tests for one row. The
selection depends only on the row and the order, never on a correction. -/
noncomputable def failed (k A e n : ℕ) : Finset ℕ := by
  classical
  exact ((A+1)*n).primesLE.filter fun p => Missing p k A e n

omit hp in
/-- Membership in the selected set is precisely a failed test in range. -/
theorem mem_failed : p ∈ failed k A e n ↔ p ≤ (A+1)*n ∧ Missing p k A e n := by
  classical
  rw [failed,mem_filter,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.prime⟩,h.2⟩⟩

/-- On every retained prime the center order is exact unless that prime
belongs to the explicit failing-test set. -/
theorem exact_retained (hA : 0 < A) (hn : 0 < n) (hk : 0 < k) (hb : orderScale k < p)
    (hs : (A+1)*n+e < p*p) (hf : ¬p ∣ frame A n (span A 1 e))
    (hr : p ∉ smallPrimes k (n/p) (A*n/p)) (a : ℤ) (hm : p ∉ failed k A e n) :
    (corrected k A e n a).den.factorization p = (center (k+3) (A+1) n).factorization p := by
  rcases le_or_gt p ((A+1)*n) with hh | hh
  · rw [center_on hA (by omega) hh k]
    split
    next hc =>
      by_contra hbad
      exact hm (mem_failed.mpr ⟨hh,carried_missing hA hn hk hb hs hf hc hr a hbad⟩)
    next hc => exact regular_order hA hn hk hb hs hh hf (not_le.mp hc) hr a
  have hn' : (A+1)*n+e < p := lt_of_not_ge (fun he => no_cross hf p hh.le he dvd_rfl)
  have hz := (coarse_cap hb hs).2 hn'
  have haux : ∀ x : ℕ, x ∣ coarse k ((A+1)*n+e) → x.factorization p = 0 := by
    intro x hx
    have hpos := coarse_pos k ((A+1)*n+e)
    exact Nat.eq_zero_of_le_zero ((((Nat.factorization_le_iff_dvd
      (Nat.pos_of_dvd_of_pos hx hpos).ne' hpos.ne').mpr hx) p).trans hz.le)
  have h2 := Nat.mul_le_mul_right n (by omega : 2 ≤ A+1)
  exact (haux _ ((sharp_corrected hA hn (le_refl _) k a).trans
    (sharp_coarse (by omega) k))).trans (haux _ (coarse_center hA (by omega) k)).symm

/-- A retained failing prime has absolute loss at most k+5 orders. -/
theorem retained_cap (hA : 0 < A) (hn : 0 < n) (hb : orderScale k < p)
    (hs : (A+1)*n+e < p*p) (a : ℤ) :
    gap (corrected k A e n a).den (center (k+3) (A+1) n) p ≤ (k:ℝ)+5 := by
  have h2 := Nat.mul_le_mul_right n (by omega : 2 ≤ A+1)
  refine (gap_le (coarse_pos k ((A+1)*n+e)) ((sharp_corrected hA hn (le_refl _) k a).trans
    (sharp_coarse (by omega) k)) (coarse_center hA (by omega) k) p).trans ?_
  exact_mod_cast (coarse_cap hb hs).1

end OddZeta.SingleRow

#lint+ docBlameThm

