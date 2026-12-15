module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowDiagScale
public import Mathlib.Data.Nat.Choose.Dvd
/-! # OddZeta.SingleRowDiagStep · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- Native uncorrected state on the double grid at the first positive
Taylor order. -/
noncomputable def diagY (p e j : ℕ) : ℚ := readScale p 1 j j * row 1 1 e j

/-- The two native summands after multiplication by the same denominator. -/
def diagTerm (e j t : ℕ) : ℕ :=
  diagWeight j (e+t) * coefficient 1 t j (j+e+t) * 4

variable {p j e t : ℕ} [hp : Fact p.Prime]

/-- A diagonal zero on the strictly carried side gives a zero state. -/
theorem diag_zero (h : 13<p) (hc : p < 2*j) (hu : j+e < p)
    (hz : (carrySum p j (j+e):ZMod p)=0) : Agree p (diagY p e j) 0 := by
  have hs : j+e+j < p*p := (show j+e+j<p*2 by omega).trans_le
    (Nat.mul_le_mul_left p (by omega))
  have hs' : 2*j<p*p := by omega
  have hg : Good p (seed 1 0 (0+1)) := by
    rw [seed_four]
    simpa only [Nat.cast_ofNat] using Good.small (by decide : 0<4) (by omega : 4<p)
  have ht := (carry_zero_iff (by omega : 1+2<p) (by omega : j<p) hu
    (by simp : j=p*0+j) (by simp : j+e=p*0+(j+e)) (by omega) hs' hs hg).mpr hz
  rw [carry_index hs',Nat.mod_eq_of_lt (by omega : j<p),ite_eq_left hc.le] at ht
  have hd : p^5 ∣ base j (1*j) := by
    rw [one_mul,base,pow_succ' p 4]
    have hv : p ∣ (j+j).choose j := hp.out.dvd_choose_add (by omega) (by omega) (by omega)
    exact mul_dvd_mul hv (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hv _) 4)
  have he := missing_scale (k:=1) (e:=e) (by omega : 2<p) hd
    (by simpa only [row,one_mul] using ht)
  simpa only [one_mul,diagY] using he

/-- A native start or order step cleared by the uniform diagonal factor. -/
theorem diag_term (h : 13<p) (hc : p < 2*j) (hu : j+e+1 < p)
    (he : e ≤ 1) (ht : t ≤ 1) :
    Agree p ((diagDen j:ℚ)*readScale p 1 j j*delta 1 1 e j t) (diagTerm e j t) := by
  have hs : Cut p (1*j+e+t) (j+1) 0 1 := by
    constructor <;> simp only [one_mul,mul_zero,mul_one,zero_add] <;> omega
  have hr := native_delta (k:=1) (by omega : 0<1*j+e+t) hs (by omega)
  rw [one_mul,seed_four] at hr
  have hv := (Agree.nat (diagWeight j (e+t))).mul hr
  rw [show j+e+t=j+(e+t) by omega,← mul_assoc,← mul_assoc,read_weight p 1 j (by omega)] at hv
  rw [diagTerm,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,add_assoc j e]
  simpa only [mul_assoc] using hv

/-- The diagonal recurrence over rational states with no denominator
inversion in the residue field. -/
theorem diag_step (h : 13<p) (hc : p < 2*j) (hu : j+e+1 < p) (he : e ≤ 1) :
    Agree p (-(diagNum j:ℚ)*diagY p e (j+1) - diagDen j*diagY p e j)
      (↑(diagTerm e j 0+diagTerm e j 1) : ℚ) := by
  have ht := (diag_term h hc hu he (by decide : 0≤1)).add
    (diag_term h hc hu he le_rfl)
  have hv := sum_delta 1 1 e j
  rw [sum_range_succ,sum_range_one] at hv
  rw [← mul_add,hv] at ht
  rw [diagY,diagY,← mul_assoc,read_ratio,← mul_assoc,
    ← mul_sub,Nat.cast_add]
  exact ht

end OddZeta.SingleRow

#lint+ docBlameThm

