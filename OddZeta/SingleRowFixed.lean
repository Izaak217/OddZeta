module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowTransport
public import OddZeta.SingleRowCarry
/-! # OddZeta.SingleRowFixed · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Polynomial Kernel.Den

variable {p a b h i r : ℕ}

/-- A positive digit has nonzero image in the residue ring. -/
theorem digit_ne (hl : 0 < a) (hu : a < p) : (a:ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff a p).not.mpr (Nat.not_dvd_of_pos_of_lt hl hu)

/-- A binomial on two base-p digits has nonzero image in the residue field. -/
theorem choose_ne [hp : Fact p.Prime] (hb : b < p) (hr : r ≤ b) :
    (b.choose r : ZMod p) ≠ 0 := by
  have hs : b-r+r < p*p := lt_of_lt_of_le (by omega : b-r+r<p) (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hp.out.one_le)
  have hg := binom_good hs (by
    rw [Nat.mod_eq_of_lt (by omega : b-r<p),Nat.mod_eq_of_lt (by omega : r<p)]
    omega)
  rw [Nat.sub_add_cancel hr] at hg
  obtain ⟨z,hz,hn⟩ := hg
  rw [← hz.unique (Red.nat _)]
  exact hn

/-- Reversed numerator in the fixed-b transport. -/
noncomputable def fixedN (p i : ℕ) : (ZMod p)[X] := (1+C (i:ZMod p)*X)^4

/-- Reversed denominator, indexed by the receiving step. -/
noncomputable def fixedD (p b i : ℕ) : (ZMod p)[X] := fixedN p (b+i)

/-- Reversed affine term in the fixed-b transport. -/
noncomputable def fixedL (p b i : ℕ) : (ZMod p)[X] := 2+C ((b+2*i:ℕ):ZMod p)*X

/-- Degree of the reversed cleared polynomial for h+1 consecutive steps. -/
theorem fixed_degree (p b h : ℕ) :
    (transport (fixedN p) (fixedD p b) (fixedL p b) (h+1)).natDegree ≤ 4*h+1 := by
  have hn : ∀ i, (fixedN p i).natDegree ≤ 4 := by
    intro i
    unfold fixedN
    refine natDegree_pow_le.trans ?_
    have h : (1 + C (i:ZMod p)*X).natDegree ≤ 1 := (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    omega
  refine transport_degree hn (fun i => hn (b+i)) ?_ h
  intro i
  unfold fixedL
  exact (natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le))

/-- Before reversal the leading coefficient in degree 4h−3 is 2h. -/
theorem fixed_constant (p b h : ℕ) :
    eval 0 (transport (fixedN p) (fixedD p b) (fixedL p b) h) = (2:ZMod p)*h := by
  induction h with
  | zero => simp [transport]
  | succ h ih =>
    rw [transport,eval_add,eval_mul,eval_mul,eval_prod,ih]
    simp [fixedD,fixedN,fixedL]
    ring

/-- The auxiliary fixed-b variable absorbs the binomial and one shifted
fourth power. Division at the boundary 0 uses the field value 0. -/
noncomputable def fixedY (p b a i : ℕ) [Fact p.Prime] : ZMod p :=
  let r := a+i+b-p
  (carrySum p b (a+i):ZMod p)*a^3 / ((b.choose r : ZMod p)*r)^4

/-- A single prefix increment in the fixed-b sum. -/
theorem fixed_increment (hr : p+r = a+i+b) :
    (carrySum p b (a+(i+1)):ZMod p) = carrySum p b (a+i) +
      (2*(r:ZMod p)-b)*(b.choose r:ZMod p)^4 := by
  rw [carrySum,carrySum,show a+(i+1)+b-p=r+1 by omega,
    show a+i+b-p=r by omega,sum_range_succ,carryTerm]
  push_cast
  rfl

end OddZeta.SingleRow

#lint+ docBlameThm

