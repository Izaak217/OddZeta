module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaJacobiResidue
public import OddZeta.V3.GammaWeightTelescoping



/-! # Recover the split Jacobi order from reduction and purity · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric

open GammaWeight
open scoped Classical
variable {N p m : ℕ} [NeZero N] [Fact p.Prime]

/-- The prime of the coefficients is indexed by the automorphism
acting on the Jacobi sum, with inverse on the prime. -/
def reduced (p m : ℕ) [Fact p.Prime] (j : Num N) (u : (ZMod N)ˣ) : ZMod p :=
  residue p (m*(u : ZMod N).val) (m*((u : ZMod N)*j.val).val)

/-- On a nonterminal label, reduction vanishes exactly for the Hodge
indicator one. The terminal Tate factor has to be supplied separately. -/
theorem reduced_zero (h : m*N = p-1) (j : Num N) (hj : j.val+1 < N)
    (u : (ZMod N)ˣ) :
    reduced p m j u = 0 ↔ b j u = 1 := by
  have ht := (Fact.out : p.Prime).one_lt
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro z; simp [z] at h; omega)
  let _ : Fact (1 < N) := ⟨by omega⟩
  have hu : 0 < (u : ZMod N).val :=
    Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr u.ne_zero)
  have ha : m*(u : ZMod N).val < p-1 := by
    rw [← h]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hm
  have hb : m*((u : ZMod N)*j.val).val < p-1 := by
    rw [← h]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hm
  have hn := mt (equality_iff j u).mp hj.ne
  rw [reduced,residue_zero_iff (Nat.mul_pos hm hu) ha hb,← h,← mul_add,
    Nat.mul_lt_mul_left hm,b]
  split <;> omega

/-- The product with the conjugate has order one. Together with
integrality and the residue calculation this determines the order
itself, without a valuation formula as an extra hypothesis. -/
theorem jacobi_order (h : m*N = p-1) (j : Num N) (hj : j.val+1 < N)
    (u : (ZMod N)ˣ) (q q' : ℤ) (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (hnorm : q + q' = 1) (hred : 0 < q ↔ reduced p m j u = 0) :
    q = b j u := by
  rw [reduced_zero h j hj u] at hred
  unfold b at *
  split at * <;> omega

end OddZeta.V3.GammaToric

#lint+ docBlameThm
