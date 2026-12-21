module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingSupport
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two successive order cutoffs · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Lerch.Damping


open Finset
open scoped Classical

variable {S : Finset ℕ} {N T A d e : ℕ}

/-- Weight only orders strictly above the first threshold. -/
def largePart (N m : ℕ) : ℕ := if N < m then m else 1

/-- The finite set of small orders costs a single constant. -/
theorem lcm_part (h : ∀ m ∈ S, 0 < m) (N : ℕ) :
    S.lcm id ≤ N.factorial * ∏ i ∈ S, largePart N i := by
  have hp (i : ℕ) (hi : i ∈ S) : 0 < largePart N i := by
    unfold largePart
    split_ifs
    · exact h i hi
    · exact Nat.one_pos
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (prod_pos hp))
  apply Finset.lcm_dvd
  intro m hm
  change m ∣ _
  rcases le_or_gt m N with hle|hlt
  · exact dvd_mul_of_dvd_left (Nat.dvd_factorial (h m hm) hle) _
  · have hv : largePart N m ∣ ∏ i ∈ S, largePart N i := dvd_prod_of_mem _ hm
    rw [largePart,ite_eq_left hlt] at hv
    exact dvd_mul_of_dvd_right hv _

/-- The first cutoff absorbs all other large orders. The second one absorbs
the constant contributed by the small orders. No dependence on support size. -/
theorem two_cutoffs {p : ℕ → ℕ} (h : ∀ m ∈ S, 0 < m) (he : 0 < e)
    (hp : ∀ m ∈ S, 0 < p m) (hv : (∏ m ∈ S, p m) ∣ e ^ d)
    (ha : e ≤ A * (S.lcm id)^2)
    (hN : ∀ m ∈ S, N < m → (m^2)^d ≤ p m)
    (hle : N ≤ T)
    (hT : ∀ m ∈ S, T < m → (A*N.factorial^2*m^2)^d < p m) :
    (∀ m ∈ S, m ≤ T) ∧ e ≤ A * T.factorial^2 := by
  have hm (m : ℕ) (hm : m ∈ S) : m ≤ T := by
    by_contra! ht
    let g := largePart N
    have hgm : g m = m := ite_eq_left (lt_of_le_of_lt hle ht)
    have hl (i : ℕ) (hi : i ∈ S.erase m) : (g i ^ 2) ^ d ≤ p i := by
      have hi' := (mem_erase.mp hi).2
      dsimp [g, largePart]
      split_ifs with hlt
      · exact hN i hi' hlt
      · simpa using (Nat.succ_le_of_lt (hp i hi'))
    have hb : e ≤ A*N.factorial^2*m^2 * ((∏ i ∈ S.erase m, g i)^2) := by
      refine ha.trans ((Nat.mul_le_mul_left A (Nat.pow_le_pow_left (lcm_part h N) _)).trans ?_)
      change A * (N.factorial * ∏ i ∈ S, g i)^2 ≤ _
      rw [← mul_prod_erase S g hm,hgm]
      exact le_of_eq (by ring)
    have hq : ((∏ i ∈ S.erase m, g i)^2)^d ≤ ∏ i ∈ S.erase m, p i := by
      rw [← prod_pow,← prod_pow]
      exact Finset.prod_le_prod hl
    have hq' : 0 < ∏ i ∈ S.erase m, p i := prod_pos fun i hi => hp i (mem_erase.mp hi).2
    have hfin := (Nat.le_of_dvd (pow_pos he _) hv).trans (Nat.pow_le_pow_left hb d)
    rw [← mul_prod_erase S p hm,mul_pow] at hfin
    exact (not_lt_of_ge hfin) (lt_of_le_of_lt (Nat.mul_le_mul_left _ hq)
      (Nat.mul_lt_mul_of_pos_right (hT m hm ht) hq'))
  refine ⟨hm, ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  exact Nat.le_of_dvd (Nat.factorial_pos _) (Finset.lcm_dvd fun i hi =>
    Nat.dvd_factorial (h i hi) (hm i hi))

end OddZeta.V3.Lerch.Damping

#lint+ docBlameThm
