module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowFixedOverlap
public import OddZeta.SingleRowReal
/-! # OddZeta.SingleRowFixedMass · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- The fixed-delay common weight on a real block, for an arbitrary
subset of the actual missing primes in each row. -/
theorem paired_weight {X H : ℝ} {A k e n m : ℕ} {P Q : Finset ℕ}
    (hA : 0<A) (hx : 2≤X) (hX : 1≤log X) (hH : H≤X)
    (hn : n ∈ realInterval X (2*X)) (hlt : n<m) (hd : (m:ℝ)-n≤H)
    (hp : P ⊆ failed k A e n) (hq : Q ⊆ failed k A e m) :
    mass (P ∩ Q) ≤ overlapConstant A e * entropy X H := by
  obtain ⟨h₁,h₂⟩ := mem_realInterval.mp hn
  have hn' : 2≤n := by exact_mod_cast hx.trans h₁
  have hh : 1≤((m-n:ℕ):ℝ) := by exact_mod_cast (show 1≤m-n by omega)
  have hw : ((m-n:ℕ):ℝ)≤H := by rw [Nat.cast_sub hlt.le]; exact hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (entropy_mono (zero_lt_one.trans_le hh) hw hH) (overlap_pos A (Nat.cast_nonneg e)).le)
  apply intersection_fixed (k:=k) hA hn' hX h₂.le hh (hw.trans hH)
  intro p h
  rw [Nat.add_sub_of_le hlt.le]
  obtain ⟨hp',hq'⟩ := mem_inter.mp h
  exact ⟨(mem_failed.mp (hp hp')).2,(mem_failed.mp (hq hq')).2⟩

/-- The squared-weight estimate of §5.6 with explicit constants.
Rows can be an arbitrary subset in a width H and each row can drop
an arbitrary subset of its failed primes. -/
theorem fixed_mass {X H : ℝ} {A k e : ℕ} {I : Finset ℕ} {M : ℕ → Finset ℕ}
    (hA : 0<A) (hx : 2≤X) (hX : 1≤log X) (hh : 0<H) (hH : H≤X)
    (hi : I ⊆ realInterval X (2*X))
    (hd : ∀ n ∈ I, ∀ m ∈ I, n<m → (m:ℝ)-n≤H)
    (hm : ∀ n ∈ I, M n ⊆ failed k A e n) :
    let W := ∑ n ∈ I, mass (M n)
    W^2 ≤ (log 4 * 4 * (A+1:ℕ)) * X *
      (W + (I.card:ℝ)^2 * (overlapConstant A e * entropy X H)) := by
  have hu := log_nonneg (show (1:ℝ)≤4 by norm_num)
  have hp := overlap_pos A (Nat.cast_nonneg e)
  have he : 0 ≤ entropy X H :=
    mul_nonneg hh.le (add_nonneg zero_le_one (log_nonneg ((one_le_div hh).mpr hH)))
  have hb : mass (2*(A+1)*⌈X⌉₊).primesLE ≤ log 4*4*(A+1:ℕ)*X := by
    refine (prime_budget (A+1) ⌈X⌉₊).trans ?_
    have hc : (⌈X⌉₊:ℝ) ≤ 2*X := by linarith [Nat.ceil_lt_add_one (by linarith : 0≤X)]
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0≤log 4*2*(A+1:ℕ))).trans_eq ?_
    ring
  have hs : ∀ n ∈ I, M n ⊆ (2*(A+1)*⌈X⌉₊).primesLE :=
    fun n h => (hm n h).trans (failed_subset (real_cover X (hi h)))
  refine (mass_square I _ M hs).trans (mul_le_mul hb
    (overlap_sum I M (mul_nonneg hp.le he) ?_)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg _) ((mass_nonneg _).trans hb))
  intro n hn m hm' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact paired_weight hA hx hX hH (hi hn) h (hd n hn m hm' h) (hm n hn) (hm m hm')
  · rw [inter_comm]
    exact paired_weight hA hx hX hH (hi hm') h (hd m hm' n hn h) (hm m hm') (hm n hn)

end OddZeta.SingleRow

#lint+ docBlameThm

