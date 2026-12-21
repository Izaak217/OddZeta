module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientBlocks
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientBlockLimit · v3.0.0

Pointwise limit of a finite number of filtered rows. The harmonic
contribution may tend to zero only after normalizing the highest power.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

variable {s n m ε : ℕ} {v : Vector s ℝ} {u a b : ℝ} {A B : ℕ → ℝ}
variable {w : ℕ → Vector s ℝ} {t x y : ℕ → ℝ} {C D : ℕ → ℕ → ℝ}

/-- A single projected coefficient depends continuously on the data. -/
theorem part_limit (ha : Tendsto x atTop (𝓝 a)) (hb : Tendsto y atTop (𝓝 b))
    (hv : Tendsto w atTop (𝓝 v)) (p : Fin s) :
    Tendsto (fun i => part (x i) (y i) (w i) p) atTop (𝓝 (part a b v p)) :=
  (ha.mul (tendsto_pi_nhds.mp hv (0,p))).add (hb.mul (tendsto_pi_nhds.mp hv (1,p)))

/-- The translated coefficients converge even when the spacing collapses. -/
theorem translated_limit (ha : Tendsto x atTop (𝓝 a)) (hb : Tendsto y atTop (𝓝 b))
    (hv : Tendsto w atTop (𝓝 v)) (r : ℕ) :
    Tendsto (fun i => (taylor 1 (poly (x i) (y i) (w i))).coeff r) atTop
      (𝓝 ((taylor 1 (poly a b v)).coeff r)) := by
  simp only [poly, map_sum, finsetSum_coeff, taylor_monomial, coeff_C_mul]
  apply tendsto_finsetSum
  exact fun p _ => (part_limit ha hb hv p).mul_const _

/-- Limit of every direct row. -/
theorem block_limit (ha : ∀ i, Tendsto (fun j => C j i) atTop (𝓝 (A i)))
    (hb : ∀ i, Tendsto (fun j => D j i) atTop (𝓝 (B i)))
    (hv : Tendsto w atTop (𝓝 v)) (hu : Tendsto t atTop (𝓝 u)) (n j : ℕ) :
    Tendsto (fun l => block n (C l) (D l) (w l) (t l) j) atTop
      (𝓝 (block n A B v u j)) := by
  simp only [block, eval_poly]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro p _
  exact (part_limit (ha i) (hb i) hv p).mul
    (((hu.mul_const (((j+i : ℕ) : ℝ) - 1)).const_add 1).pow p.val)

/-- Limit of every scaled difference. -/
theorem jet_limit (ha : ∀ i, Tendsto (fun j => C j i) atTop (𝓝 (A i)))
    (hb : ∀ i, Tendsto (fun j => D j i) atTop (𝓝 (B i)))
    (hv : Tendsto w atTop (𝓝 v)) (hu : Tendsto t atTop (𝓝 u)) (n ε k : ℕ) :
    Tendsto (fun l => jet n (C l) (D l) (w l) (t l) ε k) atTop
      (𝓝 (jet n A B v u ε k)) := by
  simp only [jet, divided]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro r _
  exact ((translated_limit (ha i) (hb i) hv r).mul (hu.pow (r-k))).mul_const _

/-- The direct rows vanish to the required order against inverse spacing.
This is precisely the estimate needed to control coalescing nodes. -/
def Small (n m ε : ℕ) (C D : ℕ → ℕ → ℝ) (w : ℕ → Vector s ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ j < m, ∀ k < m, Tendsto (fun l =>
    block n (C l) (D l) (w l) (t l) (2*j+ε) / t l ^ k) atTop (𝓝 0)

/-- All hypotheses on limits are read as ordinary real convergence.
Only zero spacing permits nontrivial taps in the limiting filter. -/
theorem Small.hits (hr : Small n m ε C D w t) (hs : 0 < s) (hm : m ≤ s)
    (ha : ∀ i, Tendsto (fun j => C j i) atTop (𝓝 (A i)))
    (hb : ∀ i, Tendsto (fun j => D j i) atTop (𝓝 (B i)))
    (hv : Tendsto w atTop (𝓝 v)) (hu : Tendsto t atTop (𝓝 u)) (ht : ∀ j, t j ≠ 0)
    (hc : 0 < u → ∀ i, i ≠ 0 → A i = 0 ∧ B i = 0) :
    Hits (poly (∑ i ∈ range n, A i) (∑ i ∈ range n, B i) v) m ε u := by
  constructor
  · intro hz k hk
    have hj := jet_limit ha hb hv hu n ε k
    rw [hz, jet_zero _ _ _ _ _ (hk.trans_le hm)] at hj
    apply tendsto_nhds_unique hj
    simp_rw [jet_eq hs (ht _) _ _ _ _ _ _]
    have hrow (j : ℕ) (hj : j ∈ range (k+1)) :=
      (hr j (by have := mem_range.mp hj; omega) k hk).const_mul (diff k j)
    simpa only [mul_zero, sum_const_zero] using
      (tendsto_finsetSum (range (k+1)) hrow)
  intro hpos j hj
  rw [← block_single (hc hpos)]
  apply tendsto_nhds_unique (block_limit ha hb hv hu n _)
  simpa only [pow_zero, div_one] using hr j hj 0 (by omega)


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
