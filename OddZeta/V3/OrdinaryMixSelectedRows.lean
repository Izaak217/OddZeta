module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixMain
public import OddZeta.V3.OrdinaryMixSamples
public import OddZeta.SingleRowPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixSelectedRows · v3.0.0

On the same zero-delay row, reduce every ordinary fraction, control
every individual scaled error, and obtain the precise binary height.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Examples

open Asym.Ray
open scoped Classical

variable {ι : Type} [Fintype ι] {l : ι → Coordinate} {d : ℕ}
    {X ε : ℝ} {z : ℕ × (ι → ℤ)}

/-- Exactly the edges requiring reduction of ordinary fractions. -/
def graph (l : ι → Coordinate) : Finset (Option ι × Option ι) :=
  (univ.filter fun i => (l i).isRight).image fun i => (none,some i)

/-- The graph is loop-free. -/
theorem graph_ok (l : ι → Coordinate) : ∀ e ∈ graph l, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  simp

/-- All ordinary vertices are linked to the common index. -/
theorem ordinary_edge {i : ι} {x : ℝ} (hi : l i = .inr x) :
    (none,some i) ∈ graph l := by
  exact mem_image.mpr ⟨i,by simp [hi],rfl⟩

/-- The two main numerical statements of the selection step, with
the ordinary absolute errors also rescaled by the index. -/
structure Row (d : ℕ) (l : ι → Coordinate) (X ε : ℝ) (z : ℕ × (ι → ℤ)) : Prop where
  /-- All parts, signed corrections and simultaneous height tests. -/
  certificate : Certificate (graph l) ∅ l X 1 (fun _ => 1) ε z
  /-- Bounds for the individual scaled errors. -/
  scaled : ∀ i, let E := scale (l i) z.1 * |target (l i) - (corrected (l i) z.1 0 (z.2 i):ℝ)|
    X^(-(1/(d:ℝ))-ε) < E ∧ E ≤ X^(-(1/(d:ℝ))+ε)
  /-- Every ordinary fraction has denominator n and absolute error of
  order X to the power −1−1/d, up to subpowers. -/
  ordinary : ∀ i x, l i = .inr x →
    let r := corrected (l i) z.1 0 (z.2 i)
    r.den = z.1 ∧ X^(-(1/(d:ℝ))-ε-1)/2 < |x - (r:ℝ)| ∧
      |x - (r:ℝ)| ≤ X^(-(1/(d:ℝ))+ε-1)
  /-- Height of the corrected grid fraction at the binary coordinate. -/
  binary : ∀ i, l i = two →
    |Real.log (corrected (l i) z.1 0 (z.2 i)).den/z.1 - (14+4*Real.log 2)| < ε

/-- Power conversion for an empty prescribed set. -/
theorem power {x t : ℝ} (hx : 0 < x) (u : ℝ) :
    (1/x)^t * x^u = x^(-t+u) := by
  rw [Real.rpow_add hx,Real.rpow_neg hx.le,one_div,Real.inv_rpow hx.le]

/-- Extract the displayed individual rates from one certificate. -/
theorem row_of (hd : Fintype.card ι = d) (hx : 0 < X)
    (h : Certificate (graph l) ∅ l X 1 (fun _ => 1) ε z) :
    Row d l X ε z := by
  have hs : ∀ i, let E := scale (l i) z.1 * |target (l i) - (corrected (l i) z.1 0 (z.2 i):ℝ)|
      X^(-(1/(d:ℝ))-ε) < E ∧ E ≤ X^(-(1/(d:ℝ))+ε) := by
    intro i
    have hm : localMass 1 (fun _ : ι => 1) = 1 := by simp [localMass]
    simpa only [hm,hd,power hx,sub_eq_add_neg] using h.normalized i
  refine ⟨h,hs,?_,?_⟩
  · intro i x hi
    refine ⟨h.ordinary hi (.inl (ordinary_edge hi)),?_⟩
    have he := hs i
    dsimp only at he ⊢
    rw [hi,scale,target] at he
    rw [hi,Real.rpow_sub_one hx.ne',Real.rpow_sub_one hx.ne']
    constructor
    · rw [div_div,div_lt_iff₀ (by positivity)]
      exact he.1.trans_le (by
        rw [mul_comm X,mul_comm _ (2*X)]
        exact mul_le_mul_of_nonneg_right h.block.2.le (abs_nonneg _))
    · rw [le_div_iff₀ hx,mul_comm]
      exact (mul_le_mul_of_nonneg_right h.block.1 (abs_nonneg _)).trans he.2
  intro i hi
  have hg := (h.grid (i := i) (p := ⟨2,Nat.prime_two⟩) (k := ⟨4,by decide⟩) hi).2.2
  have hr : ((4+3:ℕ):ℝ)*2 + binRate 2 + SingleRow.overlapRate 2 =
      14+4*Real.log 2 := by
    rw [SingleRow.overlap_two,SingleRow.binRate_two]
    push_cast
    ring
  rw [← hr]
  simpa only [Nat.cast_ofNat] using hg

/-- The uncorrected spacing and the corrected denominator have
different exponential rates. This is the first one. -/
theorem spacing :
    Tendsto (fun n : ℕ => Real.log (scale two n)/n) atTop (𝓝 (10*Real.log 2)) := by
  rw [← SingleRow.grid_two]
  exact SingleRow.grid_limit (by decide : 0 < 1)

end Examples

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
