module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientUniformity
public import OddZeta.V3.QuotientRotated
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientOffset · v3.0.0

The actual rational grid filters meet all hypotheses of the offset
argument. In particular the construction needs no auxiliary prime.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ}
variable {s n : ℕ} {g : ℕ → ℝ} {c : ℝ}

/-- Evaluation of the grid filter on the unit circle cannot vanish. -/
theorem grid_unit (hx : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1) (r d : ι → ℕ) (h : ℕ) (hh : 0 < h) :
    (((gridWeights S r d x h).reverse).map (Rat.castHom ℂ)).eval (Complex.I ^ h) ≠ 0 := by
  rw [grid_forward, Polynomial.map_prod, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i hi
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, map_X, eval_pow, eval_sub, eval_one,
    eval_mul, eval_C, eval_pow, eval_X, Rat.coe_castHom, Rat.cast_pow]
  apply pow_ne_zero
  apply sub_ne_zero.mpr
  intro he
  have ht := congrArg norm he
  rw [norm_one, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_I,
    one_pow, one_pow, mul_one] at ht
  exact (pow_lt_one₀ (norm_nonneg _) (hx i hi) hh.ne').ne ht.symm

/-- One common offset for a rational forward filter family, with its full
harmonic scale and an origin of any residue class. -/
theorem offset_filter {P : ℕ → ℚ[X]} (hs : 4 ≤ s) (hn : 0 < n) (hp : Taps P)
    (hd : ∀ h, (P h).natDegree < n)
    (hc : ∀ h, 0 < h → ((P h).map (Rat.castHom ℂ)).eval (Complex.I ^ h) ≠ 0)
    (hg : Tendsto g atTop (𝓝 c)) :
    ∃ (q : ℚ) (L : ℕ), ∀ b ≥ L, ∀ h, Odd h →
      ¬ Bad s n (tapA P q b h) (tapB P q b h) (spacing b h) (scale b h) (g h) := by
  obtain ⟨q, hq, hrot⟩ := choose_axis hp hn hd hc
  have hL (m : ℕ) : ∃ M, ∀ z ≥ M, ∀ h, Odd h →
      ¬ Bad s n (tapA P q m h) (tapB P q m h) (spacing z h) (scale z h) (g h) := by
    apply offset hs hn (a := axisA q m) (b := axisB q m) _ _ (hp.left q m)
      (hp.right q m) hg
    · exact fun h hh => (hrot m h hh.pos).1
    · exact fun h hh => (hrot m h hh.pos).2
    · exact_mod_cast (axes_ne hq m).1
    exact_mod_cast (axes_ne hq m).2
  choose M hM using hL
  refine ⟨q, (range 4).sup M, ?_⟩
  intro b hb h hh
  have h₀ := hM (b%4) b ((le_sup (f := M)
    (mem_range.mpr (Nat.mod_lt b (by decide : 0 < 4)))).trans hb) h hh
  have h₁ : tapA P q b h = tapA P q (b%4) h := by
    funext i
    rw [tapA, tapA, (axes_mod q b _).1]
  have h₂ : tapB P q b h = tapB P q (b%4) h := by
    funext i
    rw [tapB, tapB, (axes_mod q b _).2]
  rwa [h₁,h₂]

/-- Uniform offset for all admissible shift grids or rational points.
The bound holds at every odd step, prior to imposing interior readout. -/
theorem grid_offset (hs : 4 ≤ s) (hr : ∀ i ∈ S, 0 < r i)
    (hx : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1) (d : ι → ℕ) (hg : Tendsto g atTop (𝓝 c)) :
    let P := fun h => (gridWeights S r d x h).reverse
    let n := (∑ i ∈ S, r i * d i) + 1
    ∃ (q : ℚ) (L : ℕ), ∀ b ≥ L, ∀ h, Odd h →
      ¬ Bad s n (tapA P q b h) (tapB P q b h) (spacing b h) (scale b h) (g h) := by
  apply offset_filter hs (Nat.succ_pos _) (taps_grid hx r d) _ (grid_unit hx r d) hg
  intro h
  exact (reverse_natDegree_le _).trans_lt (by rw [grid_order hr]; exact Nat.lt_succ_self _)


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
