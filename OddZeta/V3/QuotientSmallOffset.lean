module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientAmplify
public import OddZeta.V3.QuotientWeighted
public import OddZeta.V3.QuotientTranslate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientSmallOffset · v3.0.0

One sufficiently large integer supplies both the offset and the
amplification. The resulting effective weight is exactly rational.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology EulerWindow

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s : ℕ}

/-- One rational direction and a threshold independent of origin and step
for the amplified harmonic correction, at every order above one. -/
theorem amplified_offset (hs : 1 < s) (hr : ∀ i ∈ S, 0 < r i)
    (hx : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1) (d : ι → ℕ) (K : ℚ[X]) :
    let W := gridWeights S r d x
    let P := fun h => (W h).reverse
    let n := (∑ i ∈ S, r i * d i) + 1
    ∃ (q : ℚ) (L : ℕ), ∀ b ≥ L, ∀ h, Odd h →
      ¬ Bad s n (tapA P q b h) (tapB P q b h) (spacing b h) (scale b h)
        ((weight s (W h) K / ((L : ℚ) + 1) : ℚ) : ℝ) := by
  intro W P n
  let g (h : ℕ) := (weight s (W h) K : ℝ)
  have hg : Tendsto g atTop (𝓝 ((K.eval 1 * (ratio s)⁻¹ : ℚ) : ℝ)) := by
    simpa only [g, W, weight, Rat.cast_mul, one_mul] using
      (((constant_tap hx r d).mul_const ((K.eval 1 : ℚ) : ℝ)).mul_const
        (((ratio s)⁻¹ : ℚ) : ℝ))
  have hn : 0 < n := Nat.succ_pos _
  have hp : Taps P := taps_grid hx r d
  have hd (h : ℕ) : (P h).natDegree < n := by
    unfold P W n
    exact (reverse_natDegree_le _).trans_lt (by rw [grid_order hr]; exact Nat.lt_succ_self _)
  obtain ⟨q,hq,hrot⟩ := choose_axis hp hn hd (grid_unit hx r d)
  have hL (m : ℕ) : ∃ M : ℕ, ∀ t ≥ M, ∀ z ≥ M, ∀ h, Odd h →
      ¬ Bad s n (tapA P q m h) (tapB P q m h) (spacing z h) (scale z h)
        (g h / (t+1 : ℝ)) := by
    apply amplify hs hn (a := axisA q m) (b := axisB q m) _ _ (hp.left q m)
      (hp.right q m) hg
    · exact fun h hh => (hrot m h hh.pos).1
    · exact fun h hh => (hrot m h hh.pos).2
    · exact_mod_cast (axes_ne hq m).1
    exact_mod_cast (axes_ne hq m).2
  choose M hM using hL
  let L := (range 4).sup M
  refine ⟨q,L,?_⟩
  intro b hb h hh
  have hm : M (b%4) ≤ L := le_sup (f := M) (mem_range.mpr (Nat.mod_lt b (by decide)))
  have h₀ := hM (b%4) L hm b (hm.trans hb) h hh
  have h₁ : tapA P q b h = tapA P q (b%4) h := by
    funext i
    rw [tapA, tapA, (axes_mod q b _).1]
  have h₂ : tapB P q b h = tapB P q (b%4) h := by
    funext i
    rw [tapB, tapB, (axes_mod q b _).2]
  rw [h₁,h₂, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  exact h₀

/-- A fixed rational division rescales a visible signal and leaves its
membership in the generated field unchanged. -/
theorem visible_div {E : Subfield ℂ} {m : ℚ} (hm : m ≠ 0)
    {u v : ℕ → ℚ} {a : ℚ} (h : Visible E fun i => a * u i + m * v i) :
    Visible E fun i => (a / m) * u i + v i := by
  obtain ⟨z,hz,ht⟩ := h
  refine ⟨z / (m : ℂ), E.div_mem hz (SubfieldClass.ratCast_mem E m),
    (ht.div_const (m : ℂ)).congr' ?_⟩
  filter_upwards with i
  rw [← Rat.cast_div]
  congr 1
  field_simp

/-- Realization of every finite amplified observation by an unchanged K
and a single rational, proper numerator. -/
theorem amplified_samples (hs : 0 < s) (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (q c : ℚ) (L : ℕ) (K : ℚ[X]) :
    let H := grid S r d x
    let J := circle ℚ s
    let W := gridWeights S r d x
    let n := (∑ i ∈ S, r i * d i)+1
    ∃ U : ℚ[X], (H*U+J).natDegree < (J*H).natDegree ∧
      ∀ b h j M, b+j*h + (W h).natDegree*h ≤ M →
        window (W h) (corrected (J*H) K (H*U+J) s M) (b+j*h) h =
          (W h).eval 1 * (K.eval 1 * harmonic ℚ s M) +
          (c • sweep hs q (fun k => (W k).reverse) n (L+1+b) h j) (slots s M) := by
  intro H J W n
  obtain ⟨U, hu, hp⟩ := shift_form hs L (c • direction hs q)
  have hh : 0 < H.natDegree := by unfold H; rwa [grid_degree hr]
  refine ⟨U, numerator_bound (grid_monic hr d x).ne_zero hh hu, ?_⟩
  intro b h j M hm
  have he : H * U + J = H * U + J * 1 := by rw [mul_one]
  rw [filtered (circle_monic s) (grid_monic hr d x) (circle_zero s)
    (grid_nonzero hr hx d) hh he (grid_divides S r d x h) K s M (b+j*h) hm,
    window_forward, LinearMap.smul_apply, smul_eq_mul, sweep, LinearMap.sum_apply,
    add_right_inj, mul_sum,
    show (W h).natDegree+1 = n by unfold W n; rw [grid_order hr]]
  apply sum_congr rfl
  intro i _
  rw [hp, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    LinearMap.comp_apply, mul_left_comm,
    show L+1+(b+j*h+i*h) = L+1+b+(j+i)*h by ring]
  rfl


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
