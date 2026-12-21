module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCubicEscape
public import OddZeta.V3.QuotientCubicMismatch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCubicFinite · v3.0.0

Finiteness at order three for arbitrary products of positive rational
damping factors. Only the total filter degree must be positive.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction.Cubic

open Polynomial Finset

open Filter

open Topology

variable {ι : Type*} [Fintype ι] {x : ι → ℚ} {r : ι → ℕ}

/-- At each fixed pair of phases, either an escaping origin or the two
extreme determinants would contradict an infinite family of selectors. -/
theorem finite_cell (D : Source ℂ) (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1)
    (hr : 0 < ∑ i, r i) {b : ℂ} (hb : b^2 = -1) (χ : Bool → ℂ) :
    Set.Finite {p : ℕ × ℕ | cell D 3 x r b χ p.1 p.2} := by
  classical
  let T := cell D 3 x r b χ
  have he (N h : ℕ → ℕ) (ht : ∀ n, T (N n) (h n)) :
      Tendsto N atTop atTop → Tendsto (fun n => (h n:ℂ)/N n) atTop (𝓝 0) → False :=
    origin_bound r hx hx' (by decide : 3 ≤ 3) (fun n => (ht n).1) hb
      (fun n => (ht n).2.1) (fun n => (ht n).2.2.1) (fun n => (ht n).2.2.2)
  obtain ⟨C,hC⟩ := slope_bound T (fun _ _ ht => ht.1) he
  apply finite_pairs T (fun _ _ ht => ht.1) he
  intro N h ht hh _hN
  have hp : ∀ n, 0 < h n := fun n => (ht n).1
  have hm (n : ℕ) : (N n : ℝ) / h n ∈ Set.Icc (0:ℝ) C := by
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by exact_mod_cast hp n : (0:ℝ) < h n)]
    exact_mod_cast hC _ _ (ht n)
  obtain ⟨y,hy,f,hf,htend⟩ := isCompact_Icc.tendsto_subseq hm
  have hy' : Tendsto (fun i => (N (f i) : ℂ)/h (f i)) atTop (𝓝 (y:ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp htend
  have hc : ∀ t, χ t ≠ 0 := fun t => by
    rw [← (ht 0).2.1 t]
    exact pow_ne_zero _ (point_ne D.sq t)
  have hχ := fun n => (ht (f n)).2.1
  have hstep := fun n => (ht (f n)).2.2.1
  have hs := fun n => (ht (f n)).2.2.2
  have hN' := Slow.param (N ∘ f) C (Nat.cast_nonneg _) (h := h ∘ f)
    (Eventually.of_forall fun i => by exact_mod_cast hC _ _ (ht (f i)))
  obtain ⟨ha,ha'⟩ := extreme_limits r hx hx' hc (root_ne hb) (fun n => hp (f n))
    (hh.comp hf.tendsto_atTop) hN' hy' hχ hstep hs
  exact mismatch _ hy.1 hr ha ha'

/-- All phases together still give just finitely many successes at the
short length. The source and filter parameters are fixed throughout. -/
theorem finite_selectors (D : Source ℂ) (hx : ∀ i, 0 < x i)
    (hx' : ∀ i, x i < 1) (hr : 0 < ∑ i, r i) :
    Set.Finite {p : ℕ × ℕ | Odd p.2 ∧
      Selects D 3 p.1 p.2 (product r (fun i => (x i : ℂ) ^ p.2))} := by
  let T := fun j : Fin 4 × Bool => {p : ℕ × ℕ |
    cell D 3 x r (point D.a j.2) (fun t => point D.a t ^ j.1.val) p.1 p.2}
  have hf : Set.Finite (⋃ j, T j) := Set.finite_iUnion fun j =>
    finite_cell D hx hx' hr (point_sq D.sq j.2) _
  apply hf.subset
  rintro ⟨N,h⟩ ⟨ho, he⟩
  obtain ⟨u, hu⟩ := odd_phase D.sq ho
  have hp : 0 < h := by obtain ⟨k, hk⟩ := ho; dsimp at hk; omega
  exact Set.mem_iUnion.mpr ⟨(⟨N % 4, Nat.mod_lt _ (by decide)⟩, u), hp,
    fun t => phase_four (point_sq D.sq t) N, hu, he⟩



end OddZeta.V3.Quotient.Obstruction.Cubic

#lint+ docBlameThm
