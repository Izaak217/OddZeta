module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientSmallOffset
public import OddZeta.V3.QuotientUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientUniformAll · v3.0.0

Uniform rational recovery, including orders two and three. Amplification
is carried solely by the numerator while the original K remains fixed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

open Arch

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s : ℕ}

/-- Uniform recovery at every order s ≥ 2, using one amplified rational
leading direction and one fixed offset. -/
theorem uniform_upper_all (hs : 1 < s) (hr : ∀ i ∈ S, 0 < r i)
    (hx : ∀ i ∈ S, x i ≠ 0) (hd : 0 < ∑ i ∈ S, r i * d i)
    (hs1 : Separated S r x 1) (hk : ∀ i ∈ S, d i ≤ s)
    (hdisk : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1) (K : ℚ[X]) :
    let D := circle ℚ s * grid S r d x
    ∃ B : ℚ[X], B.natDegree < D.natDegree ∧ ∀ b h : ℕ, Odd h →
      Separated S r x h → (∀ i ∈ S, h.Coprime (r i)) →
      ∃ Y : ℕ → ℂ, Actual D K B s b h Y ∧
        Targets (generated Y (s + (∑ i ∈ S, r i * d i) + 2)) S r d x s := by
  intro D
  let H := grid S r d x
  let W := gridWeights S r d x
  let P := fun h => (W h).reverse
  let n := (∑ i ∈ S, r i * d i) + 1
  have hs' : 0 < s := by omega
  obtain ⟨q, L, hgood⟩ := amplified_offset hs hr hdisk d K
  let c : ℚ := L + 1
  have hc : c ≠ 0 := by unfold c; positivity
  obtain ⟨U, hu, he⟩ := amplified_samples hs' hr hx hd q c L K
  refine ⟨H*U+circle ℚ s, hu, ?_⟩
  intro b h hh hsep hcop
  obtain ⟨Y, ha⟩ := actual_exists hr hx hs1 hk hdisk hs K U b h
  refine ⟨Y, ha, ?_⟩
  let E := generated Y (s + (∑ i ∈ S, r i * d i) + 2)
  let μ := weight s (W h) K / c
  have hy (k : ℕ) (hk' : k < (s+1) + (W h).natDegree + 1) : Y k ∈ E := by
    unfold W at hk'
    rw [grid_order hr] at hk'
    exact sample_mem Y (by omega)
  have hv (j : ℕ) (hj : j < s+2) :
      Visible E fun M => signal hs' q μ P n (L+1+b) h j (slots s M) :=
    visible_div (a := weight s (W h) K) (u := fun i => slots s i (last hs'))
      (v := fun i => sweep hs' q P n (L+1+b) h j (slots s i)) hc
      (ha.linear_visible hs hy (show j ≤ s+1 by omega)
        (c • sweep hs' q P n (L+1+b) h j) (he b h j))
  obtain ⟨T, hT⟩ := Arch.decode hs' hh (hgood (L+1+b) (by omega) h hh)
  obtain ⟨hp,hc⟩ := resolve_all hs hs' T hT hv
  exact interior_targets hr hx hd hh.pos hsep hs1 hcop hk hdisk hs ha
    (fun j hj => sample_mem Y (by omega)) hp hc

/-- All shift grids at prime reciprocal powers, with their precise coprimality
condition on the step. The multiplier is chosen before b and h. -/
theorem uniform_shifts_all {S : Finset ℕ} {r d N : ℕ → ℕ}
    (hs : 1 < s) (hne : S.Nonempty) (hp : ∀ i ∈ S, Nat.Prime i)
    (hn : ∀ i ∈ S, 0 < N i) (hr : ∀ i ∈ S, 0 < r i)
    (hd : ∀ i ∈ S, 0 < d i) (hk : ∀ i ∈ S, d i ≤ s) (K : ℚ[X]) :
    let D := circle ℚ s * grid S r d (primePoint ℚ N)
    ∃ B : ℚ[X], B.natDegree < D.natDegree ∧ ∀ b h : ℕ, h.Coprime (2 * ∏ i ∈ S, r i) →
      ∃ Y : ℕ → ℂ, Actual D K B s b h Y ∧
        Targets (generated Y (s + (∑ i ∈ S, r i * d i) + 2)) S r d (primePoint ℚ N) s := by
  intro D
  have hdisk (i : ℕ) (hi : i ∈ S) : ‖(primePoint ℚ N i : ℂ)‖ < 1 := by
    simpa [primePoint] using prime_disk (hp i hi) (hn i hi)
  obtain ⟨B,hB,hrec⟩ := uniform_upper_all hs hr (prime_ne_zero hp N)
    (sum_pos (fun i hi => Nat.mul_pos (hr i hi) (hd i hi)) hne)
    (prime_separated hp hn hr (by decide : 0 < 1)) hk hdisk K
  refine ⟨B,hB,?_⟩
  intro b h hh
  obtain ⟨ho,hcop⟩ := (admissible_step S r h).mp hh
  exact hrec b h ho (prime_separated hp hn hr ho.pos) hcop

/-- All finite sets of positive rational points in the unit interval.
The generated subfield contains the usual unscaled polylogarithms. -/
theorem uniform_points_all {I : Finset ℚ} {d : ℚ → ℕ}
    (hs : 1 < s) (hne : I.Nonempty) (hx : ∀ x ∈ I, 0 < x)
    (hx' : ∀ x ∈ I, x < 1) (hd : ∀ x ∈ I, 0 < d x) (hk : ∀ x ∈ I, d x ≤ s)
    (K : ℚ[X]) :
    let D := circle ℚ s * grid I (fun _ => 1) d id
    ∃ B : ℚ[X], B.natDegree < D.natDegree ∧ ∀ b h : ℕ, Odd h →
      ∃ Y : ℕ → ℂ, Actual D K B s b h Y ∧
        CircleTargets (generated Y (s + (∑ x ∈ I, d x) + 2)) s ∧
        ∀ x ∈ I, ∀ j < d x, Lerch.li (x : ℂ) (s-j) ∈ generated Y (s + (∑ x ∈ I, d x) + 2) := by
  intro D
  have hdisk (x : ℚ) (hi : x ∈ I) : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_ratCast, abs_of_pos (by exact_mod_cast hx x hi : (0 : ℝ) < x)]
    exact_mod_cast hx' x hi
  obtain ⟨B,hB,hrec⟩ := uniform_upper_all (S := I) (x := id) (r := fun _ => 1) hs
    (fun _ _ => by decide) (fun i hi => (hx i hi).ne')
    (sum_pos (fun i hi => Nat.mul_pos (by decide : 0 < 1) (hd i hi)) hne)
    (points_separated hx (by decide : 0 < 1)) hk hdisk K
  refine ⟨B,hB,?_⟩
  intro b h hh
  obtain ⟨Y,hY,ht⟩ := hrec b h hh (points_separated hx hh.pos)
    (fun _ _ => Nat.coprime_one_right _)
  refine ⟨Y, hY, ?_⟩
  simpa only [one_mul] using ht.points


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
