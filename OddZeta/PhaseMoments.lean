module

import Batteries.Tactic.Lint
public import OddZeta.SingleRowPhase
public import OddZeta.SearchData
public import OddZeta.RaysMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseMoments · v0.3.1

A uniform cubic reciprocal expansion of the restored expectations.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray SingleRow
open scoped Topology


variable {A B : ℕ}

/-- Any fixed delay is eventually in each nonconstant polynomial window. -/
theorem fixed {f : ℕ → ℕ → ℝ} {d : ℕ}
    (h : WindowErr A B d f) (hB : 0 < B) (e : ℕ) :
    Err d (fun n => f n e) := by
  obtain ⟨K,b,hk⟩ := h.bound
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^B) atTop atTop :=
    (tendsto_pow_atTop hB.ne').comp tendsto_natCast_atTop_atTop
  apply Asymptotics.IsBigO.of_bound (K*(1+(e:ℝ))^b)
  filter_upwards [hk,ht.eventually (eventually_ge_atTop (multiplier A e))] with n hn he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
    (pow_nonneg (show 0 ≤ eps n by unfold eps; positivity) d)]
  exact hn e he

/-- Four terms of a restored moment expansion, with an error uniform in the delay. -/
def Developed (A B : ℕ) (x : ℕ → ℕ → ℝ) : Prop :=
  ∃ a b c d : ℕ → ℝ, WindowErr A B 4 (fun n e => x n e -
    (a e + b e * eps n + c e * eps n^2 + d e * eps n^3))

/-- Summation over the finitely many Taylor coefficients. -/
theorem developed_sum {ι : Type} (s : Finset ι) (x : ι → ℕ → ℕ → ℝ)
    (h : ∀ i, Developed A B (x i)) : Developed A B (fun n e => ∑ i ∈ s, x i n e) := by
  unfold Developed at h
  choose a b c d hh using h
  refine ⟨fun e => ∑ i ∈ s, a i e,fun e => ∑ i ∈ s, b i e,
    fun e => ∑ i ∈ s, c i e,fun e => ∑ i ∈ s, d i e,?_⟩
  apply (WindowErr.sum s _ (fun i _ => hh i)).eq
  intro n hn e
  simp only [sum_sub_distrib,sum_add_distrib,Finset.sum_mul]

/-- Integrate the Taylor polynomial with enough extra moments to absorb the delay. -/
theorem developed_expect {w : ℕ → ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (M : Law A w) (H : Regular A f) (B : ℕ) :
    Developed A B (fun n e => multiplier A e * expect w n (f e)) := by
  obtain ⟨T,hT,h⟩ := M.averaged H (3+B)
  let s := range (2*(3+B)+2)
  let x := fun (i n e : ℕ) => multiplier A e * coefficient A f e i * centered A w n i
  have hc (i : ℕ) : Developed A B (x i) := by
    obtain ⟨a,b,c,d,ha⟩ := moment_fourth M i
    let p := fun e => multiplier A e * coefficient A f e i
    refine ⟨fun e => p e * a, fun e => p e * b, fun e => p e * c, fun e => p e * d,?_⟩
    apply (WindowErr.coeff ha H i).eq
    intro n hn e
    unfold x p
    ring
  obtain ⟨a,b,c,d,hh⟩ := developed_sum s x hc
  have hu : Err (4+B) T := by convert hT using 1; omega
  have ho : WindowErr A B 4 (fun n e => multiplier A e *
      (expect w n (f e) - ∑ i ∈ s, coefficient A f e i * centered A w n i)) :=
    WindowErr.restore hu h
  refine ⟨a,b,c,d,(ho.plus hh).eq ?_⟩
  intro n hn e
  simp only [x,mul_sub,Finset.mul_sum,← mul_assoc]
  ring

end OddZeta.Search.Phase
end

#lint+ docBlameThm
