module

import Batteries.Tactic.Lint
public import OddZeta.PhaseAmplitude
public import OddZeta.PhaseBisect
public import OddZeta.PhaseEnumeration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseWork · v0.3.1

Uniform budgets for the dyadic rational search.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Asym Bisect
open scoped Topology


/-- Counted quantities are continued-fraction updates, labels, pieces of the
sign partition, bisection probes and a budget for elementary score samples. -/
def work (j : ℕ) : ℕ :=
  let g := signal (j+1)
  let X := 2^j
  Bisect.total g (j+1) (fun f => (run X (Nat.clog 2 X) (start f.α)).2) +
  Bisect.total g (j+1) (fun f => (f.labels (f.fast X).q).length) +
  Bisect.total g (j+1) (fun f => (f.fast X).tiles.length) +
  Bisect.total g (j+1) (fun f => f.allProbes X) +
  Bisect.total g (j+1) (fun f => f.allSamples X)

/-- An explicit polynomial in the number of dyadic levels. -/
def allowance (K b d : ℕ) : ℕ :=
  let u := 7+6*(K*(d+2)^b)
  (d+2)*(2*d)+(d+2)*u+(d+2)*(u*512)+(d+2)*(u*(511*(d+2)))+
    (d+2)*(u*(6912*(d+2)+512))

private theorem allowance_mono (K b : ℕ) : Monotone (allowance K b) := by
  intro j d hj
  unfold allowance
  dsimp only
  gcongr

set_option maxHeartbeats 600000 in
private theorem level_cost :
    ∃ K b : ℕ, ∀ᶠ j : ℕ in atTop, work j ≤ allowance K b j := by
  obtain ⟨K,b,h⟩ := amplitude
  refine ⟨K,b,?_⟩
  filter_upwards [tendsto_add_atTop_nat 1 |>.eventually h] with j hj
  let X : ℕ := 2^j
  let u : ℕ := 7+6*(K*(j+2)^b)
  have hb : Nat.clog 2 (2*X+1) ≤ j+2 := by
    rw [Nat.clog_le_iff_le_pow (by decide),pow_add]
    have hx : 0 < 2^j := by positivity
    unfold X
    omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := block_costs (signal (j+1)) (j+1) X
    (B:=((K*(j+2)^b:ℕ):ℚ)) (fun e he => (hj e he).2.2)
  have ht : work j ≤ (j+2)*(2*Nat.clog 2 X)+(j+2)*u+(j+2)*(u*512)+
      (j+2)*(u*(511*Nat.clog 2 (2*X+1)))+
      (j+2)*(u*(6912*Nat.clog 2 (2*X+1)+512)) := by
    unfold work
    dsimp only
    unfold u
    exact_mod_cast add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅
  refine ht.trans ?_
  have hx : Nat.clog 2 X = j := Nat.clog_pow 2 j (by decide)
  rw [hx]
  unfold allowance u
  dsimp only
  gcongr

/-- Polynomially many counted operations for all the blocks actually visited.
This bound does not assign a unit price to unbounded integer operations. -/
theorem range_cost : ∃ K b L : ℕ, ∀ Y : ℕ,
    (∑ j ∈ range (E Y), work j) ≤ E Y * (L + allowance K b (E Y)) := by
  obtain ⟨K,b,h⟩ := level_cost
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨K,b,∑ i ∈ range N, work i,fun Y => ?_⟩
  refine (sum_le_sum (g:=fun _ => (∑ i ∈ range N, work i) + allowance K b (E Y)) ?_).trans_eq
    (by rw [sum_const,card_range,smul_eq_mul])
  intro j hj
  by_cases hn : N ≤ j
  · exact ((hN j hn).trans (allowance_mono K b (mem_range.mp hj).le)).trans
      (Nat.le_add_left _ _)
  · exact (single_le_sum (f:=work) (fun _ _ => Nat.zero_le _) (mem_range.mpr
      (lt_of_not_ge hn))).trans (Nat.le_add_right _ _)

end OddZeta.Search.Phase
end

#lint+ docBlameThm
