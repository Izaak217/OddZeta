module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowTransport
public import OddZeta.SingleRowVanish
/-! # OddZeta.SingleRowRedTransport · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Polynomial Kernel.Den

variable {p : ℕ} [hp : Fact p.Prime]

/-- Transfer a known residue across an agreement. -/
theorem red_of_agree {x y : ℚ} {z : ZMod p} (h : Agree p x y) (hr : Red p y z) :
    Red p x z := by
  obtain ⟨a,ha,hb⟩ := h
  rwa [← hb.unique hr]

/-- A rational transport equation with integral multipliers can be
iterated even without choosing residue representatives for the intermediate
states. -/
theorem red_transport {N D L : ℕ → (ZMod p)[X]} {x : ZMod p} {Y : ℕ → ℚ}
    {A B : ℕ → ℤ} {h : ℕ} (h0 : Red p (Y 0) 0)
    (hN : ∀ i, eval x (N i) = A i) (hD : ∀ i, eval x (D i) = B i)
    (hr : ∀ i < h, Red p (A i*Y (i+1) - B i*Y i) (eval x (L i))) :
    Red p (((∏ i ∈ range h, A i : ℤ):ℚ)*Y h) (eval x (transport N D L h)) := by
  induction h with
  | zero => simpa only [prod_range_zero,Int.cast_one,one_mul,transport,eval_zero] using h0
  | succ h ih =>
    have hu := (Red.int (B h)).mul (ih fun i hi => hr i (by omega))
    have hv := (hr h (by omega)).mul (Red.int (∏ i ∈ range h, A i))
    rw [transport,eval_add,eval_mul,eval_mul,eval_prod,hD,prod_range_succ,Int.cast_mul]
    simp only [hN,← Int.cast_prod]
    convert hu.add hv using 1
    ring

/-- A vanishing pair on natural rational-state scales forces the same
root equation as a pair of residue-field states. -/
theorem red_root {N D L : ℕ → (ZMod p)[X]} {x : ZMod p} {Y : ℕ → ℚ}
    {A B : ℕ → ℤ} {h : ℕ} (h0 : Agree p (Y 0) 0) (hh : Agree p (Y h) 0)
    (hN : ∀ i, eval x (N i) = A i) (hD : ∀ i, eval x (D i) = B i)
    (hr : ∀ i < h, Red p (A i*Y (i+1) - B i*Y i) (eval x (L i))) :
    (transport N D L h).IsRoot x := by
  have ht := red_transport (red_of_agree h0 Red.zero) hN hD hr
  have hu := (Red.int (∏ i ∈ range h, A i)).mul (red_of_agree hh Red.zero)
  rw [mul_zero] at hu
  exact ht.unique hu

end OddZeta.SingleRow

#lint+ docBlameThm

