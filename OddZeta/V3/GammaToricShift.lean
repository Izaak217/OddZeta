module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaToricWeight

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Separation after a common beta multiplier · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric


open Finset GammaWeight
open scoped Classical
variable {N : ℕ} [NeZero N] {I : Type}

omit [NeZero N] in
/-- One common power of the entire beta chain suffices for all terms.
The size is measured before passing to conjugates. -/
theorem common_shift [Finite I] (d : I → Num N → ℤ) :
    ∃ M : ℤ, 0 < M ∧ (∀ i j, 0 < M + d i j) ∧
      ∀ i u, |symbol (d i) u| < M := by
  obtain ⟨A,hA⟩ := (Set.finite_range
    (fun x : I × Num N => -(d x.1 x.2))).bddAbove
  obtain ⟨B,hB⟩ := (Set.finite_range
    (fun x : I × (ZMod N)ˣ => |symbol (d x.1) x.2|)).bddAbove
  refine ⟨max (max A B) 0 + 1, by omega, fun i j => ?_, fun i u => ?_⟩
  · have hf : -d i j ≤ A := hA ⟨(i,j),rfl⟩
    omega
  · have hf : |symbol (d i) u| ≤ B := hB ⟨(i,u),rfl⟩
    omega

/-- All monomials and all their conjugates separate at once. There
is no freeness assumption on the unshifted Galois orbits. -/
theorem synchronized (h : 2 ≤ N) (d : I → Num N → ℤ)
    (hi : Function.Injective (fun i => symbol (d i)))
    {M : ℤ} (hp : 0 < M) (hm : ∀ i u, |symbol (d i) u| < M) :
    Function.Injective (fun x : I × (ZMod N)ˣ =>
      fun v : (ZMod N)ˣ => symbol (fun j => M + d x.1 j) (x.2 * v)) := by
  rintro ⟨i,u⟩ ⟨k,w⟩ he
  dsimp only at he
  have he1 := congrFun he 1
  simp only [mul_one, shift h] at he1
  have hU := abs_lt.mp (hm i u)
  have hW := abs_lt.mp (hm k w)
  have hw : u = w := by
    have hv : (u : ZMod N).val = (w : ZMod N).val := by
      rcases lt_trichotomy (u : ZMod N).val (w : ZMod N).val with hh|hh|hh
      · have hx : ((u : ZMod N).val : ℤ) + 1 ≤ (w : ZMod N).val := by omega
        nlinarith [mul_le_mul_of_nonneg_left hx hp.le]
      · exact hh
      · have hx : ((w : ZMod N).val : ℤ) + 1 ≤ (u : ZMod N).val := by omega
        nlinarith [mul_le_mul_of_nonneg_left hx hp.le]
    exact Units.ext (ZMod.val_injective _ hv)
  subst w
  have hik : i = k := by
    apply hi
    funext v
    have hh := congrFun he (u⁻¹ * v)
    simp only [mul_inv_cancel_left,shift h,add_right_inj] at hh
    exact hh
  rw [hik]

end OddZeta.V3.GammaToric

#lint+ docBlameThm
