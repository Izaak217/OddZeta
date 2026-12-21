module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientJetShift
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientJetMoving · v3.0.0

Shift windows §4.1. The normalized Hermite polynomial is an explicit
finite sum of powers in N and h with coefficients in the original
field. There is no residual dependence on inverse powers of h.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

open Minor Filter

variable {h N : ℕ → ℕ}

/-- Admissible rational sequences are closed under powers. -/
theorem Slow.pow {f : ℕ → ℚ} (hf : Slow h f) (j : ℕ) : Slow h (fun n => f n ^ j) := by
  induction j with
  | zero => simpa using Slow.const (h := h) 1
  | succ j ih => simpa only [pow_succ] using ih.mul hf

/-- Reassembling finitely many moving coordinates gives a moving vector. -/
theorem Moving.pi {V ι : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι]
    {f : ℕ → ι → V} (hf : ∀ i, Moving h (fun n => f n i)) : Moving h f := by
  classical
  have he : f = fun n => ∑ i, (LinearMap.single ℚ (fun _ : ι => V) i) (f n i) := by
    funext n j
    simp [Finset.sum_apply, LinearMap.single_apply, Pi.single_apply]
  rw [he]
  exact Moving.sum univ _ (fun i _ => (hf i).map _)

variable [CharZero F] {a b : F} {m : ℕ}

/-- Scaled jet data at the two nodes, with fixed phases χ. -/
def data (a : F) (χ : Bool → F) (m h N : ℕ) (A : F[X]) : Bool × Fin m → F :=
  fun i => (h : F) ^ (m - 1 - i.2.val) * (χ i.1)⁻¹ *
    shiftedJet (point a i.1) N i.2.val A

/-- The polynomial obtained by undoing the step and clearing h^(m−1). -/
def liftData (a : F) (hb : b ^ 2 = -1) (χ : Bool → F) (m h N : ℕ) (A : F[X]) : F[X] :=
  interpolate hb m (data a χ m h N A)

/-- The normalized Hermite polynomial has polynomial dependence on h and N. -/
theorem liftData_moving (hN : Slow h (fun n => (N n : ℚ))) (a : F) (hb : b ^ 2 = -1)
    (χ : Bool → F) (m : ℕ) (A : F[X]) :
    Moving h (fun n => liftData a hb χ m (h n) (N n) A) := by
  unfold liftData
  apply Moving.map (L := (interpolate hb m).restrictScalars ℚ)
  apply Moving.pi
  intro i
  simp only [data, shiftedJet_sum, mul_sum]
  have hterm : ∀ k : ℕ, Slow h (fun n =>
      (h n : ℚ) ^ (m - 1 - i.2.val) * ((k : ℚ) - N n) ^ i.2.val) := by
    intro k
    have hd := (Slow.const (h := h) k).add ((Slow.const (-1)).mul hN)
    simp only [neg_one_mul, ← sub_eq_add_neg] at hd
    exact ((Slow.step h).pow _).mul (hd.pow _)
  have hv := Moving.sum (range (A.natDegree + 1))
    (fun k n => ((h n : ℚ) ^ (m - 1 - i.2.val) * ((k : ℚ) - N n) ^ i.2.val) •
      ((χ i.1)⁻¹ * (A.coeff k * point a i.1 ^ k))) (h := h)
    (fun k _ => Moving.term (hterm k) _)
  convert hv using 1
  funext n
  apply sum_congr rfl
  intro k _
  rw [Rat.smul_def]
  push_cast
  ring

/-- Each scaled coordinate is recovered exactly. -/
theorem jet_liftData (a : F) (hb : b ^ 2 = -1) (χ : Bool → F)
    (m h N : ℕ) (A : F[X]) (t : Bool) (j : ℕ) (hj : j < m) :
    jet (point b t) j (liftData a hb χ m h N A) =
      (h : F) ^ (m - 1 - j) * (χ t)⁻¹ * shiftedJet (point a t) N j A :=
  congrFun (jets_interpolate hb m (data a χ m h N A)) (t, ⟨j, hj⟩)

/-- At the nodes the lift reduces to the original value times a known scalar. -/
theorem liftData_eval (a : F) (hb : b ^ 2 = -1) (χ : Bool → F)
    (hm : 0 < m) (h N : ℕ) (A : F[X]) (t : Bool) :
    (liftData a hb χ m h N A).eval (point b t) =
      (h : F) ^ (m - 1) * (χ t)⁻¹ * A.eval (point a t) := by
  rw [← jet_zero, jet_liftData _ _ _ _ _ _ _ _ _ hm, shiftedJet_zero, Nat.sub_zero]

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
