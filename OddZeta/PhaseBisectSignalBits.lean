module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectLinear
public import OddZeta.PhaseBisectHeight
public import OddZeta.PhaseSignal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectSignalBits · v0.3.1

Linear bit lengths for the actual five rational coefficients, uniformly over all legal offsets.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

open Asym

namespace LinearBits

/-- The exact inverse-factor recurrence at every fixed derivative order has
linear bit lengths throughout the offset range. -/
theorem inverse_jet (i : ℕ) : LinearBits (fun _ e => invJet e i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simpa only [invJet] using constant (16/15)
    | succ i =>
      simp only [invJet]
      refine ((constant (16/15)).mul (offset.neg.pow (i+1))).add ?_
      let u := fun j (_ : ℕ) e =>
        ((i+1).choose (j+1):ℚ) * ((-1)^(j+1)/15) * invJet e (i-j)
      refine sum (range (i+1)) u ?_
      intro j _
      exact (constant (((i+1).choose (j+1):ℚ)*((-1)^(j+1)/15))).mul (ih (i-j) (by omega))

/-- Every fixed derivative order remains small after restoring the fourth power. -/
theorem value_jet (i : ℕ) : LinearBits (fun E e => valueJet (rationalCenter (4*E)) e i) := by
  let u := fun j E e => ((i.choose j:ℚ) * (4:ℕ).descFactorial j) *
    (invJet e (i-j) * rationalCenter (4*E)^(4-j))
  refine sum (range (i+1)) u ?_
  intro j _
  exact (constant ((i.choose j:ℚ)*(4:ℕ).descFactorial j)).mul ((inverse_jet (i-j)).mul (center.pow (4-j)))

/-- The exact integrated coefficient has a linear bit bound for each fixed moment. -/
theorem averaged (a : ℕ) (j : Fin 5) :
    LinearBits (fun E e => avg5 (rationalCenter (4*E)) e a j) := by
  simp only [avg5,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let u := fun i E e =>
    valueJet (rationalCenter (4*E)) e (i+a) / (i.factorial:ℚ) * moment5 i j
  refine sum (range 9) u ?_
  intro i _
  exact ((value_jet (i+a)).div_const i.factorial).mul (constant (moment5 i j))

/-- The non-leading coefficients combine two independently bounded averages. -/
theorem paired (i j : Fin 5) :
    LinearBits (fun E e =>
      (3/2*avg5 (rationalCenter (4*E)) e 0 i-avg5 (rationalCenter (4*E)) e 1 j)/720) :=
  (((constant (3/2)).mul (averaged 0 i)).sub (averaged 1 j)).div_const 720

end LinearBits

/-- All five actual rational coefficients have reduced denominators and
absolute numerators with linearly many bits in the block index. -/
theorem signal_bits :
    ∃ C : ℕ, ∀ E e : ℕ, e ≤ E → (signal E e).Bounded (C*(E+1)) := by
  obtain ⟨a,ha⟩ := ((LinearBits.constant (3/2)).mul (LinearBits.averaged 0 0)).div_const 720
  obtain ⟨b,hb⟩ := LinearBits.paired 1 0
  obtain ⟨c,hc⟩ := LinearBits.paired 2 1
  obtain ⟨d,hd⟩ := LinearBits.paired 3 2
  obtain ⟨j,hj⟩ := LinearBits.paired 4 3
  refine ⟨a+b+c+d+j,?_⟩
  intro E e he
  exact ⟨(ha E e he).mono (Nat.mul_le_mul_right _ (by omega)),
    (hb E e he).mono (Nat.mul_le_mul_right _ (by omega)),
    (hc E e he).mono (Nat.mul_le_mul_right _ (by omega)),
    (hd E e he).mono (Nat.mul_le_mul_right _ (by omega)),
    (hj E e he).mono (Nat.mul_le_mul_right _ (by omega))⟩

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
