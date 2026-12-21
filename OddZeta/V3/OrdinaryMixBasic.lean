module

import Batteries.Tactic.Lint
public import OddZeta.RaysFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixBasic · v3.0.0

Signed polynomial grids and arbitrary real curve-period slopes.
Only the grid case receives a transcendental jet.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray

/-- A grid records its prime B and positive k=s−3.
An ordinary coordinate records its actual real coefficient. -/
abbrev Coordinate := (Nat.Primes × {k : ℕ // 0 < k}) ⊕ ℝ

/-- Actual phase with an arbitrary integral delay. The ordinary
coordinate ignores its delay. -/
def phase : Coordinate → ℕ → ℕ → ℝ
  | .inl (p,k) => ray k.val (p.val-1)
  | .inr x => fun n _ => (n:ℝ)*x

/-- Leading coefficient in either case. -/
def alpha : Coordinate → ℝ
  | .inl (p,k) => slope (p.val-1) k.val
  | .inr x => x

/-- Constant term of the initial phase. -/
def beta : Coordinate → ℝ
  | .inl (p,k) => lambda (p.val-1) 0 k.val
  | .inr _ => 0

/-- Inverse-linear term of the initial phase. -/
def gamma : Coordinate → ℝ
  | .inl (p,k) => rho (p.val-1) 0 k.val
  | .inr _ => 0

variable {ι : Type}

/-- A collection of signed grid phases and ordinary phases. -/
def values (l : ι → Coordinate) (n : ℕ) (i : ι) := phase (l i) n

/-- Only the ordinary coordinates require separate field membership. -/
def Periods (l : ι → Coordinate) : Prop :=
  ∀ i x, l i = .inr x → (x:ℂ) ∈ curvePeriodField

/-- Precisely the initial rational independence condition, with a
separate entry for the constant one. -/
def InitialLI (l : ι → Coordinate) : Prop :=
  LinearIndependent ℚ (fun j : Option ι => j.elim 1 (fun i => alpha (l i)))

variable {l : ι → Coordinate}

/-- All slopes lie in the prescribed field. -/
theorem Periods.mem (h : Periods l) (i : ι) : (alpha (l i):ℂ) ∈ curvePeriodField := by
  rcases he : l i with ⟨p,k⟩|x
  · exact slope_mem (prev_pos p) k.val
  exact h i x he

/-- Each slope is nonzero. -/
theorem InitialLI.ne_zero (h : InitialLI l) (i : ι) : alpha (l i) ≠ 0 := by
  unfold InitialLI at h
  exact h.ne_zero (some i)

/-- The expansion supplied to the counting argument requires no
transcendence hypothesis on an ordinary coefficient. -/
theorem initial_expansion (a : Coordinate) :
    Expansion (fun n => phase a n 0) (alpha a) (beta a) (gamma a) := by
  rcases a with ⟨p,k⟩|x
  · exact (initial_phase (prev_pos p) k.property).expansion
  apply Approx.Expansion.of_err
  apply (Err.zero 2).eq
  intro n _
  simp [phase,alpha,beta,gamma,mul_comm]

/-- Nonzero nearest integers on all sufficiently late initial rows,
including for negative coefficients. -/
theorem InitialLI.round_ne (h : InitialLI l) (i : ι) :
    ∀ᶠ n : ℕ in atTop, round (values l n i 0) ≠ 0 := by
  filter_upwards [(initial_expansion (l i)).slope.eventually_ne (h.ne_zero i)] with n he
  intro hz
  exact he (by simp [values] at hz; simp [hz])

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
