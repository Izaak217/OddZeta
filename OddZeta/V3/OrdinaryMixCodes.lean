module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixPrograms
public import OddZeta.V3.OrdinaryMixExamples
public import OddZeta.V3.OrdinaryMixEllipticOracle
public import OddZeta.V3.OrdinaryMixPiOracle
public import OddZeta.V3.OrdinaryMixSeriesSamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixCodes · v3.0.0

Self-contained programs for the two-, three-, four- and five-coordinate
examples. There is no enclosure hypothesis in their correctness proofs.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Examples

open Oracle

/-- Uniform binary instruction. -/
def binary : Code := .inl (⟨2,Nat.prime_two⟩,⟨4,by decide⟩)

/-- The two-entry program. -/
def code2 : Fin 2 → Code := ![.inr (series zetaTerm),binary]

/-- The three-entry program, with the ternary instruction prepended. -/
def code3 : Option (Fin 2) → Code
  | none => .inl (⟨3,Nat.prime_three⟩,⟨4,by decide⟩)
  | some i => code2 i

/-- The four-entry program in order K, B, Li and the binary grid. -/
def code4 : Option (Option (Fin 2)) → Code
  | none => .inr (Oracle.elliptic (1/3))
  | some none => .inr (series doubleTerm)
  | some (some i) => ![.inr (series liTerm),binary] i

/-- The five-entry program in the order π, Catalan, ζ(7), Φ, binary grid. -/
def code5 : Fin 5 → Code :=
  ![.inr Oracle.pi,.inr (series betaTerm),.inr (series zetaTerm),.inr (series phiTerm),binary]

/-- All rational brackets for the two-entry task. -/
theorem code2_valid : Valid pair code2 := by
  refine ⟨fun _ => series zetaTerm,?_,?_⟩
  · intro i x he
    fin_cases i
    · have hx : zetaReal 7 = x := Sum.inr.inj he
      rw [← hx]
      exact zeta_valid
    · cases he
  funext i
  fin_cases i <;> rfl

/-- All rational brackets for the three-entry task. -/
theorem code3_valid : Valid triple code3 := by
  obtain ⟨e,h,e'⟩ := code2_valid
  refine ⟨fun i => i.elim (series zetaTerm) e,?_,?_⟩
  · rintro (_|i) x he
    · cases he
    exact h i x he
  funext i
  rcases i with _|i
  · rfl
  exact congrFun e' i

/-- All rational brackets for the four-entry task, including K(1/3). -/
theorem code4_valid : Valid four code4 := by
  refine ⟨fun i => i.elim (Oracle.elliptic (1/3)) (fun j =>
    j.elim (series doubleTerm) (fun _ => series liTerm)),?_,?_⟩
  · rintro (_|(_|i)) x he
    · have hx : Legendre.Forms.K (1/3) = x := Sum.inr.inj he
      rw [← hx]
      exact third_valid
    · have hx : double = x := Sum.inr.inj he
      rw [← hx]
      exact double_valid
    fin_cases i
    · have hx : liThree = x := Sum.inr.inj he
      rw [← hx]
      exact li_valid
    · cases he
  funext i
  rcases i with _|(_|i)
  · rfl
  · rfl
  fin_cases i <;> rfl

/-- All rational brackets for the five-entry task. -/
theorem code5_valid : Valid five code5 := by
  refine ⟨![Oracle.pi,series betaTerm,series zetaTerm,series phiTerm,Oracle.pi],?_,?_⟩
  · intro i x he
    fin_cases i
    · have hx : Real.pi = x := Sum.inr.inj he
      rw [← hx]
      exact pi_valid
    · have hx : Character.catalan = x := Sum.inr.inj he
      rw [← hx]
      exact beta_valid
    · have hx : zetaReal 7 = x := Sum.inr.inj he
      rw [← hx]
      exact zeta_valid
    · have hx : phiSeven = x := Sum.inr.inj he
      rw [← hx]
      exact phi_valid
    · cases he
  funext i
  fin_cases i <;> rfl

end Examples

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
