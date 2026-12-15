module

import Batteries.Tactic.Lint
public import OddZeta.RaysExtrema
public import OddZeta.RaysHeights
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysOpening · v0.3.1

The opening two-coordinate assertion, including coprimality and unrestricted starts.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness Kernel PrimeLogs FreeStarts Real

variable {T : RowTheory Gamma ℚ_[2]}

/-- The opening pair requires the ordinary rational approximation to
have coprime numerator and denominator. -/
def openingGraph : Finset (Option (Fin 2) × Option (Fin 2)) := {(none,some 0)}

/-- The coprimality edge never joins a coordinate to itself. -/
theorem opening_simple : ∀ e ∈ openingGraph, e.1 ≠ e.2 := by
  simp [openingGraph]

/-- The only requested edge has the meaning printed in the introduction. -/
theorem opening_coprime {n : ℕ} {m : Fin 2 → ℕ} :
    coprimeOn openingGraph n m ↔ n.Coprime (m 0) := by
  simp [coprimeOn,openingGraph]

/-- The unit prescriptions satisfy the edge condition and the mass bound
at every row, with delta equal to one. -/
theorem opening_units (X : ℕ) :
    coprimeOn openingGraph 1 (fun _ => 1) ∧
      localMass 1 (fun _ : Fin 2 => 1) ≤ (X:ℝ)^(1-(1:ℝ)) := by
  simp [opening_coprime,localMass]

/-- The common radius in dimension two is precisely the paper's power. -/
theorem opening_power {X : ℕ} (hX : 0 < X) (a : ℝ) :
    (localMass 1 (fun _ : Fin 2 => 1) / X)^(1/(Fintype.card (Fin 2):ℝ)) * (X:ℝ)^a =
    (X:ℝ)^(-1/2+a) := by
  have hp : 0 < (X:ℝ) := by positivity
  simp only [localMass, Nat.cast_one, prod_const_one, mul_one, Fintype.card_fin,
    Nat.cast_ofNat,one_div, Real.inv_rpow hp.le,← Real.rpow_neg hp.le,← Real.rpow_add hp]
  congr 1
  ring

/-- Every allowed delay subset is permitted, provided the initial phase
remains available. Exactly one coprimality is imposed. -/
def openingCosts (X : ℕ) (I : Set ℕ) : Set ℝ :=
  {z | ∃ n ∈ Ico X (2*X), ∃ e ∈ I, ∃ b a : ℤ, n.Coprime b.natAbs ∧ a ≠ 0 ∧
    z = max |(n:ℝ)*zetaReal 7 - b| |gridPhase 4 e n - a|}

/-- The opening equality and its all-delay extension both hold uniformly
for every delay set that contains the initial start. -/
theorem opening (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ I : Set ℕ, 0 ∈ I →
      (X:ℝ)^(-1/2-ε) ≤ sInf (openingCosts X I) ∧
      sInf (openingCosts X I) ≤ (X:ℝ)^(-1/2+ε) := by
  have h := seventh_graph C E.rows (T.dual_iff.mp test) ∅ opening_simple one_pos hε
  filter_upwards [h,eventually_gt_atTop (1:ℕ)] with X hx hX
  have hp := Nat.zero_lt_of_lt hX
  obtain ⟨hl,hr⟩ := hx 1 (by simp [sPart]) (fun _ => 1) (by simp [sPart])
    (opening_units X).1 (opening_units X).2
  let n := Witness.select openingGraph ∅ seventhTrial (fun _ _ _ => 1)
    (fun _ _ => 1) X 1 (fun _ => 1)
  let m := corrections seventhTrial n
  obtain ⟨hn,_,hc,_,_,he⟩ := hr
  intro I hI
  rw [sub_eq_add_neg,← opening_power hp,← opening_power hp]
  refine sandwich ?_ ?_ (max_le (he 0).2.2.2.2.1 (he 1).2.2.2.2.1)
  · rintro z ⟨j,hj,e,_,b,a,hb,ha,rfl⟩
    have hb' : b ≠ 0 := by
      intro hz
      subst b
      simp at hb
      have := (mem_Ico.mp hj).1
      omega
    obtain ⟨i,hi⟩ := (hl j hj ![0,e] ![b,a]
      (by intro i; fin_cases i; exact hb'; exact ha) (by simp [sPart]) (by simp [sPart])).2
    fin_cases i
    · exact hi.le.trans (le_max_left _ _)
    · exact hi.le.trans (le_max_right _ _)
  · exact ⟨n,hn,0,hI,m 0,m 1,opening_coprime.mp hc,(he 1).2.1,rfl⟩

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
