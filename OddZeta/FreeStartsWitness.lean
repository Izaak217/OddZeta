module

import Batteries.Tactic.Lint
public import OddZeta.FreeStartsUniform
public import OddZeta.Witness
public import OddZeta.WitnessPhase
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.FreeStartsWitness · v0.3.1

Section 9 uses the lower bound on the same phases as the selected upper row.
-/

@[expose] public section

noncomputable section
namespace OddZeta.FreeStarts

open Filter Finset Curve Topology


open Witness Kernel Approx PrimeLogs

/-- An ordinary coordinate has no effective delay and its affine law is exact. -/
def ordinary {a : ℝ} (ha : (a:ℂ) ∈ curvePeriodField) (ht : Transcendental ℚ a) :
    Ray (fun n _ => (n:ℝ)*a) where
  jet := ⟨a,0,0,ha,by simp,by simp,ht⟩
  p := 1
  q := 1
  hq := one_pos
  hp := le_rfl
  delay := fun _ => 0
  window := ⟨0,by simp⟩
  expansion := by
    refine ⟨0,0,.of_forall fun n e _ => ?_⟩
    simp [Jet.remainder, Jet.corr, Jet.offset, mul_comm]

variable {ι : Type} [Fintype ι] {y : ℕ → ι → ℕ → ℝ}
    {G : Finset (Option ι × Option ι)} {S : Finset Nat.Primes}
    {v : ℕ → ι → ℚ} {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ} {β γ L : ι → ℝ}

/-- The interface used for arbitrary delays in the selection theorem,
derived from the jet and expansion data. -/
theorem free_product (C : CoordinateSubspace) (R : ∀ i, Ray (fun n => y n i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 (fun i => (R i).jet.a)))
    (S : Finset Nat.Primes) : FreeProduct S y := uniform C R hi S

variable [Nonempty ι]

/-- All-delay lower bounds and the selected upper row, with no separate
hypothesis on the free product. The graph and height conditions remain explicit. -/
theorem common (C : CoordinateSubspace) (R : ∀ i, Ray (fun n => y n i))
    (h : ∀ i, PhaseData (fun n => y n i 0) ((R i).jet.a) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 (fun i => (R i).jet.a)))
    (he : ∀ i, Asym.Err 2 (fun n => y n i 0 - (v n i:ℝ)))
    (hg : GraphCount G S (fun n i => y n i 0))
    (hs : Sparse (fun n i => y n i 0) q W)
    (hw : ∀ i, ∀ᶠ n in atTop, 0 < W n i)
    (hl : ∀ i, Tendsto (fun n => Real.log (W n i) / n) atTop (𝓝 (L i)))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        Asym.localMass D P ≤ (X:ℝ)^(1-δ) →
        (∀ n ∈ Ico X (2*X), ∀ (e : ι → ℕ) (a : ι → ℤ),
          (∀ i, a i ≠ 0) → sPart S n = D → (∀ i, sPart S (a i).natAbs = P i) →
            Asym.localMass D P/X * (X:ℝ)^(-ε) < (∏ i, |y n i (e i) - a i|) ∧
            ∃ i, (Asym.localMass D P/X)^(1/(Fintype.card ι:ℝ)) * (X:ℝ)^(-ε) <
              |y n i (e i) - a i|) ∧
        CommonRow G S (fun n i => y n i 0) v q W L X D P ε :=
  Witness.common C h hi he hg hs hw hl (free_product C R hi S) hδ hε

/-- The genuine ordinary and polynomial coordinates at order seven, with a
free start in the polynomial coordinate. -/
def seventh (n : ℕ) : Fin 2 → ℕ → ℝ :=
  ![fun _ => (n:ℝ)*zetaReal 7, fun e => gridPhase 4 e n]

/-- Explicit rational substitutions using the common comparison row at 2n. -/
def seventhTrial (n : ℕ) : Fin 2 → ℚ :=
  ![(n:ℚ) * Kernel.R 4 (2*n) n, rayTrial 4 1 2 n]

/-- The two initial coordinates are exactly those in the original mixed theorem. -/
theorem seventh_initial (n : ℕ) (i : Fin 2) : seventh n i 0 = together n i := by
  fin_cases i <;> rfl

/-- The common rational substitutions have an error smaller than any
prescribed inverse polynomial, for both actual mixed coordinates. -/
theorem seventh_error (i : Fin 2) (d : ℕ) :
    Asym.Err d (fun n => seventh n i 0 - (seventhTrial n i:ℝ)) := by
  fin_cases i
  · exact ordinary_error 4 d (P := 2) (by decide)
  · change Asym.Err d (fun n => gridPhase 4 0 n - (rayTrial 4 1 2 n:ℝ))
    simpa only [ray_one] using ray_error 4 d (A := 1) (P := 2) (by decide)

variable {T : RowTheory Gamma ℚ_[2]}

/-- Initial-phase selection in the actual mixed example, including every
finite set of prescribed local parts and no auxiliary graph or height filter. -/
theorem seventh_initial_row (C : CoordinateSubspace) (E : GeometricInput T) (test : T.FixedLine)
    (S : Finset Nat.Primes) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : Fin 2 → ℕ, (∀ i, sPart S (P i) = P i) →
        Asym.localMass D P ≤ (X:ℝ)^(1-δ) →
        CommonRow ∅ S together seventhTrial (fun _ _ _ => 1) (fun _ _ => 1)
          (fun _ => 0) X D P ε := by
  apply Witness.basic C S (together_data E test) (slopes_linear E test) _ hδ hε
  intro i
  simpa only [seventh_initial] using seventh_error i 2

/-- All-delay estimate for the mixed seventh-order pair. Only the polynomial
coordinate requires the delayed analytic expansion. The ordinary coordinate,
the independence and both initial expansions are supplied by the project. -/
theorem seventh_free_of_polynomial (C : CoordinateSubspace)
    (E : GeometricInput T) (test : T.FixedLine) (S : Finset Nat.Primes)
    (R : Ray (fun n e => gridPhase 4 e n)) (ha : R.jet.a = kappa7) :
    FreeProduct S seventh := by
  let d : ∀ i, Ray (fun n => seventh n i) :=
    Fin.cases (ordinary (zeta_mem (by decide : 1 < 7)) ((slope_inputs E test).2 0).2)
      (fun j => Fin.cases R (fun k => Fin.elim0 k) j)
  apply free_product C d _ S
  have hs : (fun i => (d i).jet.a) = slopes := by
    funext i
    fin_cases i
    · rfl
    · exact ha
  rw [hs]
  exact slopes_linear E test

end OddZeta.FreeStarts
end

#lint+ docBlameThm
