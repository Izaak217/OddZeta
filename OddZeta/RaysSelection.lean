module

import Batteries.Tactic.Lint
public import OddZeta.RaysFamily
public import OddZeta.GraphSieveWitness
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysSelection · v0.3.1

A common rational comparison row and the exact graph selection for the genuine phases.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness FreeStarts Approx Kernel PrimeLogs

variable {ι : Type} [Fintype ι] {T : RowTheory Gamma ℚ_[2]}

/-- Grid parameter for a polynomial coordinate, with two as the baseline
for an ordinary coordinate. -/
def base : Label → ℕ
  | .inl (p,_) => p.val
  | .inr _ => 2

/-- The common comparison parameter is the largest grid base in use,
with the prescribed default of two. -/
def comparison (l : ι → Label) : ℕ :=
  max 2 (univ.sup fun i => base (l i))

/-- A rational trial phase at the common comparison parameter. -/
def trial : Label → ℕ → ℕ → ℚ
  | .inl (p,k) => rayTrial k.val (p.val-1)
  | .inr s => fun P n => (n:ℚ) * Kernel.R (s.val-3) (P*n) n

/-- The trial phase approximates each coordinate to arbitrary polynomial
order, including the ordinary third value. -/
theorem trial_error (i : Label) {P : ℕ} (hP : base i ≤ P) (d : ℕ) :
    Err d (fun n => value i n 0 - (trial i P n:ℝ)) := by
  rcases i with (⟨p,k⟩ | s)
  · exact ray_error k.val d ((Nat.sub_lt p.property.pos one_pos).trans_le hP)
  · have hs : 3 ≤ s.val := by
      obtain ⟨h,⟨m,hm⟩⟩ := s.property
      omega
    have h := ordinary_error (s.val-3) d (P := P) (lt_of_lt_of_le (by decide : 1 < 2) hP)
    rw [Nat.sub_add_cancel hs] at h
    exact h

/-- The comparison substitutions on a common row for the family. -/
def trials (l : ι → Label) (n : ℕ) (i : ι) : ℚ :=
  trial (l i) (comparison l) n

/-- Every trial uses one and the same comparison index. -/
theorem trials_error (l : ι → Label) (i : ι) (d : ℕ) :
    Err d (fun n => value (l i) n 0 - (trials l n i:ℝ)) :=
  trial_error _ ((le_sup (f := fun j => base (l j)) (mem_univ i)).trans
    (le_max_right _ _)) d

variable [Nonempty ι] {G : Finset (Option ι × Option ι)}
  {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ} {L : ι → ℝ} {δ ε : ℝ}

/-- The two extremal exponents with a common specified selector and all
height checks. Each lower bound includes every choice of the delays. -/
def Selected (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (y : ℕ → ι → ℕ → ℝ) (v : ℕ → ι → ℚ) (q : ℕ → ι → ℤ → ℕ)
    (W : ℕ → ι → ℕ) (L : ι → ℝ) (δ ε : ℝ) : Prop :=
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) →
        (∀ n ∈ Ico X (2*X), ∀ (e : ι → ℕ) (a : ι → ℤ),
          (∀ i, a i ≠ 0) → sPart S n = D → (∀ i, sPart S (a i).natAbs = P i) →
            localMass D P/X * (X:ℝ)^(-ε) < (∏ i, |y n i (e i) - a i|) ∧
            ∃ i, (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * (X:ℝ)^(-ε) <
              |y n i (e i) - a i|) ∧
        CommonRow G S (fun n i => y n i 0) v q W L X D P ε

/-- All grids at a single base. Only the exceptional-count and height
hypotheses remain in addition to the subspace principle. -/
theorem selected_fixed (C : CoordinateSubspace) {A : ℕ} (hA : 0 < A) {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) (hi : Function.Injective k) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (hs : Sparse (fun n i => ray (k i) A n 0) q W)
    (hw : ∀ i, ∀ᶠ n in atTop, 0 < W n i)
    (hl : ∀ i, Tendsto (fun n => Real.log (W n i) / n) atTop (𝓝 (L i)))
    (hδ : 0 < δ) (hε : 0 < ε) :
    Selected G S (fun n i => ray (k i) A n) (fun n i => rayTrial (k i) A (A+1) n)
      q W L δ ε :=
  common_graph (y := fun n i => ray (k i) A n) C (fun i => initial_phase hA (hk i)) (single_base hA hk hi)
    (fun i => ray_error (k i) 2 (Nat.lt_succ_self A)) hG hs hw hl
    (uniform_fixed C hA hk hi S) hδ hε

/-- Arbitrary mixed families. The single-row sieve and limiting heights
enter separately from the phase estimates and graph sieve. -/
theorem selected_mixed (C : CoordinateSubspace) (E : GeometricInput T) (test : T.FixedLine)
    {l : ι → Label} (hinj : Function.Injective l) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (hs : Sparse (fun n i => value (l i) n 0) q W)
    (hw : ∀ i, ∀ᶠ n in atTop, 0 < W n i)
    (hl : ∀ i, Tendsto (fun n => Real.log (W n i) / n) atTop (𝓝 (L i)))
    (hδ : 0 < δ) (hε : 0 < ε) :
    Selected G S (fun n i => value (l i) n) (trials l) q W L δ ε :=
  common_graph (y := fun n i => value (l i) n) C (fun i => family_phase E test (l i)) (joint_slopes E test hinj)
    (fun i => trials_error l i 2) hG hs hw hl (uniform_mixed C E test hinj S) hδ hε

/-- Without a height request the one-base result needs only the subspace
theorem, even when an arbitrary graph of coprimalities is imposed. -/
theorem fixed_graph (C : CoordinateSubspace) {A : ℕ} (hA : 0 < A) {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) (hi : Function.Injective k) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    Selected G S (fun n i => ray (k i) A n) (fun n i => rayTrial (k i) A (A+1) n)
      (fun _ _ _ => 1) (fun _ _ => 1) (fun _ => 0) δ ε :=
  selected_fixed C hA hk hi S hG (ordinary_sparse _) (fun _ => by simp)
    (fun _ => by simp) hδ hε

/-- Without height tests, all mixed families have one common rational
selector with no graph, counting, or asymptotic assumptions. -/
theorem mixed_graph (C : CoordinateSubspace) (E : GeometricInput T) (test : T.FixedLine)
    {l : ι → Label} (hinj : Function.Injective l) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    Selected G S (fun n i => value (l i) n) (trials l)
      (fun _ _ _ => 1) (fun _ _ => 1) (fun _ => 0) δ ε :=
  selected_mixed C E test hinj S hG (ordinary_sparse _) (fun _ => by simp)
    (fun _ => by simp) hδ hε

/-- The opening pair in its original notation with arbitrary local parts
and graph, and with both estimates using the same row. -/
theorem seventh_graph (C : CoordinateSubspace) (E : GeometricInput T) (test : T.FixedLine)
    (S : Finset Nat.Primes) {G : Finset (Option (Fin 2) × Option (Fin 2))}
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    Selected G S FreeStarts.seventh seventhTrial (fun _ _ _ => 1)
      (fun _ _ => 1) (fun _ => 0) δ ε := by
  have hi (i : Fin 2) : PhaseData (fun n => FreeStarts.seventh n i 0) (slopes i)
      (togetherB i) (togetherC i) := by
    simp_rw [seventh_initial]
    exact together_data E test i
  exact common_graph (y := FreeStarts.seventh) C hi (slopes_linear E test) (fun i => seventh_error i 2)
    hG (ordinary_sparse _) (fun _ => by simp) (fun _ => by simp)
    (seventh_free C E test S) hδ hε

end OddZeta.Asym.Ray
end

#lint+ docBlameThm

