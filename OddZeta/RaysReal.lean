module

import Batteries.Tactic.Lint
public import OddZeta.RaysBlocks
public import OddZeta.RaysHeights
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysReal · v0.3.1

Common rows and all-delay lower bounds on every sufficiently large real block.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness Approx Kernel PrimeLogs Real

variable {ι : Type} [Fintype ι] [Nonempty ι] {G : Finset (Option ι × Option ι)}
    {S : Finset Nat.Primes} {y : ℕ → ι → ℕ → ℝ} {T : RowTheory Gamma ℚ_[2]}
    {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ} {α β γ L : ι → ℝ} {δ ε : ℝ}

/-- For real endpoints, an actual common index with all exact parts,
integral corrections, graph conditions and limiting height estimates. -/
def RealRow (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (y : ℕ → ι → ℕ → ℝ) (q : ℕ → ι → ℤ → ℕ) (W : ℕ → ι → ℕ)
    (L : ι → ℝ) (X : ℝ) (D : ℕ) (P : ι → ℕ) (ε : ℝ) : Prop :=
  ∃ (n : ℕ) (a : ι → ℤ), X ≤ n ∧ (n:ℝ) < 2*X ∧ sPart S n = D ∧
    coprimeOn G n (fun i => (a i).natAbs) ∧
    localMass D P/X * X^(-ε) < (∏ i, |y n i 0 - a i|) ∧
    (∏ i, |y n i 0 - a i|) ≤ localMass D P/X * X^ε ∧
    ∀ i, a i = round (y n i 0) ∧ a i ≠ 0 ∧ sPart S (a i).natAbs = P i ∧
      (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^(-ε) < |y n i 0 - a i| ∧
      |y n i 0 - a i| ≤ (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^ε ∧
      Witness.band ⌈X⌉₊ (q n i (a i)) (W n i) ∧ 0 < q n i (a i) ∧
      |Real.log (q n i (a i))/n - L i| < ε

/-- The common-row assertion over real blocks. There is no need for a
computable representation of a real endpoint. -/
def RealSelected (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (y : ℕ → ι → ℕ → ℝ) (q : ℕ → ι → ℤ → ℕ) (W : ℕ → ι → ℕ)
    (L : ι → ℝ) (δ ε : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D →
    ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
      localMass D P ≤ X^(1-δ) →
      (∀ n : ℕ, X ≤ n → (n:ℝ) < 2*X → ∀ (e : ι → ℕ) (a : ι → ℤ),
        (∀ i, a i ≠ 0) → sPart S n = D → (∀ i, sPart S (a i).natAbs = P i) →
          localMass D P/X * X^(-ε) < (∏ i, |y n i (e i) - a i|) ∧
          ∃ i, (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^(-ε) <
            |y n i (e i) - a i|) ∧
      RealRow G S y q W L X D P ε

/-- Real endpoints require excluding the last index of the rounded block.
All simultaneous local, graph and height conditions remain on one row. -/
theorem real_common (C : CoordinateSubspace)
    (h : ∀ i, PhaseData (fun n => y n i 0) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hs : Sparse (fun n i => y n i 0) q W)
    (hw : ∀ i, ∀ᶠ n in atTop, 0 < W n i)
    (hl : ∀ i, Tendsto (fun n => Real.log (W n i) / n) atTop (𝓝 (L i)))
    (hf : FreeProduct S y) (hδ : 0 < δ) (hε : 0 < ε) :
    RealSelected G S y q W L δ ε := by
  let κ := min (min δ 1) (ε/2)
  have hk : 0 < κ := lt_min (lt_min hδ one_pos) (half_pos hε)
  have h₁ : κ ≤ min δ 1 := min_le_left _ _
  have h₂ : κ ≤ 1 := h₁.trans (min_le_right _ _)
  have hκ : κ ≤ ε/2 := min_le_right _ _
  have ha := interior_survivor C h hi hG S hs hk h₁ h₂
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr fun i => (h i).round_ne_zero)
  filter_upwards [eventually_ge_atTop (1:ℝ),ceil_top.eventually ha,
    ceil_top.eventually (height_transfer hw hl hε),eventually_ge_atTop (N:ℝ),
    block_lower hf hε,block_lower hf (half_pos hε)] with X hx hsel hheight hxN hbot hbot'
  intro D hD P hP hc hM
  constructor
  · intro n hn hnn e a hz hd hp
    have hb := hbot D P n hn hnn e a hz hd hp
    exact ⟨hb,max_lower (fun _ => abs_nonneg _) (div_nonneg (localMass_nonneg D P)
      (zero_le_one.trans hx)) hx hε hb⟩
  obtain ⟨n,hm,he,hb⟩ := hsel D hD P hP hc (mass_ceil hx hM)
  obtain ⟨hn,hd,hp,hgc⟩ := mem_graphRows.mp hm
  obtain ⟨hnl,hnu⟩ := interior_mem (zero_le_one.trans hx) hn he
  let a := fun i => round (y n i 0)
  let E := fun i => |y n i 0 - a i|
  have hz : ∀ i, a i ≠ 0 := hN n (Nat.cast_le.mp (hxN.trans hnl))
  have hlo := hbot D P n hnl hnu 0 a hz hd (fun i => (hp i).2)
  have hlo' := hbot' D P n hnl hnu 0 a hz hd (fun i => (hp i).2)
  have hu (i : ι) : E i ≤ width (Fintype.card ι) (localMass D P) X κ := by
    have h' := (hp i).1
    have h₀ := (abs_nonneg _).trans h'.le
    exact h'.le.trans ((half_le_self (by linarith only [h₀])).trans
      (width_antitone (zero_lt_one.trans_le hx) (localMass_nonneg D P) h₂ _))
  have hpos (i : ι) : 0 ≤ E i := abs_nonneg _
  have hl' := every_lower hpos (localMass_nonneg D P) hx hk hκ hlo' hu
  obtain ⟨hprod,hmax⟩ := both_upper hpos (localMass_nonneg D P) hx hε
    (hκ.trans (half_le_self hε.le)) hu
  refine ⟨n,a,hnl,hnu,hd,hgc,hlo,hprod,fun i => ?_⟩
  exact ⟨rfl,hz i,(hp i).2,hl' i,hmax i,hb i,hheight n (mem_Ico.mp hn).1 i _ (hb i)⟩

/-- A single base, all delays, arbitrary real endpoints and a specified graph. -/
theorem real_fixed_graph (C : CoordinateSubspace) {A : ℕ} (hA : 0 < A) {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) (hi : Function.Injective k) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    RealSelected G S (fun n i => ray (k i) A n)
      (fun _ _ _ => 1) (fun _ _ => 1) (fun _ => 0) δ ε :=
  real_common C (fun i => initial_phase hA (hk i)) (single_base hA hk hi) hG
    (ordinary_sparse _) (fun _ => by simp) (fun _ => by simp)
    (uniform_fixed C hA hk hi S) hδ hε

/-- Mixed families, all delays, arbitrary real endpoints and a specified graph. -/
theorem real_mixed_graph (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {l : ι → Label} (hl : Function.Injective l) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    RealSelected G S (fun n i => value (l i) n)
      (fun _ _ _ => 1) (fun _ _ => 1) (fun _ => 0) δ ε :=
  real_common C (fun i => family_phase E.rows (T.dual_iff.mp test) (l i))
    (joint_slopes E.rows (T.dual_iff.mp test) hl) hG (ordinary_sparse _)
    (fun _ => by simp) (fun _ => by simp)
    (uniform_mixed C E.rows (T.dual_iff.mp test) hl S) hδ hε

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
