module

import Batteries.Tactic.Lint
public import OddZeta.RaysInteger
public import OddZeta.RaysReal
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysMain · v0.3.1

Theorem 1.1 with all real endpoints, common witnesses and the integer algorithm.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness Kernel PrimeLogs

variable {ι : Type} [Fintype ι] [Nonempty ι] {T : RowTheory Gamma ℚ_[2]}
    {G : Finset (Option ι × Option ι)} {S : Finset Nat.Primes}
    {y : ℕ → ι → ℕ → ℝ} {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ}
    {L : ι → ℝ} {δ ε : ℝ}

/-- All costs attained on the admissible block. The restrictions are on
the nonzero signed integers and the index. All starts are free. -/
def realCosts (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (y : ℕ → ι → ℕ → ℝ) (X : ℝ) (D : ℕ) (P : ι → ℕ) (F : (ι → ℝ) → ℝ) : Set ℝ :=
  {z | ∃ n : ℕ, X ≤ n ∧ (n:ℝ) < 2*X ∧ ∃ (e : ι → ℕ) (a : ι → ℤ), (∀ i, a i ≠ 0) ∧
    sPart S n = D ∧ (∀ i, sPart S (a i).natAbs = P i) ∧
    coprimeOn G n (fun i => (a i).natAbs) ∧ z = F (fun i => |y n i (e i) - a i|)}

/-- The two displayed approximations in the uniform epsilon form.
The constraints include all admissible graph edges and the exact prescribed parts. -/
def RealInfima (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (y : ℕ → ι → ℕ → ℝ) (δ ε : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D →
    ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
      localMass D P ≤ X^(1-δ) →
      let p := sInf (realCosts G S y X D P productCost)
      let m := sInf (realCosts G S y X D P maxCost)
      let u := localMass D P/X
      let w := u^(1/(Fintype.card ι:ℝ))
      (u * X^(-ε) ≤ p ∧ p ≤ u * X^ε) ∧
      (w * X^(-ε) ≤ m ∧ m ≤ w * X^ε)

/-- Passing from the common row and the uniform pointwise bounds
to the actual infima is valid even though the delay set is infinite. -/
theorem RealSelected.infima (h : RealSelected G S y q W L δ ε) : RealInfima G S y δ ε := by
  filter_upwards [h] with X hx
  intro D hD P hP hc hM
  obtain ⟨hl,hr⟩ := hx D hD P hP hc hM
  obtain ⟨n,a,hn,hn',hd,hc',_,hprod,he⟩ := hr
  let E := fun i => |y n i 0 - a i|
  have hm (F : (ι → ℝ) → ℝ) : F E ∈ realCosts G S y X D P F :=
    ⟨n,hn,hn',fun _ => 0,a,fun i => (he i).2.1,hd,fun i => (he i).2.2.1,hc',rfl⟩
  constructor
  · apply sandwich _ (hm productCost) hprod
    rintro z ⟨j,hj,hk,e,b,hb,hj',hb',_,rfl⟩
    exact (hl j hj hk e b hb hj' hb').1.le
  · refine sandwich ?_ (hm maxCost) ?_
    · intro z hz
      obtain ⟨j,hj,hk,e,b,hb,hj',hb',_,rfl⟩ := hz
      obtain ⟨i,hi⟩ := (hl j hj hk e b hb hj' hb').2
      exact hi.le.trans (le_sup' (fun t => |y j t (e t) - b t|) (mem_univ i))
    · exact Finset.sup'_le _ _ fun i _ => (he i).2.2.2.2.1

/-- Mixed signed grids and ordinary coordinates on all real blocks.
The displayed height uses the original order, base and overlap integral. -/
theorem real_mixed (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {l : ι → Label} (hl : Function.Injective l)
    (S : Finset Nat.Primes) (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (hδ : 0 < δ) (hε : 0 < ε) :
    RealSelected G S (fun n i => value (l i) n)
      (fun n i => denominator (l i) n) (fun n i => heightCenter (l i) n)
      (fun i => rate (l i)) δ ε :=
  real_common C (fun i => family_phase E.rows (T.dual_iff.mp test) (l i))
    (joint_slopes E.rows (T.dual_iff.mp test) hl) hG (sparse (fun i => actual_checked (l i)))
    (fun i => Eventually.of_forall (heightCenter_pos (l i))) (fun i => heightCenter_limit (l i))
    (uniform_mixed C E.rows (T.dual_iff.mp test) hl S) hδ hε

/-- The corresponding real-block theorem for a single arbitrary base. -/
theorem real_fixed (C : CoordinateSubspace) {A : ℕ} (hA : 0 < A) {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) (hi : Function.Injective k) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    RealSelected G S (fun n i => ray (k i) A n)
      (fun n i => correctedDen (k i) A 0 n)
      (fun n i => SingleRow.center (k i+3) (A+1) n)
      (fun i => gridRate (k i) (A+1)) δ ε :=
  real_common C (fun i => initial_phase hA (hk i)) (single_base hA hk hi) hG
    (sparse_of_orders (fun i => .inr (actual_orders hA (hk i))))
    (fun i => Eventually.of_forall (SingleRow.center_pos (Nat.succ_pos A) (k i+3)))
    (fun i => SingleRow.center_limit (by omega : 2 ≤ A+1) (k i+3))
    (uniform_fixed C hA hk hi S) hδ hε

/-- Theorem 1.1. Both actual infima have the displayed exponents on
every sufficiently late real block. The same initial rows carry both upper
bounds and all required denominator heights. On integer blocks the prescribed
rational selector itself provides those rows. -/
theorem simultaneous (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {l : ι → Label} (hl : Function.Injective l)
    (S : Finset Nat.Primes) (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (hδ : 0 < δ) (hε : 0 < ε) :
    RealInfima G S (fun n i => value (l i) n) δ ε ∧
    RealSelected G S (fun n i => value (l i) n)
      (fun n i => denominator (l i) n) (fun n i => heightCenter (l i) n)
      (fun i => rate (l i)) δ ε ∧ weighted G S l δ ε := by
  have h := real_mixed C E test hl S hG hδ hε
  exact ⟨h.infima,h,integer_mixed C E test hl S hG hδ hε⟩

/-- Theorem 1.1 restricted to polynomial coordinates with one common
base. This version only uses the coordinate subspace principle, and the
common base may be any integer at least two. -/
theorem simultaneous_fixed (C : CoordinateSubspace) {A : ℕ} (hA : 0 < A) {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) (hi : Function.Injective k) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    RealInfima G S (fun n i => ray (k i) A n) δ ε ∧
    RealSelected G S (fun n i => ray (k i) A n)
      (fun n i => correctedDen (k i) A 0 n)
      (fun n i => SingleRow.center (k i+3) (A+1) n)
      (fun i => gridRate (k i) (A+1)) δ ε ∧ oneBase G S A k δ ε := by
  have h := real_fixed C hA hk hi S hG hδ hε
  exact ⟨h.infima,h,integer_fixed C hA hk hi S hG hδ hε⟩

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
