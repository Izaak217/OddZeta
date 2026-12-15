module

import Batteries.Tactic.Lint
public import OddZeta.RaysSelection
public import OddZeta.IntegralRows
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysExtrema · v0.3.1

The two infima over the full set of starts, with uniform local parts.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness PrimeLogs

variable {ι : Type} [Fintype ι] [Nonempty ι] {T : RowTheory Gamma ℚ_[2]}
    {G : Finset (Option ι × Option ι)} {S : Finset Nat.Primes}
    {y : ℕ → ι → ℕ → ℝ} {v : ℕ → ι → ℚ}
    {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ} {L : ι → ℝ} {δ ε : ℝ}

/-- All costs attained on the admissible block. The restrictions are on
the nonzero signed integers and the index. All starts are free. -/
def costs (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (y : ℕ → ι → ℕ → ℝ) (X D : ℕ) (P : ι → ℕ) (F : (ι → ℝ) → ℝ) : Set ℝ :=
  {z | ∃ n ∈ Ico X (2*X), ∃ (e : ι → ℕ) (a : ι → ℤ), (∀ i, a i ≠ 0) ∧
    sPart S n = D ∧ (∀ i, sPart S (a i).natAbs = P i) ∧
    coprimeOn G n (fun i => (a i).natAbs) ∧ z = F (fun i => |y n i (e i) - a i|)}

/-- The product cost on a finite error vector. -/
def productCost (x : ι → ℝ) : ℝ := ∏ i, x i

/-- The largest error, computed using all coordinates. -/
def maxCost (x : ι → ℝ) : ℝ := univ.sup' univ_nonempty x

/-- A common lower bound and any attainable upper value bound the infimum. -/
theorem sandwich {U : Set ℝ} {a b c : ℝ} (hl : ∀ z ∈ U, a ≤ z)
    (hm : b ∈ U) (hu : b ≤ c) : a ≤ sInf U ∧ sInf U ≤ c :=
  ⟨le_csInf ⟨b,hm⟩ hl,(csInf_le ⟨a,fun _ => hl _⟩ hm).trans hu⟩

/-- The two displayed approximations in the uniform epsilon form.
The constraints include all admissible graph edges and the exact prescribed parts. -/
def Infima (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (y : ℕ → ι → ℕ → ℝ) (δ ε : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
    ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
      localMass D P ≤ (X:ℝ)^(1-δ) →
      let p := sInf (costs G S y X D P productCost)
      let m := sInf (costs G S y X D P maxCost)
      let u := localMass D P/X
      let w := u^(1/(Fintype.card ι:ℝ))
      (u * (X:ℝ)^(-ε) ≤ p ∧ p ≤ u * (X:ℝ)^ε) ∧
      (w * (X:ℝ)^(-ε) ≤ m ∧ m ≤ w * (X:ℝ)^ε)

/-- Passing from the selected rational row and the uniform pointwise bounds
to the actual infima is valid even though the delay set is infinite. -/
theorem Selected.infima (h : Selected G S y v q W L δ ε) : Infima G S y δ ε := by
  filter_upwards [h] with X hx
  intro D hD P hP hc hM
  obtain ⟨hl,hr⟩ := hx D hD P hP hc hM
  let n := Witness.select G S v q W X D P
  let a := corrections v n
  let E := fun i => |y n i 0 - a i|
  obtain ⟨hn,hd,hc',_,hprod,he⟩ := hr
  have hm (F : (ι → ℝ) → ℝ) : F E ∈ costs G S y X D P F :=
    ⟨n,hn,fun _ => 0,a,fun i => (he i).2.1,hd,fun i => (he i).2.2.1,hc',rfl⟩
  constructor
  · apply sandwich _ (hm productCost) hprod
    rintro z ⟨j,hj,e,b,hb,hj',hb',_,rfl⟩
    exact (hl j hj e b hb hj' hb').1.le
  · refine sandwich ?_ (hm maxCost) ?_
    · intro z hz
      obtain ⟨j,hj,e,b,hb,hj',hb',_,rfl⟩ := hz
      obtain ⟨i,hi⟩ := (hl j hj e b hb hj' hb').2
      exact hi.le.trans (le_sup' (fun t => |y j t (e t) - b t|) (mem_univ i))
    · exact Finset.sup'_le _ _ fun i _ => (he i).2.2.2.2.1

/-- Theorem 1.1, first two displayed infima, for one base. -/
theorem fixed_infima (C : CoordinateSubspace) {A : ℕ} (hA : 0 < A) {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) (hi : Function.Injective k) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    Infima G S (fun n i => ray (k i) A n) δ ε :=
  (fixed_graph C hA hk hi S hG hδ hε).infima

/-- Theorem 1.1, first two displayed infima, with every ordinary and
prime-base coordinate permitted by the theorem. -/
theorem mixed_infima (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {l : ι → Label} (hl : Function.Injective l) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    Infima G S (fun n i => value (l i) n) δ ε :=
  (mixed_graph C E.rows (T.dual_iff.mp test) hl S hG hδ hε).infima

omit [Nonempty ι] in
/-- Theorem 6.5, using the integral comparison input and the dual fixed line test. -/
theorem uniform_starts (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {l : ι → Label} (hl : Function.Injective l) (S : Finset Nat.Primes)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (e : ι → ℕ) (a : ι → ℤ), (∀ i, a i ≠ 0) →
      (n:ℝ)^(-1-ε) * (sPart S n:ℝ) * (∏ i, (sPart S (a i).natAbs:ℝ)) <
        ∏ i, |value (l i) n (e i) - a i| :=
  free_starts C E.rows (T.dual_iff.mp test) hl S hε

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
