module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSelectedRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixSharp · v3.0.0

Exact powers for arbitrary allowed sets of delays containing the zero row,
including the infima over all starts and those over the initial start alone.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Examples

open Asym.Ray

variable {ι : Type} [Fintype ι] [Nonempty ι] {l : ι → Coordinate} {d : ℕ}
    {X ε : ℝ}

/-- Costs for arbitrary delay restrictions, with all ordinary fractions reduced. -/
def costs (l : ι → Coordinate) (X : ℝ) (E : Set (ι → ℕ)) (F : (ι → ℝ) → ℝ) : Set ℝ :=
  {u | ∃ n : ℕ, X ≤ n ∧ (n:ℝ) < 2*X ∧ ∃ e ∈ E, ∃ a : ι → ℤ,
    (∀ i, a i ≠ 0) ∧ coprimeOn (graph l) n (fun i => (a i).natAbs) ∧
      u = F (fun i => |values l n i (e i) - a i|)}

/-- The sharp product and maximum estimates for a single block, with
one and the same real power convention for both objectives. -/
def Sharp (d : ℕ) (l : ι → Coordinate) (X ε : ℝ) : Prop :=
  ∀ E : Set (ι → ℕ), 0 ∈ E →
    let p := sInf (costs l X E productCost)
    let m := sInf (costs l X E maxCost)
    (X^(-1-ε) ≤ p ∧ p ≤ X^(-1+ε)) ∧
    (X^(-(1/(d:ℝ))-ε) ≤ m ∧ m ≤ X^(-(1/(d:ℝ))+ε))

/-- All analytic prerequisites and all the simultaneous conclusions
for a given concrete list. -/
structure Selected (d : ℕ) (l : ι → Coordinate) : Prop where
  /-- The displayed number of coordinates is exact. -/
  dimension : Fintype.card ι = d
  /-- Membership for the actual coefficients. -/
  mem : Periods l
  /-- The sole initial independence condition. -/
  initial : InitialLI l
  /-- Uniform pointwise lower bound, even for arbitrary delays. -/
  lower : FreeProduct ∅ (values l)
  /-- Infima and a common selected zero-delay witness on real blocks. -/
  estimates : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, Sharp d l X ε ∧ ∃ z, Row d l X ε z
  /-- A fixed finite rational selector on integral blocks, independent of ε. -/
  algorithm : ∀ e, Encloses l e → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    Row d l X ε (output (program l e) (graph l) ∅ X 1 (fun _ => 1))

/-- Both upper rates and the denominator properties come from the
very same row. The lower rates remain valid on every intervening set
between the singleton initial start and the entire space of delays. -/
theorem estimates (C : CoordinateSubspace) (hd : Fintype.card ι = d) (hL : Periods l)
    (hi : InitialLI l) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, Sharp d l X ε ∧ ∃ z, Row d l X ε z := by
  filter_upwards [(real_joint C hL hi ∅ (graph_ok l) one_pos he).2,
    eventually_gt_atTop (0:ℝ)] with X hr hx
  have hm : localMass 1 (fun _ : ι => 1) = 1 := by simp [localMass]
  obtain ⟨hl,n,a,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
    hr 1 (by simp [sPart]) (fun _ => 1) (fun _ => by simp [sPart])
      (by simp [coprimeOn,graph]) (by simp [hm])
  refine ⟨?_,(n,a),row_of hd hx
    ⟨Nat.cast_pos.mp (hx.trans_le h₁),⟨h₁,h₂⟩,h₃,h₄,⟨h₅,h₆⟩,h₇⟩⟩
  intro E hE
  let y (i : ι) := |values l n i 0 - a i|
  have hy (F : (ι → ℝ) → ℝ) : F y ∈ costs l X E F :=
    ⟨n,h₁,h₂,0,hE,a,fun i => (h₇ i).2.1,h₄,rfl⟩
  have hp (t : ℝ) : (localMass 1 (fun _ : ι => 1):ℝ)/X * X^t = X^(-1+t) := by
    rw [hm,Real.rpow_add hx,Real.rpow_neg hx.le,Real.rpow_one]
    simp
  have hw (t : ℝ) : (localMass 1 (fun _ : ι => 1)/X)^(1/(Fintype.card ι:ℝ)) * X^t =
      X^(-(1/(d:ℝ))+t) := by
    rw [hd,hm]
    exact power (t := 1/(d:ℝ)) hx t
  constructor
  · rw [sub_eq_add_neg,← hp,← hp]
    apply sandwich _ (hy productCost) h₆
    rintro _ ⟨j,hj,hk,e,_,b,hb,_,rfl⟩
    exact (hl j hj hk e b hb (by simp [sPart]) (fun _ => by simp [sPart])).1.le
  rw [sub_eq_add_neg,← hw,← hw]
  refine sandwich ?_ (hy maxCost) ?_
  · rintro _ ⟨j,hj,hk,e,_,b,hb,_,rfl⟩
    obtain ⟨i,hi⟩ := (hl j hj hk e b hb (by simp [sPart]) (fun _ => by simp [sPart])).2
    exact hi.le.trans (le_sup' (fun t => |values l j t (e t) - b t|) (mem_univ i))
  exact Finset.sup'_le _ _ fun i _ => (h₇ i).2.2.2.2.1

/-- Apply the full approximation theorem to a concrete admissible list. -/
theorem selected (C : CoordinateSubspace) (hd : Fintype.card ι = d) (hL : Periods l)
    (hi : InitialLI l) : Selected d l := by
  refine ⟨hd,hL,hi,free_product C hL hi ∅,fun _ he => estimates C hd hL hi he,?_⟩
  intro e h ε he
  filter_upwards [computed_rows C hL hi h ∅ (graph_ok l) one_pos he,
    eventually_gt_atTop (0:ℕ)] with X hr hx
  apply row_of hd (Nat.cast_pos.mpr hx)
  exact hr 1 (by simp [sPart]) (fun _ => 1) (fun _ => by simp [sPart])
    (by simp [coprimeOn,graph]) (by simp [localMass])

end Examples

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
