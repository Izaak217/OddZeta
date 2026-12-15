module

import Batteries.Tactic.Lint
public import OddZeta.RaysTyped
public import OddZeta.RaysSieveMass
public import OddZeta.UnitBudget
public import OddZeta.GraphSieveCut
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysIntegerEstimate · v0.3.1

The finite-type count on a natural block at every admissible sieve length.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


open Witness

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ι → ℝ} {u : ℕ → ι → ℝ}
  {a A ε : ℝ} {G : Finset (Option ι × Option ι)}

/-- Graph discrepancy on the true rows before length optimization.
The uniform lower bound on the local density is recorded as well. -/
theorem FiniteType.integer_estimate (hf : FiniteType α a) (ha : 1 ≤ a)
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n + β i)))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C B : ℝ, 1 ≤ C ∧ 0 < B ∧ ∀ᶠ X : ℕ in atTop,
      ∀ {S : Finset Nat.Primes} {D W L : ℕ} {P : ι → ℕ} {t : ℝ} {h : ι → ℝ},
      (primeBase S:ℝ) ≤ (X:ℝ)^A → sPart S D = D → (∀ i, sPart S (P i) = P i) →
      coprimeOn G D P → 0 < W → 8 ≤ L → D ∣ W → (∀ i, P i ∣ W) → 0 < t → t ≤ 1 →
      (∀ i, t ≤ h i ∧ h i ≤ 1/2) → C*((W:ℝ)*L)^(a+1) ≤ X*t^a →
      let ω := graphFactor G S * partDensity S ^ Fintype.card (Option ι)
      ω ≤ 1 ∧ 1 ≤ (X:ℝ)^ε * ω ∧ 1 ≤ 2*packCost ι * volume X D P h / L ∧
        |((graphRows G S u X D P h).card:ℝ) - ω * volume X D P h| * L ≤
          B * volume X D P h * (X:ℝ)^ε := by
  let δ := min (ε/3) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hδ' : δ ≤ 1 := min_le_right _ _
  have he : 3*δ ≤ ε := by linarith only [show δ ≤ ε/3 from min_le_left _ _]
  let k := Fintype.card (Directions ι)
  let r := Fintype.card (Option ι)
  let f := faceCost ι (packCost ι)
  let B := (1+2*(k*3:ℝ))*f*Real.exp (mass G δ) + (k*3:ℝ)*f + volumeCost ι
  have hp := packCost_pos ι
  have hf' : 0 < f := by unfold f faceCost; positivity
  have hb := volumeCost_pos ι
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨C,hC,hgeom⟩ := hf.geometry ha hu G
  refine ⟨C,B,hC,hB,?_⟩
  filter_upwards [hgeom,nonzero hf.independent hu,cost_power G.card k (mass G δ) hδ,
    Units.budget_bounds hG r hA hδ,eventually_gt_atTop (0:ℕ)]
    with X hg hn hcost hbudget hx
  intro S D W L P t h hS hD hP hc hW hL hd hpd ht ht' hh hscale
  obtain ⟨hl,hfloor,hvol,A₀,hA₀,hlat⟩ := hg hW hL hd hpd ht ht' hh hscale
  obtain ⟨hw,hw',hdiv⟩ := hbudget S hS
  have hh' (i) := And.intro (ht.trans_le (hh i).1) (hh i).2
  have hsmall (i) := (hh i).2
  have hL₀ : 0 < L := by omega
  have hu' := Units.sieved hG hδ hδ' hL₀ hlat (parts_supported hD hP) hA₀
    (fun z hz => (mem_divisibleRows hsmall |>.mp hz).2.2.1) hc
  rw [restricted_survivors G hx hD hP hsmall hn] at hu'
  have hv := (volume_limits X hD hP hh').1
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hw₀ := mul_pos (graphFactor_bounds hG S).1 (pow_pos (partDensity_pos S) r)
  have hu₀ := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) L) (Nat.cast_le.mpr hl) hδ.le
  have hsub := Real.rpow_le_rpow_of_exponent_le hx' (show δ ≤ ε by linarith)
  have hu₁ : 0 ≤ Units.cost r k S := by unfold Units.cost; positivity
  have hmain := finite_mass hL₀ hv hf'.le (Real.exp_pos _).le hb.le
    (show 0 ≤ (k*3:ℝ) by positivity) hu₁ hw₀.le hw (Real.one_le_rpow hx' hδ.le)
    (by positivity) hu₀ hcost (Units.cost_bound hdiv) hvol hu'
  exact ⟨hw,hw'.trans (mul_le_mul_of_nonneg_right hsub hw₀.le),hfloor,
    hmain.trans (mul_le_mul_of_nonneg_left (triple_power hx' he) (mul_nonneg hB.le hv))⟩

end OddZeta.GraphSieve
end

#lint+ docBlameThm
