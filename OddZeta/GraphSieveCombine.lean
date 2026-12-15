module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveSteps
public import OddZeta.GraphSieveAnalytic
public import OddZeta.GraphSieveCut
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveCombine · v0.3.1

Uniform graph discrepancy for the polynomial-volume range.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Witness Filter
open scoped Topology

/-- Converting the finite sieve error into the target volume exponent.
The first factor X to the power a absorbs the determinant budget and
the second absorbs the small loss in the tree. -/
theorem length_cost {R V B M E a : ℝ} {X L r : ℕ}
    (hx : 0 < X) (ha : 0 < a) (hL : 0 < L) (hl : L ≤ X)
    (hv : 0 ≤ V) (hb : 0 ≤ B)
    (hp : V ≤ 2 * (L:ℝ) * (X:ℝ)^(2*a) * V^(1-1/(r:ℝ)))
    (hr : R ≤ (X:ℝ)^a)
    (he : E * L ≤ B * V * (L:ℝ)^a * R * Real.exp M) :
    E ≤ (2 * B * Real.exp M) * (X:ℝ)^(4*a) * V^(1-1/(r:ℝ)) := by
  have hx' : (0:ℝ) < X := by positivity
  have ht := Real.rpow_le_rpow (Nat.cast_nonneg L) (Nat.cast_le.mpr hl) ha.le
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hL)
  refine he.trans ?_
  calc
    _ ≤ B * V * (L:ℝ)^a * (X:ℝ)^a * Real.exp M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)
    _ ≤ B*(2 * (L:ℝ) * (X:ℝ)^(2*a) * V^(1-1/(r:ℝ))) *
        (X:ℝ)^a * (X:ℝ)^a * Real.exp M := by gcongr
    _ = _ := by
      rw [show 4*a = 2*a+a+a by ring,Real.rpow_add hx',Real.rpow_add hx']
      ring

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {α β : ι → ℝ} {u : ℕ → ι → ℝ} {G : Finset (Option ι × Option ι)} {a : ℝ}

/-- The discrepancy relative to the unsifted count in the range where
the contracted windows have polynomial volume. -/
theorem large_fixed (H : CoordinateSubspace) (S : Finset Nat.Primes)
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n + β i)))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop,
      ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
      coprimeOn G D P → ∀ h : ι → ℝ, (∀ i, 0 < h i ∧ h i ≤ 1/2) →
      (X:ℝ)^(2*a) ≤ volume X D P h →
      |((graphRows G S u X D P h).card:ℝ) - graphFactor G S * (exactRows S u X D P h).card| ≤
        B * (X:ℝ)^(4*a) * (volume X D P h)^(1 - 1/((Fintype.card ι:ℝ)+1)) := by
  classical
  have hr (T : Finset Nat.Primes) : ResidueDiscrepancy T (fun n i => α i*n) :=
    residue_discrepancy H T (b := 0) hF hi _ (fun _ => by simpa using Err.zero 1)
  obtain ⟨C,hC,hpack⟩ := packing_uniform S (hr S) ha
  have hstep := short_steps S (hr _) ha
  let s := Fintype.card (Directions ι)
  let B := faceCost ι C
  have hb : 0 < B := by unfold B faceCost; positivity
  refine ⟨2*B*Real.exp (mass G a),by positivity,?_⟩
  have hα : ∀ᶠ X : ℕ in atTop, ∀ i, 2*|α i| + |β i| + 1 ≤ X :=
    eventually_all.mpr fun _ => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hα, hstep, displacement hu ha, nonzero hi hu, cost_power G.card s (mass G a) ha,
    eventually_ge_atTop (2*s+1),eventually_ge_atTop (2:ℕ),
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop ha).eventually
      (eventually_ge_atTop 2))] with X hxα hs hd hn hcost hxs hx hxa
  intro D hD P hP hc h hh hv
  have hx' : 0 < X := by omega
  have hx₂ : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hcard : 2 ≤ Fintype.card (Option ι) := by
    rw [Fintype.card_option]
    exact Nat.succ_le_succ Fintype.card_pos
  obtain ⟨hv₀,hv₁,hv₂⟩ := volume_limits X hD hP hh
  obtain ⟨L,hL,hl,hv',hfinal⟩ := choose_length hcard (by exact_mod_cast hx') ha hv hv₁
  have hl' : L ≤ X := (Nat.le_self_pow (by decide) L).trans hl
  have hm := size_margins Fintype.card_pos hxa hL hv'
  have hm' : (X:ℝ)^a ≤ volume X D P h / L := by linarith
  have he := perturb_small hx' hL hm hv₂ hd
  have hw := actual_window hx' hD hP hh hn he
  obtain ⟨A,hA,hspan⟩ := hs D hD P hP h hh L hL hl hv'
  have hsmall (i : ι) := (hh i).2
  have hp := hpack X hx' D hD P hP h hsmall L hm'
  have hw' (l : Option ι) : 0 < widths X h l := by
    cases l with
    | none => exact Nat.cast_pos.mpr hx'
    | some i => exact (hh i).1
  have ht := hw.lattice hA hL hw' hC hp hspan hxs hl' (hA.row_size hx₂ hL hh hxα)
    (fun z hz => hw.row_size hx₂ hL hh hxα hz (by
      obtain ⟨hl₁,hl₂,_⟩ := (mem_rows hsmall).mp hz
      rw [abs_of_nonneg ((Nat.cast_nonneg X).trans hl₁)]
      exact hl₂.le)) G
  have hmask (p : Nat.Primes) (hps : p ∉ S) (l : Option ι) :
      ¬ p.val ∣ mask S D P l := by
    cases l with
    | none => exact protected_unit (Subset.refl S) hD hps
    | some i => exact protected_unit (Subset.refl S) (hP i) hps
  have hbound := all_primes hG ha ha' hL ht hmask (rows_local hx' hn hsmall hc)
  rw [survivors_card,rows_card] at hbound
  have hres := length_cost hx' ha hL hl' hv₀ hb.le hfinal hcost hbound
  simpa only [Fintype.card_option,Nat.cast_add,Nat.cast_one] using hres

end OddZeta.GraphSieve
end

#lint+ docBlameThm
