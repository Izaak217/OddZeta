module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixHeights
public import OddZeta.V3.OrdinaryMixGraph
public import OddZeta.V3.OrdinaryMixLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixReal · v3.0.0

Both infima and simultaneous balancing on real blocks.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray Kernel PrimeLogs Real

variable {ι : Type} [Fintype ι] [Nonempty ι] {G : Finset (Option ι × Option ι)}
    {S : Finset Nat.Primes} {y : ℕ → ι → ℕ → ℝ}
    {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ} {α β γ L : ι → ℝ} {δ ε : ℝ}

/-- Real endpoints require excluding the last index of the rounded block.
All simultaneous local, graph and height conditions remain on one row. -/
theorem real_common (C : CoordinateSubspace)
    (h : ∀ i, Expansion (fun n => y n i 0) (α i) (β i) (γ i))
    (hα : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hz : ∀ i, ∀ᶠ n in atTop, round (y n i 0) ≠ 0)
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
  have ha := OrdinaryMix.interior_survivor C h hα hi hG S hs hk h₁ h₂
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr hz)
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


/-- For every sufficiently large real block the same initial row attains
the two upper rates with every coordinate balanced and every height test met.
The lower bounds hold for all delayed rows. -/
theorem real_joint (C : CoordinateSubspace) {l : ι → Coordinate}
    (hL : Periods l) (hi : InitialLI l) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    RealInfima G S (values l) δ ε ∧
      RealSelected G S (values l) (fun n i => denominator (l i) n)
        (fun n i => heightCenter (l i) n) (fun i => heightRate (l i)) δ ε := by
  have h := OrdinaryMix.real_common (y := values l)
    (α := fun i => alpha (l i)) (β := fun i => beta (l i))
    (γ := fun i => gamma (l i)) (L := fun i => heightRate (l i))
    C (fun i => initial_expansion (l i)) hL.mem hi.round_ne hi hG (OrdinaryMix.sparse l)
    (fun i => Eventually.of_forall (heightCenter_pos (l i))) (fun i => heightCenter_limit (l i))
    (free_product C hL hi S) hδ hε
  exact ⟨h.infima,h⟩

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
