module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixReal
public import OddZeta.V3.OrdinaryMixSelect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixInteger · v3.0.0

Both infima and simultaneous balancing on integer blocks.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray

variable {ι : Type} [Fintype ι] [Nonempty ι]
    {G : Finset (Option ι × Option ι)} {v : ℕ → ι → ℚ}

/-- Both infima, a rationally selected witness and simultaneous heights,
assuming only order-two approximation of the initial phases. -/
theorem integer_with_trials (C : CoordinateSubspace) {l : ι → Coordinate}
    (hL : Periods l) (hi : InitialLI l)
    (he : ∀ i, Err 2 (fun n => values l n i 0 - (v n i:ℝ)))
    (S : Finset Nat.Primes) (hG : ∀ e ∈ G, e.1 ≠ e.2)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    Infima G S (values l) δ ε ∧
      Selected G S (values l) v (fun n i => denominator (l i) n)
        (fun n i => heightCenter (l i) n) (fun i => heightRate (l i)) δ ε := by
  suffices Selected G S (values l) v (fun n i => denominator (l i) n)
      (fun n i => heightCenter (l i) n) (fun i => heightRate (l i)) δ ε from
    ⟨this.infima,this⟩
  let κ := min (min (δ/2) 1) (ε/2)
  have hk : 0 < κ := lt_min (lt_min (half_pos hδ) one_pos) (half_pos hε)
  have hκ : κ ≤ ε/2 := min_le_right _ _
  have hd : κ < δ := lt_of_le_of_lt
    ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ)
  have hκ' : κ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hf := free_product C hL hi S
  let u := fun n i => values l n i 0
  let q := fun n i => denominator (l i) n
  let W := fun n i => heightCenter (l i) n
  have ha := OrdinaryMix.selected_graph (S := S) (u := u) (α := fun i => alpha (l i))
    (β := fun i => beta (l i)) (γ := fun i => gamma (l i))
    C (fun i => initial_expansion (l i)) hL.mem hi.round_ne he hi hG
    (OrdinaryMix.sparse l) hk hd hκ'
  have ht := height_transfer (W := W) (L := fun i => heightRate (l i))
    (fun i => Eventually.of_forall (heightCenter_pos (l i))) (fun i => heightCenter_limit (l i)) hε
  filter_upwards [eventually_gt_atTop (0:ℕ),ha,ht,hf.block hε,hf.block (half_pos hε)]
    with X hx hsel hheight hbot hbot'
  intro D hD P hP hc hM
  constructor
  · intro n hn e a hz hd hp
    have hb := hbot D P n hn e a hz hd hp
    exact ⟨hb,max_lower (fun i => abs_nonneg _) (div_nonneg (localMass_nonneg D P)
      (Nat.cast_nonneg X)) (by exact_mod_cast hx) hε hb⟩
  let n := select G S v q W X D P
  let a := corrections v n
  let E := fun i => |u n i - a i|
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  obtain ⟨hmem,ht⟩ := hsel D hD P hP hc hM
  obtain ⟨hI,hd,hparts,hgcd⟩ := mem_candidates.mp hmem
  have hr (i : ι) : round (u n i) = a i := (ht i).1
  have hE (i : ι) : distZ (u n i) = E i := by rw [distZ,hr]
  have hb : localMass D P/X * (X:ℝ)^(-(ε/2)) < ∏ i, E i :=
    hbot' D P n hI 0 a (fun i => (hparts i).1) hd (fun i => (hparts i).2.1)
  have hu (i : ι) : E i ≤ width (Fintype.card ι) (localMass D P) X κ :=
    (hE i).symm.le.trans (ht i).2
  have hpos (i : ι) : 0 ≤ E i := abs_nonneg _
  have hl' := every_lower hpos (localMass_nonneg D P) hx' hk hκ hb hu
  obtain ⟨hprod,hmax⟩ := both_upper hpos (localMass_nonneg D P) hx' hε
    (hκ.trans (half_le_self hε.le)) hu
  have hlower : localMass D P/X * (X:ℝ)^(-ε) < ∏ i, E i :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx' (neg_le_neg (half_le_self hε.le)))
      (div_nonneg (localMass_nonneg D P) (Nat.cast_nonneg _))) hb
  refine ⟨hI,hd,hgcd,hlower,hprod,fun i => ?_⟩
  obtain ⟨hz,hs',hband⟩ := hparts i
  exact ⟨(hr i).symm,hz,hs',hl' i,hmax i,hband,
    hheight n (mem_Ico.mp hI).1 i _ hband⟩

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
