module

import Batteries.Tactic.Lint
public import OddZeta.WitnessSelect
public import OddZeta.WitnessHeight
public import OddZeta.WitnessBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.Witness · v0.3.1

The common index in §9.1. All lower bounds range over every admissible
choice of delays and nonzero corrections. The upper estimates and
the individual heights use one specified row of the initial phases.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Witness

open Asym Curve Approx Kernel Filter Finset
open scoped Topology

variable {ι : Type} [Fintype ι] [Nonempty ι]
    {G : Finset (Option ι × Option ι)} {S : Finset Nat.Primes}
    {u : ℕ → ι → ℝ} {y : ℕ → ι → ℕ → ℝ}
    {v : ℕ → ι → ℚ} {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ}
    {α β γ L : ι → ℝ}

/-- The conclusion on the single row, in epsilon form. The row and its
signed integers come from one deterministic finite rational computation.
Ordinary coordinates may use the constant height test q = W = 1, L = 0. -/
def CommonRow (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (u : ℕ → ι → ℝ) (v : ℕ → ι → ℚ) (q : ℕ → ι → ℤ → ℕ) (W : ℕ → ι → ℕ)
    (L : ι → ℝ) (X D : ℕ) (P : ι → ℕ) (ε : ℝ) : Prop :=
  let n := select G S v q W X D P
  let a := corrections v n
  let M := localMass D P
  let E := fun i => |u n i - a i|
  n ∈ Ico X (2*X) ∧ sPart S n = D ∧
    coprimeOn G n (fun i => (a i).natAbs) ∧
    M/X * (X:ℝ)^(-ε) < (∏ i, E i) ∧ (∏ i, E i) ≤ M/X * (X:ℝ)^ε ∧
    ∀ i, a i = round (u n i) ∧ a i ≠ 0 ∧ sPart S (a i).natAbs = P i ∧
      (M/X)^(1/(Fintype.card ι:ℝ)) * (X:ℝ)^(-ε) < E i ∧
      E i ≤ (M/X)^(1/(Fintype.card ι:ℝ)) * (X:ℝ)^ε ∧
      band X (q n i (a i)) (W n i) ∧ 0 < q n i (a i) ∧
      |Real.log (q n i (a i))/n - L i| < ε

/-- Simultaneous upper bounds, coordinatewise sharpness and the heights
of the selected row use only initial phases. No free-delay lower bound
is needed for this conclusion. -/
theorem initial (C : CoordinateSubspace)
    (h : ∀ i, PhaseData (fun n => u n i) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (he : ∀ i, Err 2 (fun n => u n i - (v n i:ℝ)))
    (hg : GraphCount G S u) (hs : Sparse u q W)
    (hw : ∀ i, ∀ᶠ n in atTop, 0 < W n i)
    (hl : ∀ i, Tendsto (fun n => Real.log (W n i) / n) atTop (𝓝 (L i)))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) → CommonRow G S u v q W L X D P ε := by
  let κ := min δ (ε/2)
  have hk : 0 < κ := lt_min hδ (half_pos hε)
  have hκ : κ ≤ ε/2 := min_le_right _ _
  have hp : LocalProductLower S u :=
    local_product_lower C (fun i n => u n i) h hi S
  filter_upwards [eventually_gt_atTop (0:ℕ),
    selected C h he hg hs hk (min_le_left _ _), height_transfer hw hl hε,
    tendsto_natCast_atTop_atTop.eventually (hp.minimum_lower (half_pos hε))]
    with X hx hsel hheight hbot
  intro D hD P hP hc hM
  let n := select G S v q W X D P
  let a := corrections v n
  let E := fun i => |u n i - a i|
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  obtain ⟨hmem,ht⟩ := hsel D hD P hP hc hM
  obtain ⟨hI,hd,hparts,hgcd⟩ := mem_candidates.mp hmem
  have hr (i : ι) : round (u n i) = a i := (ht i).1
  have hE (i : ι) : distZ (u n i) = E i := by rw [distZ,hr]
  have hrow : HasParts S u X D P n := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hI
    refine ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,hd,fun i => ?_⟩
    rw [hr]
    exact (hparts i).2.1
  have hb := hbot D P n hrow
  simp only [hE] at hb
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

/-- Both extremal exponents of Theorem 1.1, including the common rational
selector, all exact parts, the specified coprimalities and the retained
heights. The lower assertions are stronger than necessary because they
do not impose coprimalities. They use the pointwise free-delay input.
The graph discrepancy, the exceptional count and the limiting centers
are separate explicit hypotheses. -/
theorem common (C : CoordinateSubspace)
    (h : ∀ i, PhaseData (fun n => y n i 0) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (he : ∀ i, Err 2 (fun n => y n i 0 - (v n i:ℝ)))
    (hg : GraphCount G S (fun n i => y n i 0))
    (hs : Sparse (fun n i => y n i 0) q W)
    (hw : ∀ i, ∀ᶠ n in atTop, 0 < W n i)
    (hl : ∀ i, Tendsto (fun n => Real.log (W n i) / n) atTop (𝓝 (L i)))
    (hf : FreeProduct S y) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) →
        (∀ n ∈ Ico X (2*X), ∀ (e : ι → ℕ) (a : ι → ℤ),
          (∀ i, a i ≠ 0) → sPart S n = D → (∀ i, sPart S (a i).natAbs = P i) →
            localMass D P/X * (X:ℝ)^(-ε) < (∏ i, |y n i (e i) - a i|) ∧
            ∃ i, (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * (X:ℝ)^(-ε) <
              |y n i (e i) - a i|) ∧
        CommonRow G S (fun n i => y n i 0) v q W L X D P ε := by
  filter_upwards [eventually_gt_atTop (0:ℕ),hf.block hε,
    initial C h hi he hg hs hw hl hδ hε] with X hx hbot htop
  intro D hD P hP hc hM
  refine ⟨?_,htop D hD P hP hc hM⟩
  intro n hn e a hz hd hp
  have hb := hbot D P n hn e a hz hd hp
  exact ⟨hb,max_lower (fun i => abs_nonneg _) (div_nonneg (localMass_nonneg D P)
    (Nat.cast_nonneg X)) (by exact_mod_cast hx) hε hb⟩

/-- No graph or denominator hypotheses are needed to compute the common
sharp initial row without supplemental edge and height tests. -/
theorem basic (C : CoordinateSubspace) (S : Finset Nat.Primes)
    (h : ∀ i, PhaseData (fun n => u n i) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (he : ∀ i, Err 2 (fun n => u n i - (v n i:ℝ)))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
        localMass D P ≤ (X:ℝ)^(1-δ) →
        CommonRow ∅ S u v (fun _ _ _ => 1) (fun _ _ => 1) (fun _ => 0) X D P ε := by
  have hg := empty_count (local_estimates C S u h hi).2.1
  have hw : ∀ _ : ι, ∀ᶠ _ : ℕ in atTop, 0 < (1:ℕ) :=
    fun _ => Eventually.of_forall fun _ => one_pos
  filter_upwards [initial (L := fun _ => 0) C h hi he hg (ordinary_sparse u) hw
    (fun _ => by simp)
    hδ hε] with X hX
  intro D hD P hP hM
  exact hX D hD P hP (by simp [coprimeOn]) hM

end OddZeta.Witness
end

#lint+ docBlameThm
