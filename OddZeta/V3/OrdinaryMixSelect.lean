module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixSelect · v3.0.0

Selecting a single rationally computed row from the surviving witnesses.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

variable {ι : Type} [Fintype ι] [Nonempty ι]
    {G : Finset (Option ι × Option ι)} {S : Finset Nat.Primes}
    {u : ℕ → ι → ℝ} {y : ℕ → ι → ℕ → ℝ}
    {v : ℕ → ι → ℚ} {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ}
    {α β γ L : ι → ℝ}

/-- For each loss the same deterministic search attains the common width
on all sufficiently large blocks. Neither the search nor its filters depend
on κ, the real phases, or the constants of the counting estimates. -/
theorem selected_graph (C : CoordinateSubspace)
    (h : ∀ i, Expansion (fun n => u n i) (α i) (β i) (γ i))
    (hα : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hz : ∀ i, ∀ᶠ n in atTop, round (u n i) ≠ 0)
    (he : ∀ i, Err 2 (fun n => u n i - (v n i:ℝ)))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hs : Sparse u q W) {δ κ : ℝ}
    (hκ : 0 < κ) (hk : κ < δ) (hk' : κ ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) →
        let n := select G S v q W X D P
        n ∈ candidates G S v q W X D P ∧ ∀ i,
          round (u n i) = corrections v n i ∧
          distZ (u n i) ≤ width (Fintype.card ι) (localMass D P) X κ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr hz)
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop N,uniform_error he,
    small_width (d := Fintype.card ι) Fintype.card_ne_zero hk,
    OrdinaryMix.interior_survivor C h hα hi hG S hs hκ hk.le hk'] with X hx hN' ht hs' ha
  intro D hD P hP hc hM
  let t := width (Fintype.card ι) (localMass D P) X κ
  have hf : 1/(X:ℝ) ≤ t := width_floor Fintype.card_ne_zero
    (one_le_mass hD hP) (by exact_mod_cast hx) hκ
  have hw : t < 1/4 := hs' _ (one_le_mass hD hP) hM
  have he' : ∀ n ∈ Ico X (2*X), ∀ i, |u n i - (v n i:ℝ)| ≤ t/4 :=
    fun n hn i => (ht n hn i).trans (div_le_div_of_nonneg_right hf (by norm_num))
  obtain ⟨m,hm,_,hb⟩ := ha D hD P hP hc hM
  obtain ⟨hI,hpart,hd,hgcd⟩ := mem_graphRows.mp hm
  have hm' (i : ι) := comparator hw (he' m hI i) (hd i).1
  have hr (i : ι) : round (u m i) = corrections v m i := (hm' i).1
  have hcan : m ∈ candidates G S v q W X D P := by
    refine mem_candidates.mpr ⟨hI,hpart,fun i => ?_,?_⟩
    · rw [← hr i]
      exact ⟨hN m (hN'.trans (mem_Ico.mp hI).1) i,(hd i).2,hb i⟩
    · simpa only [hr] using hgcd
  obtain ⟨hn,hu⟩ := select_spec hcan (fun i => (hm' i).2)
  exact ⟨hn,fun i => minimizer hw (he' _ (mem_candidates.mp hn).1 i) (hu i)⟩

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
