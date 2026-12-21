module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixQuarter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixCutoff · v3.0.0

Uniform eventual equality of the two prescribed finite searches.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

variable {ι : Type} [Fintype ι] [Nonempty ι]
    {G : Finset (Option ι × Option ι)} {l : ι → Coordinate}
    {e : ι → Enclosure} {δ ε : ℝ}

/-- A uniform small-score test for the actual minimizer implies identical
outputs of the two versions, including at a tie. -/
theorem output_eq_of_score (c : ι → Code) (S : Finset Nat.Primes)
    {X D : ℕ} {P : ι → ℕ}
    (h : score (trials c) (output c G S X D P).1 < 1/4) :
    quarterOutput c G S X D P = output c G S X D P := by
  let s := candidates G S (trials c) (fun n i => testedDen (c i) n)
    (fun n i => testedCenter (c i) n) X D P
  let f := score (trials c)
  have he : quarterChoose c G S X D P = choose c G S X D P := by
    change leastBest (s.filter fun n => f n < 1/4) f = leastBest s f
    by_cases hs : s.Nonempty
    · exact filter_best (leastBest_spec hs f).1 h
    · rw [not_nonempty_iff_eq_empty.mp hs,filter_empty]
  rw [quarterOutput,output,he]

/-- The optional quarter filter agrees identically with the manuscript
search for all sufficiently late compatible blocks. -/
theorem quarter_eq (C : CoordinateSubspace) (hL : Periods l) (hi : InitialLI l)
    (he : Encloses l e) (S : Finset Nat.Primes)
    (hG : ∀ z ∈ G, z.1 ≠ z.2) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) →
          quarterOutput (program l e) G S X D P = output (program l e) G S X D P := by
  let c := program l e
  let v := trials c
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let η := δ*(1/d)/2
  have hη : 0 < η := by unfold η; positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-η)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop
  have hu := uniform_error (u := fun n i => values l n i 0) (v := v)
    (fun i => (he.trials_error i).weaken (by decide))
  filter_upwards [computed_rows C hL hi he S hG hδ hη,hu,
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
    eventually_ge_atTop (2:ℕ)] with X h he' hsmall hX
  intro D hD P hP hc hM
  apply output_eq_of_score
  let z := output c G S X D P
  have hz : Certificate G S l X D P η z := h D hD P hP hc hM
  have hI : z.1 ∈ Ico X (2*X) :=
    mem_Ico.mpr ⟨Nat.cast_le.mp hz.block.1,by exact_mod_cast hz.block.2⟩
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx' : 0 < (X:ℝ) := by linarith
  have hw : (localMass D P/X)^(1/d) * (X:ℝ)^η ≤ (X:ℝ)^(-η) := by
    apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (div_nonneg (localMass_nonneg D P) hx'.le)
      (div_le_div_of_nonneg_right hM hx'.le) (by positivity))
      (Real.rpow_nonneg hx'.le η)).trans
    rw [← Real.rpow_sub_one hx'.ne',← Real.rpow_mul hx'.le,← Real.rpow_add hx']
    exact le_of_eq (congrArg (fun a : ℝ => (X:ℝ)^a) (by unfold η; ring))
  obtain ⟨i,hi'⟩ := score_attained v z.1
  change score v z.1 < 1/4
  rw [hi']
  apply (Rat.cast_lt (K := ℝ)).mp
  rw [Witness.residual]
  push_cast
  have hl : |values l z.1 i 0 - z.2 i| < 1/8 :=
    (hz.coordinate i).2.2.2.2.1.trans_lt (hw.trans_lt hsmall)
  have hr := he' z.1 hI i
  rw [abs_sub_comm] at hr
  have hr' : 1/(X:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hx
  change |(v z.1 i:ℝ) - z.2 i| < 1/4
  exact lt_of_le_of_lt (abs_sub_le _ (values l z.1 i 0) _) (by linarith only [hr,hr',hl])

/-- Consequently both selectors produce the same joint certificate, with
no dependence of the search on the requested exponent loss. -/
theorem quarter_rows (C : CoordinateSubspace) (hL : Periods l) (hi : InitialLI l)
    (he : Encloses l e) (S : Finset Nat.Primes)
    (hG : ∀ z ∈ G, z.1 ≠ z.2) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) →
          Certificate G S l X D P ε (quarterOutput (program l e) G S X D P) := by
  filter_upwards [quarter_eq C hL hi he S hG hδ,computed_rows C hL hi he S hG hδ hε]
    with X heq h
  intro D hD P hP hc hM
  rw [heq D hD P hP hc hM]
  exact h D hD P hP hc hM

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
