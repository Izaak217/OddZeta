module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixMain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixQuarter · v3.0.0

Optional strict quarter cutoff for the rational search.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

/-- Filtering by a strict score cutoff keeps the least minimizer,
as soon as one witness beats the cutoff. This includes all ties. -/
theorem filter_best {s : Finset ℕ} {f : ℕ → ℚ} {w : ℚ} {m : ℕ}
    (hm : m ∈ s) (hw : f m < w) :
    leastBest (s.filter fun n => f n < w) f = leastBest s f := by
  let t := s.filter fun n => f n < w
  have he : (t.filter fun n => ∀ j ∈ t, f n ≤ f j) =
      (s.filter fun n => ∀ j ∈ s, f n ≤ f j) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn,hmin⟩ := mem_filter.mp hn
      obtain ⟨hs,hl⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨hs,fun j hj => ?_⟩
      by_cases hj' : f j < w
      · exact hmin j (mem_filter.mpr ⟨hj,hj'⟩)
      · exact hl.le.trans (le_of_not_gt hj')
    · intro hn
      obtain ⟨hn,hmin⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hn,(hmin m hm).trans_lt hw⟩,
        fun j hj => hmin j (mem_filter.mp hj).1⟩
  let best := fun u : Finset ℕ => if h : u.Nonempty then u.min' h else 0
  exact congrArg best he

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Optional stricter selector which first keeps only rows with every
rational error strictly below a quarter. -/
def quarterChoose (c : ι → Code) (G : Finset (Option ι × Option ι))
    (S : Finset Nat.Primes) (X D : ℕ) (P : ι → ℕ) : ℕ :=
  let v := trials c
  let s := candidates G S v (fun n i => testedDen (c i) n)
    (fun n i => testedCenter (c i) n) X D P
  leastBest (s.filter fun n => score v n < 1/4) (score v)

/-- Both components of the stricter output. -/
def quarterOutput (c : ι → Code) (G : Finset (Option ι × Option ι))
    (S : Finset Nat.Primes) (X D : ℕ) (P : ι → ℕ) : ℕ × (ι → ℤ) :=
  let n := quarterChoose c G S X D P
  (n,corrections (trials c) n)

variable {l : ι → Coordinate} {e : ι → Enclosure}

/-- Every row passing the strict quarter test is rounded correctly in
all sufficiently late blocks, whether or not it is a winner. -/
theorem quarter_sound (he : Encloses l e) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ Ico X (2*X), score (trials (program l e)) n < 1/4 →
      ∀ i, round (values l n i 0) = corrections (trials (program l e)) n i := by
  let v := trials (program l e)
  have hu := uniform_error (u := fun n i => values l n i 0) (v := v)
    (fun i => (he.trials_error i).weaken (by decide))
  filter_upwards [hu,eventually_gt_atTop (0:ℕ)] with X h hX
  intro n hn hc i
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hr : Witness.residual v n i < 1/4 :=
    lt_of_le_of_lt (le_sup' (Witness.residual v n) (mem_univ i)) hc
  have hr' : |(v n i:ℝ) - corrections v n i| < 1/4 := by
    simpa only [Witness.residual,Rat.cast_abs,Rat.cast_sub,Rat.cast_intCast,
      Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hr
  apply nearest
  apply lt_of_le_of_lt (abs_sub_le _ (v n i:ℝ) _) _
  have hb := (div_le_one (by positivity : 0 < (X:ℝ))).mpr hx
  linarith only [h n hn i,hr',hb]

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
