module

import Batteries.Tactic.Lint
public import OddZeta.SingleRowAllDelays
public import OddZeta.V3.OrdinaryMixCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixSurvivors · v3.0.0

A simultaneous count on the literal real dyadic intervals after removing
bad heights, even if all integer corrections at all logarithmic delays
must pass the exact binary tests.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open GraphSieve SingleRow Real

/-- At zero delay the exclusion costs the fourth power of log.
Allowing a logarithmic range costs one more power. -/
def lossPower (A : ℝ) : ℕ := if A = 0 then 4 else 5

/-- An exceptional set that covers every integer correction of one grid.
Ordinary coordinates require no height sieve. -/
def badRows (A X : ℝ) : Coordinate → Finset ℕ
  | .inl (p,k) => delayRows k.val (p.val-1) (realBudget X) A X
  | .inr _ => ∅

/-- Uniform cardinality estimate for one coordinate on a real block. -/
theorem badRows_card {A : ℝ} (hA : 0 ≤ A) (a : Coordinate) :
    ∃ K : ℝ, ∀ᶠ X : ℝ in atTop,
      ((badRows A X a).card:ℝ) ≤ K * (log X)^lossPower A := by
  rcases a with ⟨p,k⟩|x
  · obtain ⟨K,_,h⟩ := band_counts k.property (Asym.Ray.prev_pos p) hA
    refine ⟨K*(A+1),?_⟩
    filter_upwards [h,eventually_ge_atTop (1:ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop (6:ℝ))] with X hX hx hl
    obtain ⟨h₁,h₂⟩ := hX _ (real_binary_width hx hl)
    by_cases hA' : A = 0
    · subst A
      simpa [badRows,delayRows,lossPower] using h₁ 0 (by simp)
    simpa only [badRows,lossPower,ite_eq_right hA'] using h₂
  · exact ⟨0,Eventually.of_forall (fun X => by simp [badRows])⟩

variable {ι : Type} [Fintype ι] {l : ι → Coordinate} {A X ν δ : ℝ}
    {G : Finset (Option ι × Option ι)} {S : Finset Nat.Primes}
    {D n : ℕ} {P : ι → ℕ}

/-- A single exceptional set works simultaneously for the entire family,
independently of the prescribed parts and graph. -/
theorem bad_union (hA : 0 ≤ A) (l : ι → Coordinate) :
    ∃ K : ℝ, ∀ᶠ X : ℝ in atTop,
      ((univ.biUnion (fun i => badRows A X (l i))).card:ℝ) ≤ K * (log X)^lossPower A := by
  choose K hK using fun i => badRows_card hA (l i)
  refine ⟨∑ i, K i,?_⟩
  filter_upwards [eventually_all.mpr hK] with X hX
  have hb : (univ.biUnion fun i => badRows A X (l i)).card ≤ ∑ i, (badRows A X (l i)).card :=
    card_biUnion_le
  have ht := Nat.cast_le (α := ℝ) |>.mpr hb
  rw [Nat.cast_sum] at ht
  rw [sum_mul]
  exact ht.trans (sum_le_sum fun i _ => hX i)

/-- The surviving graph rows at the target radii. -/
def survivors (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (l : ι → Coordinate) (A X : ℝ) (D : ℕ) (P : ι → ℕ) (ν : ℝ) : Finset ℕ :=
  realRows G S (fun n i => values l n i 0) X D P
    (fun _ => radius (Fintype.card ι) (localMass D P) X ν) \
  univ.biUnion (fun i => badRows A X (l i))

/-- All delay and correction tests on any chosen polynomial coordinate.
The real budget uses the exact ceiling of the base-two logarithm. -/
theorem survivor_band (hx : 0 < X) (hn : n ∈ survivors G S l A X D P ν)
    {i : ι} {p : Nat.Primes} {k : {k : ℕ // 0 < k}} (hi : l i = .inl (p,k)) :
    ∀ e : ℕ, (e:ℝ) ≤ A*log X → ∀ a : ℤ,
      inBand k.val (p.val-1) e (realBudget X) n a := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hn
  obtain ⟨hl,hu,_⟩ := mem_realRows.mp h₁
  have hb : n ∉ badRows A X (l i) :=
    fun h => h₂ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  rw [hi] at hb
  exact delayRows_spec (Asym.Ray.prev_pos p) hx (mem_realInterval.mpr ⟨hl,hu⟩) hb

variable [Nonempty ι] [DecidableEq ι]

/-- A positive fraction of the main term survives the joint test for
every correction throughout the chosen delay range, including zero. -/
theorem survivor_count (C : CoordinateSubspace) (hL : Periods l) (hi : InitialLI l)
    (S : Finset Nat.Primes) (hG : ∀ e ∈ G, e.1 ≠ e.2) (hA : 0 ≤ A)
    (hv : 0 < (Fintype.card ι:ℝ)*ν) (hk : (Fintype.card ι:ℝ)*ν ≤ δ) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ X^(1-δ) →
          (partDensity S ^ (Fintype.card ι + 1) * graphFactor G S) / 2 *
            X^((Fintype.card ι:ℝ)*ν) < ((survivors G S l A X D P ν).card:ℝ) := by
  obtain ⟨K,hK⟩ := bad_union hA l
  filter_upwards [hK,candidate_count C hL hi S hG hv hk K (lossPower A)]
    with X hb hX
  intro D hD P hP hc hM
  let T := realRows G S (fun n i => values l n i 0) X D P
    (fun _ => radius (Fintype.card ι) (localMass D P) X ν)
  let U := univ.biUnion (fun i => badRows A X (l i))
  have ht : T ⊆ (T \ U) ∪ U := by
    intro n hn
    by_cases hu : n ∈ U
    · exact mem_union_right _ hu
    exact mem_union_left _ (mem_sdiff.mpr ⟨hn,hu⟩)
  have h₀ : (T.card:ℝ) ≤ (survivors G S l A X D P ν).card + (U.card:ℝ) := by
    exact_mod_cast (card_le_card ht).trans (card_union_le _ _)
  linarith only [h₀,hb,hX D hD P hP hc hM]

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
