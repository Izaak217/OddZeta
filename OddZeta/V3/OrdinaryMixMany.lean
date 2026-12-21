module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSurvivors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixMany · v3.0.0

Output certificates for the full surviving set. The sign of the grid
correction is transferred explicitly to the positive double grid.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray Real

variable {ι : Type} [Fintype ι] {l : ι → Coordinate} {A X ν δ ε : ℝ}
    {G : Finset (Option ι × Option ι)} {S : Finset Nat.Primes}
    {D n : ℕ} {P : ι → ℕ}

/-- The outer endpoint rounding never tightens the binary height test.
In particular the exact real budget is sufficient for the common output
certificate. -/
theorem budget_le_ceil (hx : 0 < X) :
    SingleRow.realBudget X ≤ Witness.budget ⌈X⌉₊ := by
  have h₂ : 1 < (2:ℝ) := by norm_num
  have hx' := Nat.le_ceil X
  have he : ⌈logb 2 X⌉₊ = ⌈logb 2 (⌈X⌉₊:ℝ)⌉₊ := by
    apply le_antisymm (Nat.ceil_mono (logb_le_logb_of_le h₂ hx hx'))
    rw [Nat.ceil_le,logb_le_iff_le_rpow h₂ (hx.trans_le hx'),Real.rpow_natCast]
    have h : X ≤ (2:ℝ)^⌈logb 2 X⌉₊ := by
      rw [← Real.rpow_natCast,← logb_le_iff_le_rpow h₂ hx]
      exact Nat.le_ceil _
    have h' : ⌈X⌉₊ ≤ 2^⌈logb 2 X⌉₊ :=
      Nat.ceil_le.mpr (by push_cast; exact h)
    exact_mod_cast h'
  rw [← SingleRow.realBudget_natCast]
  unfold SingleRow.realBudget
  rw [he]
  exact Nat.floor_mono (div_le_div_of_nonneg_right hx' (by positivity))

/-- The actual signed-grid fractions pass the exact real binary tests
for every integer correction and all the indicated delays on each survivor. -/
theorem survivor_signed (hx : 0 < X) (hn : n ∈ survivors G S l A X D P ν)
    {i : ι} {p : Nat.Primes} {k : {k : ℕ // 0 < k}} (hi : l i = .inl (p,k))
    (e : ℕ) (he : (e:ℝ) ≤ A*log X) (a : ℤ) :
    let q := (corrected (l i) n e a).den
    let W := heightCenter (l i) n
    let b := SingleRow.realBudget X
    W ≤ 2^b * q ∧ q ≤ 2^b * W := by
  have h := survivor_band hx hn hi e he ((-1)^n*a)
  rw [hi]
  simpa only [SingleRow.inBand,SingleRow.corrected_signed,
    Nat.sub_add_cancel p.property.pos,corrected,heightCenter] using h

/-- The same row passes every integer-budget test in the common certificate. -/
theorem survivor_common_band (hx : 1 ≤ X) (hA : 0 ≤ A)
    (hn : n ∈ survivors G S l A X D P ν) (i : ι) (a : ℤ) :
    band ⌈X⌉₊ (denominator (l i) n a) (heightCenter (l i) n) := by
  have hx' := zero_lt_one.trans_le hx
  have ht : 2^SingleRow.realBudget X ≤ (2:ℕ)^Witness.budget ⌈X⌉₊ :=
    Nat.pow_le_pow_right (by decide) (budget_le_ceil hx')
  rcases hi : l i with ⟨p,k⟩|x
  · have hb := survivor_signed hx' hn hi 0 (by simpa using mul_nonneg hA (log_nonneg hx)) a
    rw [hi] at hb
    exact ⟨hb.1.trans (Nat.mul_le_mul_right _ ht),hb.2.trans (Nat.mul_le_mul_right _ ht)⟩
  · exact ordinary_band _

variable [Nonempty ι]

/-- Every surviving row, with its unique initial nearest corrections,
meets the two extremal rates, the graph and the individual height bounds. -/
theorem survivor_certificate (C : CoordinateSubspace) (hL : Periods l) (hi : InitialLI l)
    (S : Finset Nat.Primes) (G : Finset (Option ι × Option ι)) (hA : 0 ≤ A)
    (hv : 0 < (Fintype.card ι:ℝ)*ν) (he : (Fintype.card ι:ℝ)*ν ≤ ε/2) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, ∀ P : ι → ℕ, ∀ n ∈ survivors G S l A X D P ν,
      Certificate G S l X D P ε (n,fun i => round (values l n i 0)) := by
  have hε : 0 < ε := by linarith only [hv,he]
  have hf := free_product C hL hi S
  have ht := height_transfer (W := fun n i => heightCenter (l i) n)
    (L := fun i => heightRate (l i)) (fun i => Eventually.of_forall (heightCenter_pos (l i)))
    (fun i => heightCenter_limit (l i)) hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr hi.round_ne)
  filter_upwards [eventually_ge_atTop (1:ℝ),ceil_top.eventually ht,
    eventually_ge_atTop (N:ℝ),block_lower hf hε,block_lower hf (half_pos hε)]
    with X hx hheight hxN hbot hbot'
  intro D P n hn
  obtain ⟨hl,hu,hd,hp,hgc⟩ := GraphSieve.mem_realRows.mp (mem_sdiff.mp hn).1
  let a := fun i => round (values l n i 0)
  let E := fun i => |values l n i 0 - a i|
  have hz : ∀ i, a i ≠ 0 := hN n (Nat.cast_le.mp (hxN.trans hl))
  have hlo := hbot D P n hl hu 0 a hz hd (fun i => (hp i).2)
  have hlo' := hbot' D P n hl hu 0 a hz hd (fun i => (hp i).2)
  have hpos (i : ι) : 0 ≤ E i := abs_nonneg _
  have hw (i : ι) : E i ≤ width (Fintype.card ι) (localMass D P) X ((Fintype.card ι:ℝ)*ν) := by
    have h : E i < radius (Fintype.card ι) (localMass D P) X ν := (hp i).1
    rw [radius_eq Fintype.card_pos (zero_lt_one.trans_le hx) (localMass_nonneg D P)] at h
    linarith only [h,hpos i]
  have hl' := every_lower hpos (localMass_nonneg D P) hx hv he hlo' hw
  obtain ⟨hprod,hmax⟩ := both_upper hpos (localMass_nonneg D P) hx hε
    (he.trans (half_le_self hε.le)) hw
  refine ⟨Nat.cast_pos.mp ((zero_lt_one.trans_le hx).trans_le hl),⟨hl,hu⟩,hd,hgc,
    ⟨hlo,hprod⟩,fun i => ?_⟩
  have hb := survivor_common_band hx hA hn i (a i)
  exact ⟨rfl,hz i,(hp i).2,hl' i,hmax i,hb,hheight n (Nat.ceil_le.mpr hl) i _ hb⟩

open GraphSieve

/-- A quantitative common selection on real blocks, uniform in every
compatible set of local parts. The count and all certificates refer to
the same explicit set of indices. -/
theorem many [DecidableEq ι] (C : CoordinateSubspace) (hL : Periods l) (hi : InitialLI l)
    (S : Finset Nat.Primes) (hG : ∀ e ∈ G, e.1 ≠ e.2) (hA : 0 ≤ A)
    (hv : 0 < (Fintype.card ι:ℝ)*ν) (hk : (Fintype.card ι:ℝ)*ν ≤ δ)
    (he : (Fintype.card ι:ℝ)*ν ≤ ε/2) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ X^(1-δ) →
          (partDensity S ^ (Fintype.card ι + 1) * graphFactor G S) / 2 *
            X^((Fintype.card ι:ℝ)*ν) < ((survivors G S l A X D P ν).card:ℝ) ∧
          ∀ n ∈ survivors G S l A X D P ν,
            Certificate G S l X D P ε (n,fun i => round (values l n i 0)) := by
  filter_upwards [survivor_count C hL hi S hG hA hv hk,
    survivor_certificate C hL hi S G hA hv he] with X h₁ h₂
  exact fun D hD P hP hc hM => ⟨h₁ D hD P hP hc hM,h₂ D P⟩

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
