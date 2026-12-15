module

import Batteries.Tactic.Lint
public import OddZeta.LocalApplications
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.WitnessCount · v0.3.1

The count comparison in §9.1. The graph estimate remains an explicit
input for nonempty edge sets. With no edges, it follows from the
existing exact-parts theorem without any graph sieve.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Witness

open Asym Curve Approx Kernel Filter Finset
open scoped Topology

variable {ι : Type}

/-- Edges can join two numerators or the common index and a numerator.
The index is represented by none. -/
def coprimeOn (G : Finset (Option ι × Option ι)) (n : ℕ) (m : ι → ℕ) : Prop :=
  ∀ e ∈ G, Nat.Coprime (e.1.elim n m) (e.2.elim n m)

/-- Exact parts, strict windows and all the specified coprimalities. -/
def graphRows (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (u : ℕ → ι → ℝ) (X D : ℕ) (P : ι → ℕ) (h : ι → ℝ) : Finset ℕ := by
  classical
  exact (exactRows S u X D P h).filter
    fun n => coprimeOn G n (fun i => (round (u n i)).natAbs)

/-- Every condition in the graph count on an integer block. -/
theorem mem_graphRows {G : Finset (Option ι × Option ι)} {S : Finset Nat.Primes}
    {u : ℕ → ι → ℝ} {X D n : ℕ} {P : ι → ℕ} {h : ι → ℝ} :
    n ∈ graphRows G S u X D P h ↔
      n ∈ Ico X (2*X) ∧ sPart S n = D ∧
      (∀ i, distZ (u n i) < h i ∧ sPart S (round (u n i)).natAbs = P i) ∧
      coprimeOn G n (fun i => (round (u n i)).natAbs) := by
  classical
  simp only [graphRows, mem_filter, mem_exactRows, mem_Ico, and_assoc]
  norm_cast

variable [Fintype ι]

/-- The volume without the density factors, before any choice of radii. -/
def volume (X D : ℕ) (P : ι → ℕ) (h : ι → ℝ) : ℝ :=
  (X:ℝ)/D * ∏ i, 2*h i/P i

/-- The precise positive-density discrepancy input used from the graph
theorem in §8.2. It includes uniformity over all widths and local parts. -/
def GraphCount (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (u : ℕ → ι → ℝ) : Prop :=
  ∃ ω : ℝ, 0 < ω ∧ ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
    coprimeOn G D P → ∀ h : ι → ℝ, (∀ i, 0 < h i ∧ h i ≤ 1/2) →
      |((graphRows G S u X D P h).card:ℝ) - ω * volume X D P h| ≤
        C * (X:ℝ)^η * (1 + (volume X D P h)^(1 - 1/((Fintype.card ι:ℝ)+1)))

variable {G : Finset (Option ι × Option ι)} {S : Finset Nat.Primes} {u : ℕ → ι → ℝ}

/-- For the empty graph there is no remaining sieve hypothesis. -/
theorem empty_count (hd : ExactDiscrepancy S u) : GraphCount ∅ S u := by
  refine ⟨partDensity S ^ (Fintype.card ι + 1), pow_pos (partDensity_pos S) _, ?_⟩
  intro η hη
  obtain ⟨C,hC,hE⟩ := hd η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hE] with X hX
  intro D hD P hP _ h hh
  have hv : 0 ≤ volume X D P h := by
    unfold volume
    exact mul_nonneg (by positivity) (prod_nonneg fun i _ =>
      div_nonneg (mul_nonneg (by norm_num) (hh i).1.le) (Nat.cast_nonneg _))
  have he : graphRows ∅ S u X D P h = exactRows S u X D P h := by
    classical
    ext n
    simp [graphRows,coprimeOn]
  rw [he]
  refine (hX D hD P hP h hh).trans ?_
  exact le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (Real.rpow_nonneg hv _))

/-- The common diameter. The parameter κ is d times the auxiliary
exponent in §9.1. -/
def width (d : ℕ) (M X κ : ℝ) : ℝ := (M/X * X^κ)^(1/(d:ℝ))

/-- The combined mass of supported positive parts is at least one. -/
theorem one_le_mass {D : ℕ} (hD : sPart S D = D) {P : ι → ℕ}
    (hP : ∀ i, sPart S (P i) = P i) : 1 ≤ localMass D P := by
  exact one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (hD ▸ sPart_pos S D : 1 ≤ D))
    (one_le_prod₀ (fun i _ => by exact_mod_cast (hP i ▸ sPart_pos S (P i) : 1 ≤ P i)))

/-- The admissibility cutoff gives positive radii at most one half. -/
theorem width_bounds {d : ℕ} {M X δ κ : ℝ} (hm : 1 ≤ M) (hx : 1 ≤ X)
    (hκ : κ ≤ δ) (hM : M ≤ X^(1-δ)) :
    0 < width d M X κ ∧ width d M X κ ≤ 1 := by
  have hx' := zero_lt_one.trans_le hx
  have hm' := zero_lt_one.trans_le hm
  have hbase : M/X * X^κ ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hx']
    calc
      _ ≤ X^(1-δ) * X^δ := mul_le_mul hM (Real.rpow_le_rpow_of_exponent_le hx hκ)
        (by positivity) (by positivity)
      _ = X := by rw [← Real.rpow_add hx',sub_add_cancel,Real.rpow_one]
  unfold width
  exact ⟨by positivity, Real.rpow_le_one (by positivity) hbase (by positivity)⟩

/-- A polynomial volume dominates the full graph error and any fixed
multiple of the fourth power of the logarithm. -/
theorem graph_margin {κ ω C : ℝ} (hκ : 0 < κ) (hω : 0 < ω) (hC : 0 < C)
    (K : ℝ) (d : ℕ) :
    let η := κ / ((d:ℝ)+1) / 2
    ∀ᶠ X : ℝ in atTop,
      K * (Real.log X)^4 + C * X^η * (1 + (X^κ)^(1 - 1/((d:ℝ)+1))) < ω * X^κ := by
  let η := κ / ((d:ℝ)+1) / 2
  have hη : 0 < η := by unfold η; positivity
  let a := 1 - 1/((d:ℝ)+1)
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one (by positivity :
    (0:ℝ) < d+1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hlim := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ) hκ).const_mul_left K
  filter_upwards [eventually_ge_atTop (1:ℝ), hlim.def (by positivity : 0 < ω/4),
    (tendsto_rpow_atTop hη).eventually (eventually_gt_atTop (4*C/ω))] with X hx hl hh
  have hx' := zero_lt_one.trans_le hx
  simp only [Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx'.le κ)] at hl
  have hp := (le_abs_self _).trans hl
  have hpow : 1 ≤ (X^κ)^a := Real.one_le_rpow (Real.one_le_rpow hx hκ.le) ha
  have ht : C * X^η * (1+(X^κ)^a) < ω/2 * X^κ := by
    calc
      _ ≤ C * X^η * (2*(X^κ)^a) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (4*C) * (X^η * (X^κ)^a / 2) := by ring
      _ < X^η * ω * (X^η * (X^κ)^a / 2) :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ hω).mp hh) (by positivity)
      _ = ω/2 * X^κ := by
        rw [← Real.rpow_mul hx'.le]
        have he : η + (η + κ*a) = κ := by unfold η a; ring
        rw [show X^η * ω * (X^η * X^(κ*a) / 2) =
          ω/2 * (X^η * (X^η * X^(κ*a))) by ring,
          ← Real.rpow_add hx', ← Real.rpow_add hx', he]
  change K * (Real.log X)^4 + C * X^η * (1+(X^κ)^a) < ω * X^κ
  linarith only [ht,hp,mul_pos hω (Real.rpow_pos_of_pos hx' κ)]

variable [Nonempty ι]

/-- The common windows have volume exactly X to the power κ. -/
theorem power_volume {X D : ℕ} (hx : 0 < X) (hD : sPart S D = D)
    {P : ι → ℕ} (hP : ∀ i, sPart S (P i) = P i) (κ : ℝ) :
    volume X D P (fun _ => width (Fintype.card ι) (localMass D P) X κ/2) = (X:ℝ)^κ := by
  have hp : 0 < ∏ i, (P i:ℝ) :=
    prod_pos fun i _ => Nat.cast_pos.mpr (hP i ▸ sPart_pos S _)
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (hD ▸ sPart_pos S _)
  unfold volume width localMass
  simp only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    prod_div_distrib, prod_const, card_univ, one_div]
  rw [Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]
  field_simp

/-- Before applying any denominator test there are more candidate rows
than any prescribed multiple of log to the fourth power. -/
theorem GraphCount.abundant (hg : GraphCount G S u) {δ κ : ℝ} (hκ : 0 < κ)
    (hk : κ ≤ δ) (K : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) →
        K * (Real.log X)^4 <
          ((graphRows G S u X D P
            (fun _ => width (Fintype.card ι) (localMass D P) X κ/2)).card:ℝ) := by
  obtain ⟨ω,hω,h⟩ := hg
  obtain ⟨C,hC,hE⟩ := h (κ / ((Fintype.card ι:ℝ)+1) / 2) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ), hE, tendsto_natCast_atTop_atTop.eventually
    (graph_margin hκ hω hC K (Fintype.card ι))] with X hx he ht
  intro D hD P hP hc hM
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hb := width_bounds (d := Fintype.card ι) (one_le_mass hD hP) hx' hk hM
  have hs := he D hD P hP hc
    (fun _ => width (Fintype.card ι) (localMass D P) X κ/2)
    (fun _ => ⟨half_pos hb.1,by linarith only [hb.2]⟩)
  rw [power_volume hx hD hP] at hs
  linarith only [ht,(abs_le.mp hs).1]

/-- The integer tolerance in the rational selection procedure. -/
def budget (X : ℕ) : ℕ := X / Nat.clog 2 X

/-- The denominator lies within a prescribed power of two of its center.
This predicate is decidable using integers alone. -/
abbrev band (X q W : ℕ) : Prop :=
  W ≤ 2^budget X * q ∧ q ≤ 2^budget X * W

/-- The exceptional rows for one coordinate, using its nearest correction. -/
def rejected (u : ℕ → ι → ℝ) (q : ℕ → ι → ℤ → ℕ) (W : ℕ → ι → ℕ)
    (X : ℕ) (i : ι) : Finset ℕ :=
  (Ico X (2*X)).filter fun n => ¬ band X (q n i (round (u n i))) (W n i)

/-- The input needed from the single-row estimate for each coordinate.
For an ordinary coordinate one can take q = W = 1. -/
def Sparse (u : ℕ → ι → ℝ) (q : ℕ → ι → ℤ → ℕ) (W : ℕ → ι → ℕ) : Prop :=
  ∀ i, ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
    ((rejected u q W X i).card:ℝ) ≤ K * (Real.log X)^4

variable {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ}

omit [Nonempty ι] in
/-- The union of all the exceptional sets has the same logarithmic bound. -/
theorem Sparse.union (hs : Sparse u q W) :
    ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      ((univ.biUnion (rejected u q W X)).card:ℝ) ≤ K * (Real.log X)^4 := by
  choose K hK using hs
  refine ⟨∑ i, K i,?_⟩
  filter_upwards [eventually_all.mpr hK] with X hX
  rw [sum_mul]
  have hb : (univ.biUnion (rejected u q W X)).card ≤ ∑ i, (rejected u q W X i).card :=
    card_biUnion_le
  have ht := Nat.cast_le (α := ℝ) |>.mpr hb
  rw [Nat.cast_sum] at ht
  exact ht.trans (sum_le_sum fun i _ => hX i)

/-- One and the same row satisfies all local constraints, all error
windows and all integer denominator tests. -/
theorem GraphCount.survivor (hg : GraphCount G S u) (hs : Sparse u q W)
    {δ κ : ℝ} (hκ : 0 < κ) (hk : κ ≤ δ) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) →
        ∃ n ∈ graphRows G S u X D P
          (fun _ => width (Fintype.card ι) (localMass D P) X κ/2),
          ∀ i, band X (q n i (round (u n i))) (W n i) := by
  obtain ⟨K,hK⟩ := hs.union
  filter_upwards [hg.abundant hκ hk K, hK] with X ha hb
  intro D hD P hP hc hM
  obtain ⟨n,hn,hout⟩ := exists_mem_notMem_of_card_lt_card
    (Nat.cast_lt.mp (hb.trans_lt (ha D hD P hP hc hM)))
  refine ⟨n,hn,fun i => ?_⟩
  by_contra he
  exact hout (mem_biUnion.mpr ⟨i,mem_univ i,
    mem_filter.mpr ⟨(mem_graphRows.mp hn).1, he⟩⟩)

end OddZeta.Witness
end

#lint+ docBlameThm
