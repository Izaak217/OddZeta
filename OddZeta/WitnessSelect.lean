module

import Batteries.Tactic.Lint
public import OddZeta.WitnessPhase
public import OddZeta.WitnessCount
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.WitnessSelect · v0.3.1

Deterministic selection for §9.1 of the paper. The search sees only integer
and rational data. In particular, its definition takes no auxiliary exponent.
The transfer to the true phases is uniform over the entire dyadic block.
-/

@[expose] public section

namespace OddZeta.Witness

open Asym Curve Approx Kernel Filter Finset
open scoped Topology

variable {ι : Type}

/-- Integer computation of the prescribed prime part. -/
def exactPart (S : Finset Nat.Primes) (a : ℕ) : ℕ :=
  ∏ p ∈ S, p.val ^ a.primeFactorsList.count p.val

/-- Equality with the factorization convention of the local count. -/
theorem exactPart_eq (S : Finset Nat.Primes) (a : ℕ) : exactPart S a = sPart S a := by
  simp only [exactPart,sPart,Nat.primeFactorsList_count_eq]

/-- Corrections read directly from the rational trial phases. -/
def corrections (v : ℕ → ι → ℚ) (n : ℕ) (i : ι) : ℤ := round (v n i)

/-- Coordinate residual seen by the algorithm. -/
def residual (v : ℕ → ι → ℚ) (n : ℕ) (i : ι) : ℚ :=
  |v n i - corrections v n i|

variable [Fintype ι]

/-- Every test before minimization uses only integers and rationals. -/
def candidates (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (v : ℕ → ι → ℚ) (q : ℕ → ι → ℤ → ℕ) (W : ℕ → ι → ℕ)
    (X D : ℕ) (P : ι → ℕ) : Finset ℕ :=
  (Ico X (2*X)).filter fun n =>
    exactPart S n = D ∧
    (∀ i, corrections v n i ≠ 0 ∧ exactPart S (corrections v n i).natAbs = P i ∧
      band X (q n i (corrections v n i)) (W n i)) ∧
    ∀ e ∈ G, Nat.Coprime (e.1.elim n (fun i => (corrections v n i).natAbs))
      (e.2.elim n (fun i => (corrections v n i).natAbs))

variable {G : Finset (Option ι × Option ι)} {S : Finset Nat.Primes}
    {u : ℕ → ι → ℝ} {v : ℕ → ι → ℚ} {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ}

/-- Arithmetic interpretation of the finite candidate set. -/
theorem mem_candidates {X D n : ℕ} {P : ι → ℕ} :
    n ∈ candidates G S v q W X D P ↔
      n ∈ Ico X (2*X) ∧ sPart S n = D ∧
      (∀ i, corrections v n i ≠ 0 ∧ sPart S (corrections v n i).natAbs = P i ∧
        band X (q n i (corrections v n i)) (W n i)) ∧
      coprimeOn G n (fun i => (corrections v n i).natAbs) := by
  simp only [candidates, mem_filter, exactPart_eq, coprimeOn]

/-- Select the least minimizer of a rational objective, returning zero
on an empty input. The empty case will be ruled out for late blocks. -/
def leastBest (s : Finset ℕ) (f : ℕ → ℚ) : ℕ :=
  let t := s.filter fun n => ∀ m ∈ s, f n ≤ f m
  if h : t.Nonempty then t.min' h else 0

/-- On every nonempty finite set the output is a member and minimizes
the objective simultaneously against every other member. -/
theorem leastBest_spec {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℚ) :
    leastBest s f ∈ s ∧ ∀ m ∈ s, f (leastBest s f) ≤ f m := by
  obtain ⟨n,hn,hf⟩ := exists_min_image s f hs
  let t := s.filter fun n => ∀ m ∈ s, f n ≤ f m
  have ht : t.Nonempty := ⟨n,mem_filter.mpr ⟨hn,hf⟩⟩
  have hm : leastBest s f ∈ t := by
    unfold leastBest
    rw [dite_eq_left ht]
    exact t.min'_mem ht
  exact mem_filter.mp hm

variable [Nonempty ι]

/-- Rational maximum error, with no evaluation of a zeta value. -/
def score (v : ℕ → ι → ℚ) (n : ℕ) : ℚ :=
  univ.sup' univ_nonempty (residual v n)

/-- The actual search uses no window width, real exponent or real phase. -/
def select (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (v : ℕ → ι → ℚ) (q : ℕ → ι → ℤ → ℕ) (W : ℕ → ι → ℕ)
    (X D : ℕ) (P : ι → ℕ) : ℕ :=
  leastBest (candidates G S v q W X D P) (score v)

/-- The maximum is one of the finitely many computed residuals. -/
theorem score_attained (v : ℕ → ι → ℚ) (n : ℕ) :
    ∃ i, score v n = residual v n i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (residual v n) univ_nonempty
  exact ⟨i,le_antisymm (sup'_le _ _ hi) (le_sup' _ (mem_univ i))⟩

/-- A rational comparator meeting all coordinate bounds transfers them to
the selected row, including in the presence of ties. -/
theorem select_spec {X D n : ℕ} {P : ι → ℕ} (hn : n ∈ candidates G S v q W X D P)
    {t : ℝ} (hb : ∀ i, (residual v n i:ℝ) ≤ t) :
    select G S v q W X D P ∈ candidates G S v q W X D P ∧
      ∀ i, (residual v (select G S v q W X D P) i:ℝ) ≤ t := by
  obtain ⟨hm,hmin⟩ := leastBest_spec ⟨n,hn⟩ (score v)
  obtain ⟨j,hj⟩ := score_attained v n
  refine ⟨hm,fun i => ?_⟩
  apply le_trans _ (hb j)
  apply Rat.cast_le.mpr
  rw [← hj]
  exact (le_sup' _ (mem_univ i)).trans (hmin n hn)

noncomputable section

/-- The prescribed diameter is always at least one reciprocal block size.
This lower bound is independent of the moduli and dimensions. -/
theorem width_floor {d : ℕ} (hd : d ≠ 0) {M X κ : ℝ} (hM : 1 ≤ M)
    (hx : 1 ≤ X) (hk : 0 < κ) : 1/X ≤ width d M X κ := by
  have hx' := zero_lt_one.trans_le hx
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  have h : 1/X ≤ M/X * X^κ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le hM
      (Real.one_le_rpow hx hk.le)) hx'.le
  exact (Real.self_le_rpow_of_le_one (by positivity) ((div_le_one hx').mpr hx)
    ((div_le_one (zero_lt_one.trans_le hd')).mpr hd')).trans
      (Real.rpow_le_rpow (by positivity) h (by positivity))

/-- A surrogate of order two is eventually within one quarter of a grid
unit 1/n. This smaller bound will be used twice. -/
theorem reciprocal_error {a : ℕ → ℝ} {b : ℕ → ℚ}
    (he : Err 2 (fun n => a n - (b n:ℝ))) :
    ∀ᶠ n : ℕ in atTop, |a n - (b n:ℝ)| ≤ 1/(n:ℝ)/4 := by
  filter_upwards [below_threshold (x := a) (y := fun n => (b n:ℝ)) he,
    eventually_gt_atTop (0:ℕ), tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually
      (eventually_ge_atTop 4))] with n h hn ht
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine h.le.trans ?_
  rw [Real.rpow_sub hn', Real.rpow_neg_one, one_div (n:ℝ)]
  exact div_le_div_of_nonneg_left (inv_nonneg.mpr hn'.le) (by norm_num) ht

omit [Nonempty ι] in
/-- Relative to the initial real phases, the rational replacements
simultaneously preserve all nearest integers and both residual inequalities. -/
theorem transfer (C : CoordinateSubspace) {α β γ : ι → ℝ}
    (h : ∀ i, PhaseData (fun n => u n i) (α i) (β i) (γ i))
    (he : ∀ i, Err 2 (fun n => u n i - (v n i:ℝ))) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ Ico X (2*X), ∀ i,
      round (u n i) = corrections v n i ∧ corrections v n i ≠ 0 ∧
      (residual v n i:ℝ) ≤ distZ (u n i) + 1/(X:ℝ)/4 ∧
      distZ (u n i) ≤ (residual v n i:ℝ) + 1/(X:ℝ)/4 := by
  have hr := eventually_all.mpr (fun i => eventual_round C (h i) (he i))
  have hb := eventually_all.mpr (fun i => reciprocal_error
    (a := fun n => u n i) (b := fun n => v n i) (he i))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.and hb)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0:ℕ)] with X hx hp
  intro n hn i
  have hl := (mem_Ico.mp hn).1
  obtain ⟨hr',hb'⟩ := hN n (hx.trans hl)
  obtain ⟨_,hr'',hz⟩ := hr' i
  have ht := (hb' i).trans (div_le_div_of_nonneg_right
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hl)) (by norm_num))
  refine ⟨hr'',hz,?_⟩
  rw [distZ,hr'',residual,corrections]
  push_cast
  constructor
  · apply sub_le_iff_le_add'.mp
    apply (abs_sub_abs_le_abs_sub _ _).trans
    rwa [sub_sub_sub_cancel_right, abs_sub_comm]
  · apply sub_le_iff_le_add'.mp
    apply (abs_sub_abs_le_abs_sub _ _).trans
    rwa [sub_sub_sub_cancel_right]

/-- For each loss the same deterministic search attains the common width
on all sufficiently large blocks. Neither the search nor its filters depend
on κ, the real phases, or the constants of the counting estimates. -/
theorem selected (C : CoordinateSubspace) {α β γ : ι → ℝ}
    (h : ∀ i, PhaseData (fun n => u n i) (α i) (β i) (γ i))
    (he : ∀ i, Err 2 (fun n => u n i - (v n i:ℝ)))
    (hg : GraphCount G S u) (hs : Sparse u q W) {δ κ : ℝ}
    (hκ : 0 < κ) (hk : κ ≤ δ) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) →
        let n := select G S v q W X D P
        n ∈ candidates G S v q W X D P ∧ ∀ i,
          round (u n i) = corrections v n i ∧
          distZ (u n i) ≤ width (Fintype.card ι) (localMass D P) X κ := by
  filter_upwards [eventually_gt_atTop (0:ℕ), transfer C h he,
    hg.survivor hs hκ hk] with X hx ht ha
  intro D hD P hP hc hM
  let t := width (Fintype.card ι) (localMass D P) X κ
  have hf : 1/(X:ℝ) ≤ t := width_floor Fintype.card_ne_zero
    (one_le_mass hD hP) (by exact_mod_cast hx) hκ
  obtain ⟨m,hm,hb⟩ := ha D hD P hP hc hM
  obtain ⟨hI,hpart,hd,hgcd⟩ := mem_graphRows.mp hm
  have hr (i : ι) := (ht m hI i).1
  have hcan : m ∈ candidates G S v q W X D P := by
    refine mem_candidates.mpr ⟨hI,hpart,fun i => ⟨(ht m hI i).2.1,?_⟩,?_⟩
    · rw [← hr i]
      exact ⟨(hd i).2,hb i⟩
    · simpa only [hr] using hgcd
  have ht' (i : ι) : (residual v m i:ℝ) ≤ t/2 + 1/(X:ℝ)/4 :=
    (ht m hI i).2.2.1.trans (add_le_add_left (hd i).1.le _)
  obtain ⟨hn,hu⟩ := select_spec hcan ht'
  have he' := ht _ (mem_candidates.mp hn).1
  refine ⟨hn,fun i => ⟨(he' i).1,?_⟩⟩
  exact (he' i).2.2.2.trans ((add_le_add_left (hu i) _).trans (by
    change t/2 + 1/(X:ℝ)/4 + 1/(X:ℝ)/4 ≤ t
    linarith only [hf]))

end
end OddZeta.Witness

#lint+ docBlameThm
