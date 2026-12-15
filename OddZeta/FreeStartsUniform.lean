module

import Batteries.Tactic.Lint
public import OddZeta.FreeStartsRay
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.FreeStartsUniform · v0.3.1

The uniform lower bound for arbitrary independent delays and all nonzero signed corrections.
-/

@[expose] public section

noncomputable section
namespace OddZeta.FreeStarts

open Filter Finset Curve Topology


variable {v : Ultrafilter ℕ} {S : Finset Nat.Primes}

/-- The unscaled real error with its finite factor. -/
def cost (S : Finset Nat.Primes) (y : ℝ) (a : ℤ) : ℝ :=
  |y - a| * localWeight S a

/-- Every such cost is nonnegative. -/
theorem cost_nonneg (S : Finset Nat.Primes) (y : ℝ) (a : ℤ) : 0 ≤ cost S y a :=
  mul_nonneg (abs_nonneg _) (weight_nonneg _ _)

/-- Outside the small-relative-error regime the original finite factor
already gives a positive lower bound. -/
theorem discarded {y : ℕ → ℝ} {a : ℕ → ℤ} (S : Finset Nat.Primes)
    (ha : ∀ᶠ n in (v:Filter ℕ), a n ≠ 0)
    (h : ¬ Tendsto (fun n => y n / a n) (v:Filter ℕ) (𝓝 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in (v:Filter ℕ), δ ≤ cost S (y n) (a n) := by
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨δ,hd,hbad⟩ := h
  refine ⟨δ,hd,?_⟩
  filter_upwards [ha,hbad] with n hn he
  have hp : (a n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hs : (sPart S (a n).natAbs : ℝ) ≤ |(a n:ℝ)| := by
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (sPart_dvd S (a n).natAbs)
    simpa using (Nat.cast_le.mpr hle : (sPart S (a n).natAbs : ℝ) ≤ ((a n).natAbs:ℝ))
  rw [Real.dist_eq,div_sub_one hp,abs_div] at he
  rw [cost, weight_int S hn, ← div_eq_mul_inv]
  exact he.trans (div_le_div_of_nonneg_left (abs_nonneg _) (Nat.cast_pos.mpr (sPart_pos _ _)) hs)

/-- The normalized row factor is at least one at every positive index. -/
theorem index_weight (S : Finset Nat.Primes) {n : ℕ} (hn : 0 < n) :
    1 ≤ (n:ℝ) * localWeight S n := by
  rw [weight_nat S hn.ne', ← div_eq_mul_inv]
  exact (one_le_div (Nat.cast_pos.mpr (sPart_pos _ _))).mpr
    (Nat.cast_le.mpr (Nat.le_of_dvd hn (sPart_dvd S n)))

variable {ι : Type} [Fintype ι] {y : ℕ → ι → ℕ → ℝ}

/-- No power saving on any retained family of coordinates. The empty
case is a direct consequence of the index factor. -/
theorem close_no_saving (C : CoordinateSubspace) (hu : (v:Filter ℕ) ≤ atTop)
    (R : ∀ i, Ray (fun n => y n i))
    (hp : ∀ i, sPart S (R i).p = (R i).p) (hq : ∀ i, sPart S (R i).q = (R i).q)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 (fun i => (R i).jet.a)))
    (e : ι → ℕ → ℕ) (a : ι → ℕ → ℤ)
    (ha : ∀ i, ∀ᶠ n in (v:Filter ℕ), a i n ≠ 0)
    (h : ∀ i, Tendsto (fun n => y n i (e i n) / a i n) (v:Filter ℕ) (𝓝 1)) :
    ¬ Saving v (fun n => (n:ℝ) * localWeight S n *
      ∏ i, cost S (y n i (e i n)) (a i n)) := by
  intro hs
  cases isEmpty_or_nonempty ι with
  | inl hem =>
    obtain ⟨n,hn,ht⟩ := (((eventually_gt_atTop (0:ℕ)).filter_mono hu).and
      ((hs.limit hu).eventually (gt_mem_nhds one_pos))).exists
    simp only [Finset.univ_eq_empty, prod_empty, mul_one] at ht
    exact ht.not_ge (index_weight S hn)
  | inr hne =>
    let m := fun i n => (R i).scale (e i n) * a i n
    let z := fun i n => ((R i).scale (e i n):ℝ) * y n i (e i n)
    have hprep (i : ι) := (R i).prepare hu (hq i) (ha i) (h i)
    apply simultaneous_no_saving (m := m) C hu (fun i => (R i).jet)
      (fun i n => (R i).delay (e i n)) z hi (fun i => (hprep i).1)
      (fun i => (hprep i).2.2.2)
      (fun i => .of_forall fun n => (R i).joint_le (hp i) (hq i) n _ _)
      (fun i => (hprep i).2.2.1) (fun i => (hprep i).2.1)
    apply hs.mono
    filter_upwards with n
    simp only [m,z,fun i => (R i).unscale (hp i) (hq i),cost,le_refl]

/-- The product lower bound on arbitrary choices of corrections and delays.
A coordinate is retained precisely when its relative error tends to zero.
The set of retained coordinates need not be chosen in advance. -/
theorem no_saving (C : CoordinateSubspace) (hu : (v:Filter ℕ) ≤ atTop)
    (R : ∀ i, Ray (fun n => y n i))
    (hp : ∀ i, sPart S (R i).p = (R i).p) (hq : ∀ i, sPart S (R i).q = (R i).q)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 (fun i => (R i).jet.a)))
    (e : ι → ℕ → ℕ) (a : ι → ℕ → ℤ)
    (ha : ∀ i, ∀ᶠ n in (v:Filter ℕ), a i n ≠ 0) :
    ¬ Saving v (fun n => (n:ℝ) * localWeight S n *
      ∏ i, cost S (y n i (e i n)) (a i n)) := by
  classical
  intro hs
  let P := fun i => Tendsto (fun n => y n i (e i n) / a i n) (v:Filter ℕ) (𝓝 1)
  let good := {i // P i}
  let bad := {i // ¬ P i}
  let F := fun n i => cost S (y n i (e i n)) (a i n)
  have hind : LinearIndependent ℚ (fun j : Option good =>
      j.elim 1 (fun i => (R i.val).jet.a)) := by
    convert hi.comp (Option.map (fun i : good => i.val))
      (Option.map_injective Subtype.val_injective) using 1
    funext i
    cases i <;> rfl
  have hbad (i : bad) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in (v:Filter ℕ), δ ≤ F n i.val :=
    discarded S (ha i.val) i.property
  choose δ hd hd' using hbad
  let D := ∏ i : bad, δ i
  have hD : 0 < D := prod_pos (fun i _ => hd i)
  apply close_no_saving (y := fun n (i : good) => y n i.val) C hu (fun i => R i.val)
    (fun i => hp i.val) (fun i => hq i.val) hind (fun i => e i.val) (fun i => a i.val)
    (fun i => ha i.val) (fun i => i.property)
  apply (hs.mul (Slow.const hu D⁻¹) hu).mono
  filter_upwards [eventually_all.mpr hd'] with n hn
  have hprod : D ≤ ∏ i : bad, F n i.val :=
    prod_le_prod₀ (fun i _ => (hd i).le) (fun i _ => hn i)
  have hnn : 0 ≤ (n:ℝ) * localWeight S n * ∏ i : good, F n i.val :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _))
      (prod_nonneg (fun _ _ => cost_nonneg _ _ _))
  change |(n:ℝ) * localWeight S n * ∏ i : good, F n i.val| ≤
    |(n:ℝ) * localWeight S n * (∏ i, F n i) * D⁻¹|
  rw [abs_of_nonneg hnn]
  apply le_trans _ (le_abs_self _)
  rw [← div_eq_mul_inv, le_div_iff₀ hD, ← Fintype.prod_subtype_mul_prod_subtype P (F n),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod hnn

/-- Conversion from a violation of the stated bound to the normalized
product used with the subspace theorem. -/
theorem normalized_violation {n : ℕ} (hn : 0 < n) {t : ι → ℝ} {a : ι → ℤ}
    (ha : ∀ i, a i ≠ 0) {ε : ℝ}
    (h : (∏ i, |t i - a i|) ≤ (n:ℝ)^(-1-ε) * (sPart S n:ℝ) *
      ∏ i, (sPart S (a i).natAbs:ℝ)) :
    |(n:ℝ) * localWeight S n * ∏ i, cost S (t i) (a i)| ≤ (n:ℝ)^(-ε) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 0 < (sPart S n:ℝ) := Nat.cast_pos.mpr (sPart_pos _ _)
  have hr : 0 < ∏ i, (sPart S (a i).natAbs:ℝ) :=
    prod_pos (fun _ _ => Nat.cast_pos.mpr (sPart_pos _ _))
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hp.le (weight_nonneg _ _))
    (prod_nonneg (fun _ _ => cost_nonneg _ _ _)))]
  simp only [cost, weight_nat S hn.ne', fun i => weight_int S (ha i), prod_mul_distrib,
    prod_inv_distrib]
  rw [show -1-ε = -1 + -ε by ring,Real.rpow_add hp,Real.rpow_neg hp.le,Real.rpow_one] at h
  calc
    _ ≤ (n:ℝ) * (sPart S n:ℝ)⁻¹ * ((n:ℝ)⁻¹ * (n:ℝ)^(-ε) *
        (sPart S n:ℝ) * (∏ i, (sPart S (a i).natAbs:ℝ)) *
        (∏ i, (sPart S (a i).natAbs:ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = _ := by field_simp

/-- Uniform quantification over every delay vector and all nonzero corrections
for a finite set of places containing the supports of the rescaling factors. -/
theorem uniform_supported (C : CoordinateSubspace) (R : ∀ i, Ray (fun n => y n i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 (fun i => (R i).jet.a)))
    (hp : ∀ i, sPart S (R i).p = (R i).p) (hq : ∀ i, sPart S (R i).q = (R i).q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (e : ι → ℕ) (a : ι → ℤ), (∀ i, a i ≠ 0) →
      (n:ℝ)^(-1-ε) * (sPart S n:ℝ) * (∏ i, (sPart S (a i).natAbs:ℝ)) <
        ∏ i, |y n i (e i) - a i| := by
  classical
  apply eventually_by_ultra
  intro v hu
  by_contra h
  have hh := Ultrafilter.eventually_not.mpr h
  simp only [not_forall, exists_prop, not_lt] at hh
  let F := fun n (e : ι → ℕ) (a : ι → ℤ) => (∀ i, a i ≠ 0) ∧
    (∏ i, |y n i (e i) - a i|) ≤ (n:ℝ)^(-1-ε) * (sPart S n:ℝ) *
      (∏ i, (sPart S (a i).natAbs:ℝ))
  have choose_row (n : ℕ) : ∃ e a, (∃ e' a', F n e' a') → F n e a := by
    by_cases h' : ∃ e' a', F n e' a'
    · obtain ⟨e',a',h'⟩ := h'
      exact ⟨e',a',fun _ => h'⟩
    · exact ⟨0,0,fun he => (h' he).elim⟩
  choose e a he using choose_row
  have hb : ∀ᶠ n in (v:Filter ℕ), F n (e n) (a n) := hh.mono he
  apply no_saving C hu R hp hq hi (fun i n => e n i) (fun i n => a n i)
    (fun i => hb.mono fun _ h' => h'.1 i)
  refine ⟨ε,hε,?_⟩
  filter_upwards [hb,(eventually_gt_atTop (0:ℕ)).filter_mono hu] with n hrow hn
  exact normalized_violation (t := fun i => y n i (e n i)) hn hrow.1 hrow.2

/-- A finite support for a fixed positive integer. -/
def places (d : ℕ) : Finset Nat.Primes :=
  d.primeFactors.attach.image (fun p => ⟨p.val,Nat.prime_of_mem_primeFactors p.property⟩)

/-- Containment of all prime factors supplies the required support identity. -/
theorem supported_of_places {d : ℕ} (hd : 0 < d) (h : places d ⊆ S) : sPart S d = d := by
  apply (supported_iff _ _).mpr
  refine ⟨hd,fun p hp => h ?_⟩
  have hmem : p.val ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨p.property,hp,hd.ne'⟩
  exact mem_image.mpr ⟨⟨p.val,hmem⟩,mem_attach _ _,rfl⟩

/-- Increasing the finite set of places can only increase every local part. -/
theorem part_mono {T : Finset Nat.Primes} (h : S ⊆ T) (d : ℕ) :
    (sPart S d:ℝ) ≤ sPart T d := by
  apply Nat.cast_le.mpr
  exact prod_le_prod_of_subset_of_one_le h (fun i _ _ => Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ i.property.ne_zero))

/-- Section 6, Theorem 6.5. The set of primes is arbitrary, possibly empty.
No restrictions are placed on the size or dependence of the chosen delays.
The expansion, support-free scaling data and slope hypotheses are explicit. -/
theorem uniform (C : CoordinateSubspace) (R : ∀ i, Ray (fun n => y n i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 (fun i => (R i).jet.a)))
    (S : Finset Nat.Primes) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (e : ι → ℕ) (a : ι → ℤ), (∀ i, a i ≠ 0) →
      (n:ℝ)^(-1-ε) * (sPart S n:ℝ) * (∏ i, (sPart S (a i).natAbs:ℝ)) <
        ∏ i, |y n i (e i) - a i| := by
  let T := S ∪ univ.biUnion fun i => places (R i).p ∪ places (R i).q
  have hst : S ⊆ T := subset_union_left
  have hsub (i : ι) : places (R i).p ∪ places (R i).q ⊆ T := by
    intro p h
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  have hp (i : ι) := supported_of_places ((R i).hq.trans_le (R i).hp)
    (subset_trans subset_union_left (hsub i))
  have hq (i : ι) := supported_of_places (R i).hq
    (subset_trans subset_union_right (hsub i))
  filter_upwards [uniform_supported C R hi hp hq ε hε] with n hn
  intro e a ha
  apply lt_of_le_of_lt _ (hn e a ha)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (part_mono hst n) (by positivity))
    (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => part_mono hst (a i).natAbs))
    (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)

end OddZeta.FreeStarts
end

#lint+ docBlameThm
