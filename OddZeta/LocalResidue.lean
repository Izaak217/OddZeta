module

import Batteries.Tactic.Lint
public import OddZeta.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.LocalResidue · v0.3.0

Open arcs for scaled phases recover prescribed residues of signed
nearest integers. Strict distances exclude all half-integer ties.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym

open Curve Filter Finset

variable {ι : Type} [Fintype ι]

/-- Discrepancy for independently scaled phases, uniform over boxes
whose coordinate widths are at most the reciprocal moduli. -/
def ScaledDiscrepancy (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ D : ℕ, sPart S D = D → (D:ℝ) ≤ X →
    ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → (∀ i, (P i:ℝ) ≤ X) →
    ∀ (a : ℤ) (I : ι → Arc), (∀ i, (I i).width ≤ 1/(P i:ℝ)) →
      |(boxCount (block X D a) (fun n i => u n i / (P i:ℝ)) I:ℝ) - X/D * boxVol I| ≤ C * X^ε

/-- Scaling by a positive modulus and translating the center detects the
chosen residue of the nearest integer. At radius one half the strict
inequality is essential, since a tie would allow two integer witnesses. -/
theorem distZ_scaled_lt_iff {P : ℕ} (hp : 0 < P) (x : ℝ) (b : ℤ) {h : ℝ}
    (hh : h ≤ 1/2) :
    distZ ((x - b) / P) < h / P ↔ distZ x < h ∧ round x ≡ b [ZMOD P] := by
  have hp' : (0:ℝ) < P := Nat.cast_pos.mpr hp
  have hc (z : ℤ) :
      |(x - b) / P - z| < h / P ↔ |x - ((b + P*z : ℤ) : ℝ)| < h := by
    rw [div_sub' hp'.ne', abs_div, abs_of_pos hp', div_lt_div_iff_of_pos_right hp',
      Int.cast_add, Int.cast_mul, Int.cast_natCast, sub_sub]
  constructor
  · intro he
    let z := round ((x - b) / P)
    have hb := (hc z).mp he
    have hr : round x = b + P*z := by
      rw [round_eq_iff, Set.mem_Ico]
      obtain ⟨hl,hu⟩ := abs_lt.mp hb
      constructor <;> linarith
    rw [distZ, hr]
    exact ⟨hb, Int.ModEq.symm (Int.modEq_of_dvd ⟨z, by ring⟩)⟩
  · rintro ⟨hd,hm⟩
    obtain ⟨z,hz⟩ := hm.symm.dvd
    refine (distZ_le _ z).trans_lt ((hc z).mpr ?_)
    rw [← hz, add_sub_cancel]
    exact hd

/-- Open arc for a single residue class in a scaled coordinate. -/
def residueArc {P : ℕ} (hp : 0 < P) (b : ℤ) {h : ℝ} (hh : 0 < h ∧ h ≤ 1/2) : Arc :=
  centeredArc ((b:ℝ)/P) (2*h/P) (by have := hh.1; positivity)
    ((div_le_one (Nat.cast_pos.mpr hp)).mpr
      ((show 2*h ≤ 1 by linarith [hh.2]).trans (by exact_mod_cast hp)))

/-- The scaled open arc has the required width for the discrepancy estimate. -/
theorem residueArc_width {P : ℕ} (hp : 0 < P) (b : ℤ) {h : ℝ} (hh : 0 < h ∧ h ≤ 1/2) :
    (residueArc hp b hh).width ≤ 1/(P:ℝ) :=
  div_le_div_of_nonneg_right (show 2*h ≤ 1 by linarith [hh.2]) (Nat.cast_nonneg _)

/-- Membership is exact for every real phase, including negative phases. -/
theorem residueArc_contains {P : ℕ} (hp : 0 < P) (b : ℤ) {h : ℝ} (hh : 0 < h ∧ h ≤ 1/2)
    (x : ℝ) :
    (residueArc hp b hh).contains (x/P) ↔ distZ x < h ∧ round x ≡ b [ZMOD P] := by
  change distZ (x / P - (b:ℝ) / P) < 2*h/P/2 ↔ _
  rw [← sub_div, show 2*h/P/2 = h/P by ring, distZ_scaled_lt_iff hp _ _ hh.2]

/-- Number of rows with all signed nearest integers in the specified
residue classes and all distances strictly below the given radii. -/
def residueCount (T : Finset ℕ) (u : ℕ → ι → ℝ) (P : ι → ℕ) (b : ι → ℤ) (h : ι → ℝ) : ℕ := by
  classical
  exact (T.filter fun n => ∀ i, distZ (u n i) < h i ∧ round (u n i) ≡ b i [ZMOD P i]).card

/-- The box of scaled arcs gives exactly the congruence count. -/
theorem boxCount_residue (T : Finset ℕ) (u : ℕ → ι → ℝ) {P : ι → ℕ} (hp : ∀ i, 0 < P i)
    (b : ι → ℤ) {h : ι → ℝ} (hh : ∀ i, 0 < h i ∧ h i ≤ 1/2) :
    boxCount T (fun n i => u n i / P i) (fun i => residueArc (hp i) (b i) (hh i)) =
      residueCount T u P b h := by
  classical
  unfold boxCount residueCount
  congr 1
  apply filter_congr
  intro n _
  exact forall_congr' fun i => residueArc_contains (hp i) (b i) (hh i) _

/-- For moduli up to the block scale, conversion of the scaled box
estimate to simultaneous congruences incurs no loss in the error. -/
theorem ScaledDiscrepancy.residues_le {S : Finset Nat.Primes} {u : ℕ → ι → ℝ}
    (hs : ScaledDiscrepancy S u) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ D : ℕ, sPart S D = D → (D:ℝ) ≤ X →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → (∀ i, (P i:ℝ) ≤ X) →
      ∀ (a : ℤ) (b : ι → ℤ) (h : ι → ℝ), (∀ i, 0 < h i ∧ h i ≤ 1/2) →
        |(residueCount (block X D a) u P b h:ℝ) - X/D * ∏ i, 2*h i/P i| ≤ C * X^ε := by
  intro ε hε
  obtain ⟨C,hC,he⟩ := hs ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with X hX
  intro D hD hd P hP hpx a b h hh
  have hp : ∀ i, 0 < P i := fun i => hP i ▸ sPart_pos S _
  have ht := hX D hD hd P hP hpx a (fun i => residueArc (hp i) (b i) (hh i))
    (fun i => residueArc_width (hp i) (b i) (hh i))
  rw [boxCount_residue] at ht
  exact ht

/-- Simultaneous local congruences with no size restrictions on the
supported moduli. They may share primes, even across all coordinates. -/
def ResidueDiscrepancy (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
    ∀ (a : ℤ) (b : ι → ℤ) (h : ι → ℝ), (∀ i, 0 < h i ∧ h i ≤ 1/2) →
      |(residueCount (block X D a) u P b h:ℝ) - X/D * ∏ i, 2*h i/P i| ≤ C * X^ε

/-- A divisor of a positive supported modulus is again supported. -/
theorem supported_divisor {S : Finset Nat.Primes} {M Q : ℕ}
    (hM : sPart S M = M) (hQ : Q ∣ M) : sPart S Q = Q := by
  obtain ⟨a,rfl⟩ := hQ
  have hp : 0 < Q*a := hM ▸ sPart_pos S _
  have hq : 0 < Q := Nat.pos_of_mul_pos_right hp
  have ha : 0 < a := Nat.pos_of_mul_pos_left hp
  rw [sPart_mul S hq.ne' ha.ne'] at hM
  refine le_antisymm (Nat.le_of_dvd hq (sPart_dvd S Q)) ?_
  apply Nat.le_of_mul_le_mul_right _ ha
  exact hM.symm.le.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd ha (sPart_dvd S a)))

/-- Reduce a supported modulus to a divisor at most X. If the original
one exceeded X, the divisor is at least X divided by the product of S.
At the last step only one prime in S has been removed. -/
theorem supported_cut {S : Finset Nat.Primes} {X : ℝ} (hx : 1 ≤ X)
    {M : ℕ} (hM : sPart S M = M) :
    ∃ Q : ℕ, sPart S Q = Q ∧ Q ∣ M ∧ (Q:ℝ) ≤ X ∧
      (X < (M:ℝ) → X ≤ (primeBase S:ℝ)*Q) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rcases le_or_gt (M:ℝ) X with hm | hm
    · exact ⟨M,hM,dvd_refl M,hm,fun h => (h.not_ge hm).elim⟩
    have hne : M ≠ 1 := by
      intro he
      rw [he,Nat.cast_one] at hm
      exact hm.not_ge hx
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hne
    have hps := supported_divisor hM hpm
    have hpb : p ∣ primeBase S := by
      by_contra h
      exact hp.ne_one (hps.symm.trans
        ((sPart_eq_one_iff S hp.ne_zero).mpr (hp.coprime_iff_not_dvd.mpr h)))
    obtain ⟨a,he⟩ := hpm
    have ha : a ∣ M := he.symm ▸ dvd_mul_left a p
    have hs := supported_divisor hM ha
    have ha' : 0 < a := hs ▸ sPart_pos S _
    rcases le_or_gt (a:ℝ) X with ht | ht
    · refine ⟨a,hs,ha,ht,fun _ => hm.le.trans ?_⟩
      rw [he,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd (primeBase_pos S) hpb))
        (Nat.cast_nonneg _)
    · have ham : a < M := by
        rw [he]
        exact lt_mul_of_one_lt_left ha' hp.one_lt
      obtain ⟨Q,hQ,hqa,hqx,h⟩ := ih a ham hs
      exact ⟨Q,hQ,hqa.trans ha,hqx,fun _ => h ht⟩

/-- Decreasing any moduli by divisibility can only enlarge the set of hits. -/
theorem residueCount_mono {X : ℝ} {D d : ℕ} {P Q : ι → ℕ}
    (hd : d ∣ D) (hq : ∀ i, Q i ∣ P i)
    (u : ℕ → ι → ℝ) (a : ℤ) (b : ι → ℤ) (h : ι → ℝ) :
    residueCount (block X D a) u P b h ≤ residueCount (block X d a) u Q b h := by
  classical
  apply card_le_card
  intro n hn
  rw [mem_filter,mem_block] at hn ⊢
  exact ⟨⟨hn.1.1,hn.1.2.1,hn.1.2.2.of_dvd (by exact_mod_cast hd)⟩,
    fun i => ⟨(hn.2 i).1,(hn.2 i).2.of_dvd (by exact_mod_cast hq i)⟩⟩

/-- A single large modulus makes the volume bounded. This applies to the
original moduli and to the smaller divisors used to dominate their count. -/
theorem residue_volume_le {X B : ℝ} (hx : 0 ≤ X) {D : ℕ} (hd : 0 < D)
    {P : ι → ℕ} (hp : ∀ i, 0 < P i) {h : ι → ℝ} (hh : ∀ i, 0 < h i ∧ h i ≤ 1/2)
    (hbig : X ≤ B*D ∨ ∃ i, X ≤ B*P i) :
    X/D * (∏ i, 2*h i/P i) ≤ B := by
  classical
  have h0 (i : ι) : 0 ≤ 2*h i/P i := by have := (hh i).1; positivity
  have h1 (i : ι) : 2*h i/P i ≤ 1/(P i:ℝ) := residueArc_width (hp i) 0 (hh i)
  have h2 (i : ι) : 2*h i/P i ≤ 1 :=
    (h1 i).trans ((div_le_one (Nat.cast_pos.mpr (hp i))).mpr (by exact_mod_cast hp i))
  rcases hbig with he | ⟨i,he⟩
  · exact (mul_le_of_le_one_right (by positivity)
      (prod_le_one₀ (fun j _ => h0 j) (fun j _ => h2 j))).trans
      ((div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr he)
  · have hv : (∏ j, 2*h j/P j) ≤ 2*h i/P i := by
      simpa only [prod_singleton] using prod_le_prod_of_subset_of_le_one₀
        (subset_univ ({i} : Finset ι)) (fun j _ => h0 j) (fun j _ _ => h2 j)
    have hl : X/D ≤ X := div_le_self hx (by exact_mod_cast hd)
    refine (mul_le_mul hl (hv.trans (h1 i)) (prod_nonneg (fun j _ => h0 j)) hx).trans ?_
    rw [mul_one_div]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (hp i))).mpr he

/-- The uniform residue estimate holds for all supported moduli. For
an oversized modulus, retaining a large divisor reduces to the bounded
case without any further hypothesis on the phase sequence. -/
theorem ScaledDiscrepancy.residues {S : Finset Nat.Primes} {u : ℕ → ι → ℝ}
    (hs : ScaledDiscrepancy S u) : ResidueDiscrepancy S u := by
  intro ε hε
  obtain ⟨C,hC,he⟩ := hs.residues_le ε hε
  let B : ℝ := primeBase S
  have hb : 0 ≤ B := Nat.cast_nonneg _
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with X hX hx
  intro D hD P hP a b h hh
  have hx' := zero_le_one.trans hx
  have hd : 0 < D := hD ▸ sPart_pos S _
  have hp : ∀ i, 0 < P i := fun i => hP i ▸ sPart_pos S _
  have hcost : C*X^ε + B ≤ (C+B)*X^ε := by
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hb (Real.one_le_rpow hx hε.le))
  by_cases hsmall : (D:ℝ) ≤ X ∧ ∀ i, (P i:ℝ) ≤ X
  · exact (hX D hD hsmall.1 P hP hsmall.2 a b h hh).trans
      ((le_add_of_nonneg_right hb).trans hcost)
  obtain ⟨d,hd',hdD,hdx,hdB⟩ := supported_cut hx hD
  choose Q hQ hQP hqx hqB using (fun i => supported_cut hx (hP i))
  have hbig : X ≤ B*d ∨ ∃ i, X ≤ B*Q i := by
    rcases le_or_gt (D:ℝ) X with ht | ht
    · obtain ⟨i,hi⟩ := not_forall.mp (fun he => hsmall ⟨ht,he⟩)
      exact Or.inr ⟨i,hqB i (lt_of_not_ge hi)⟩
    · exact Or.inl (hdB ht)
  have hbig' : X ≤ B*D ∨ ∃ i, X ≤ B*P i := by
    rcases hbig with ht | ⟨i,hi⟩
    · exact Or.inl (ht.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.le_of_dvd hd hdD)) hb))
    · exact Or.inr ⟨i,hi.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.le_of_dvd (hp i) (hQP i))) hb)⟩
  have hv := residue_volume_le hx' hd hp hh hbig'
  have hv' := residue_volume_le hx' (show 0 < d from hd' ▸ sPart_pos S _)
    (fun i => show 0 < Q i from hQ i ▸ sPart_pos S _) hh hbig
  have hc := (abs_le.mp (hX d hd' hdx Q hQ hqx a b h hh)).2
  have hm := (Nat.cast_le (α := ℝ)).mpr (residueCount_mono (X := X) hdD hQP u a b h)
  have hv0 : 0 ≤ X/D * (∏ i, 2*h i/P i) :=
    mul_nonneg (by positivity) (prod_nonneg (fun i _ => by have := (hh i).1; positivity))
  refine le_trans (abs_le.mpr ⟨?_,?_⟩) hcost
  · linarith only [hv,Nat.cast_nonneg (α := ℝ) (residueCount (block X D a) u P b h),
      show 0 ≤ C*X^ε by positivity]
  · linarith only [hm,hc,hv',hv0]

end OddZeta.Asym
end

#lint+ docBlameThm
