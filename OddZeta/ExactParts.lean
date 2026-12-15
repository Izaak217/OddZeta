module

import Batteries.Tactic.Lint
public import OddZeta.LocalResidue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.ExactParts · v0.3.0

The exact local conditions of §7 are a disjoint union of congruence
conditions. For each coordinate, divide out its prescribed part and
specify a unit residue modulo the squarefree product of the primes.
This works for signed nearest integers and for moduli sharing primes.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym

open Curve Filter Finset

/-- Unit representatives in the nonnegative interval below the modulus. -/
def unitReps (B : ℕ) : Finset ℕ :=
  (range B).filter fun n => B.Coprime n

/-- The representative of a signed integer is unique in the standard interval. -/
theorem unitReps_iff {B : ℕ} (hB : 0 < B) (a : ℤ) (r : ℕ) :
    a.natAbs.Coprime B ∧ (a % B).natAbs = r ↔ r ∈ unitReps B ∧ a ≡ r [ZMOD B] := by
  have hb : 0 < (B : ℤ) := by exact_mod_cast hB
  have he := Int.natAbs_of_nonneg (Int.emod_nonneg a hb.ne')
  have hr : (a % B).natAbs < B := by
    rw [← Int.ofNat_lt, he]
    exact Int.emod_lt_of_pos a hb
  have hg : B.Coprime (a % B).natAbs ↔ a.natAbs.Coprime B := by
    have hh := Int.gcd_emod a B
    rw [Int.gcd_def,Int.gcd_def,Int.natAbs_natCast] at hh
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, hh, Nat.coprime_iff_gcd_eq_one]
  rw [unitReps, mem_filter, mem_range]
  constructor
  · rintro ⟨hc,rfl⟩
    refine ⟨⟨hr,hg.mpr hc⟩,?_⟩
    rw [Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hr), he]
  · rintro ⟨⟨ht,hc⟩,hm⟩
    rw [Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ht)] at hm
    have ht' : (a % B).natAbs = r := by rw [hm, Int.natAbs_natCast]
    exact ⟨hg.mp (ht'.symm ▸ hc),ht'⟩

/-- Remainder of the signed quotient modulo the squarefree product. -/
def partCode (S : Finset Nat.Primes) (P : ℕ) (z : ℤ) : ℕ :=
  (z / P % primeBase S).natAbs

/-- A prescribed part together with a specified quotient residue gives
one congruence. Nonvanishing is needed for the factorization at zero. -/
theorem partCode_iff (S : Finset Nat.Primes) {P : ℕ} (hP : sPart S P = P)
    {z : ℤ} (hz : z ≠ 0) (r : ℕ) :
    sPart S z.natAbs = P ∧ partCode S P z = r ↔
      r ∈ unitReps (primeBase S) ∧ z ≡ (P:ℤ)*r [ZMOD ↑(P * primeBase S)] := by
  have hp : 0 < P := hP ▸ sPart_pos S P
  have hp' : (P:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  by_cases hd : (P:ℤ) ∣ z
  · obtain ⟨a,rfl⟩ := hd
    have ha : a ≠ 0 := right_ne_zero_of_mul hz
    rw [Int.natAbs_mul, Int.natAbs_natCast, sPart_exact S hP (Int.natAbs_ne_zero.mpr ha),
      partCode, Int.mul_ediv_cancel_left _ hp', Nat.cast_mul, Int.ModEq.mul_left_cancel_iff' hp']
    exact unitReps_iff (primeBase_pos S) a r
  · constructor
    · rintro ⟨he,_⟩
      exact (hd (Int.natCast_dvd.mpr (he ▸ sPart_dvd S z.natAbs))).elim
    · rintro ⟨_,hm⟩
      rw [Nat.cast_mul] at hm
      have hm' : z ≡ (P:ℤ)*r [ZMOD P] := hm.of_mul_right
      exact (hd (Int.modEq_zero_iff_dvd.mp (hm'.trans
        (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))))).elim

/-- All moduli obtained by adjoining the squarefree factor remain supported. -/
theorem supported_adjoin_base (S : Finset Nat.Primes) {P : ℕ} (hP : sPart S P = P) :
    sPart S (P * primeBase S) = P * primeBase S := by
  have hp : 0 < P := hP ▸ sPart_pos S P
  rw [sPart_mul S hp.ne' (primeBase_pos S).ne', hP]
  have hb : sPart S (primeBase S) = primeBase S := by
    refine (supported_iff S _).mpr ⟨primeBase_pos S, fun p hd => ?_⟩
    by_contra he
    exact p.property.coprime_iff_not_dvd.mp ((Plane.prime_coprime S p).mpr he) hd
  rw [hb]

/-- Density of integers prime to the squarefree product of the chosen primes. -/
def partDensity (S : Finset Nat.Primes) : ℝ := ∏ p ∈ S, (1 - (p.val:ℝ)⁻¹)

/-- The density is positive also for the empty set of primes. -/
theorem partDensity_pos (S : Finset Nat.Primes) : 0 < partDensity S := by
  unfold partDensity
  apply prod_pos
  intro p _
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt))

/-- Euler's totient counts the unit classes and gives the Euler product. -/
theorem partDensity_eq (S : Finset Nat.Primes) :
    partDensity S = ((primeBase S).totient:ℝ) / primeBase S := by
  rw [partDensity, Plane.totient_base, primeBase, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib]
  apply prod_congr rfl
  intro p _
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [Nat.cast_sub p.property.one_lt.le, Nat.cast_one, sub_div, div_self hp, one_div]

variable {ι : Type}

/-- Rows satisfying the exact local parts and all strict error bounds. -/
def exactRows (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) (X : ℝ) (D : ℕ)
    (P : ι → ℕ) (h : ι → ℝ) : Finset ℕ := by
  classical
  exact (block X 1 0).filter fun n => sPart S n = D ∧
    ∀ i, distZ (u n i) < h i ∧ sPart S (round (u n i)).natAbs = P i

/-- Membership in the exact-parts count uses the literal real endpoints. -/
theorem mem_exactRows {S : Finset Nat.Primes} {u : ℕ → ι → ℝ} {X : ℝ} {D : ℕ}
    {P : ι → ℕ} {h : ι → ℝ} {n : ℕ} :
    n ∈ exactRows S u X D P h ↔ X ≤ n ∧ (n:ℝ) < 2*X ∧ sPart S n = D ∧
      ∀ i, distZ (u n i) < h i ∧ sPart S (round (u n i)).natAbs = P i := by
  classical
  simp only [exactRows,mem_filter,mem_block_zero,one_dvd,and_true,and_assoc]

variable [Fintype ι] [DecidableEq ι]

/-- One unit representative for the index and one per nearest integer. -/
def partClasses (ι : Type) [Fintype ι] [DecidableEq ι] (S : Finset Nat.Primes) :
    Finset (ℕ × (ι → ℕ)) :=
  unitReps (primeBase S) ×ˢ Fintype.piFinset (fun _ => unitReps (primeBase S))

/-- The number of classes is independent of all prescribed parts. -/
theorem partClasses_card (S : Finset Nat.Primes) :
    (partClasses ι S).card = (primeBase S).totient ^ (Fintype.card ι + 1) := by
  simp [partClasses, unitReps, Fintype.card_piFinset, Nat.totient_eq_card_coprime, pow_succ']

/-- Exact finite disjoint decomposition into congruence counts. The index
and the signed nearest integers each have a unique quotient residue. -/
theorem exactRows_split {S : Finset Nat.Primes} {u : ℕ → ι → ℝ} {X : ℝ} (hX : 0 < X)
    (hu : ∀ n : ℕ, X ≤ n → ∀ i, round (u n i) ≠ 0)
    {D : ℕ} (hD : sPart S D = D) {P : ι → ℕ} (hP : ∀ i, sPart S (P i) = P i)
    (h : ι → ℝ) :
    (exactRows S u X D P h).card = ∑ r ∈ partClasses ι S,
      residueCount (block X (D * primeBase S) ((D:ℤ)*r.1)) u
        (fun i => P i * primeBase S) (fun i => (P i:ℤ)*r.2 i) h := by
  classical
  let code (n : ℕ) : ℕ × (ι → ℕ) :=
    (partCode S D n, fun i => partCode S (P i) (round (u n i)))
  have hn (n : ℕ) (hx : X ≤ n) : (n:ℤ) ≠ 0 := by
    exact_mod_cast (Nat.cast_pos.mp (hX.trans_le hx)).ne'
  have hmap : Set.MapsTo code ↑(exactRows S u X D P h) ↑(partClasses ι S) := by
    intro n hrow
    obtain ⟨hx,_,hd,hp⟩ := mem_exactRows.mp hrow
    apply mem_product.mpr
    refine ⟨((partCode_iff S hD (hn n hx) _).mp ⟨?_,rfl⟩).1, Fintype.mem_piFinset.mpr ?_⟩
    · simpa using hd
    · intro i
      exact ((partCode_iff S (hP i) (hu n hx i) _).mp ⟨(hp i).2,rfl⟩).1
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hr₀,hr₁⟩ := mem_product.mp hr
  unfold residueCount
  congr 1
  ext n
  rw [mem_filter, mem_exactRows, mem_filter, mem_block]
  by_cases hx : X ≤ n
  · have hrow := partCode_iff S hD (hn n hx) r.1
    rw [Int.natAbs_natCast, and_iff_right hr₀] at hrow
    have hcoord (i : ι) := partCode_iff S (hP i) (hu n hx i) (r.2 i)
    constructor
    · rintro ⟨⟨_,hn',hd,hp⟩,he⟩
      refine ⟨⟨hx,hn',hrow.mp ⟨hd,congrArg Prod.fst he⟩⟩,fun i => ⟨(hp i).1,?_⟩⟩
      exact ((hcoord i).mp ⟨(hp i).2,congrFun (congrArg Prod.snd he) i⟩).2
    · rintro ⟨⟨_,hn',hd⟩,hp⟩
      have hi (i : ι) := (hcoord i).mpr ⟨Fintype.mem_piFinset.mp hr₁ i,(hp i).2⟩
      exact ⟨⟨hx,hn',(hrow.mpr hd).1,fun i => ⟨(hp i).1,(hi i).1⟩⟩,
        Prod.ext (hrow.mpr hd).2 (funext fun i => (hi i).2)⟩
  · simp [hx]

/-- The common main term times the number of classes supplies one
factor of the unit density for the index and each rounded integer. -/
theorem exactRows_main (S : Finset Nat.Primes) (X : ℝ) (D : ℕ) (P : ι → ℕ) (h : ι → ℝ) :
    ((partClasses ι S).card:ℝ) *
      (X / ↑(D * primeBase S) * ∏ i, 2*h i / ↑(P i * primeBase S)) =
      partDensity S ^ (Fintype.card ι + 1) * (X/D * ∏ i, 2*h i/P i) := by
  rw [partClasses_card, Nat.cast_pow, partDensity_eq, div_pow]
  simp only [Nat.cast_mul, div_mul_eq_div_div, prod_div_distrib, prod_const, card_univ]
  rw [pow_succ (primeBase S:ℝ)]
  ring

omit [DecidableEq ι] in
/-- The uniform counting estimate for exact parts in the local theorem. -/
def ExactDiscrepancy (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
    ∀ h : ι → ℝ, (∀ i, 0 < h i ∧ h i ≤ 1/2) →
      |((exactRows S u X D P h).card:ℝ) -
        partDensity S ^ (Fintype.card ι + 1) * (X/D * ∏ i, 2*h i/P i)| ≤ C * X^ε

omit [DecidableEq ι] in
/-- Transfer the congruence estimate to arbitrary supported exact parts.
Nonzero nearest integers on late rows suffice, and no pairwise
coprimality of the moduli is required. -/
theorem ResidueDiscrepancy.exactParts {S : Finset Nat.Primes} {u : ℕ → ι → ℝ}
    (hr : ResidueDiscrepancy S u)
    (hn : ∀ᶠ n : ℕ in atTop, ∀ i, round (u n i) ≠ 0) :
    ExactDiscrepancy S u := by
  classical
  intro ε hε
  obtain ⟨C,hC,he⟩ := hr ε hε
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hn
  have hc : 0 < (partClasses ι S).card := by
    rw [partClasses_card]
    exact pow_pos (Nat.totient_pos.mpr (primeBase_pos S)) _
  refine ⟨(partClasses ι S).card * C, mul_pos (Nat.cast_pos.mpr hc) hC,?_⟩
  filter_upwards [he,eventually_gt_atTop 0,eventually_ge_atTop (n₀:ℝ)] with X hX hx ht
  intro D hD P hP h hh
  have hu (n : ℕ) (hn' : X ≤ n) := hn₀ n (Nat.cast_le.mp (ht.trans hn'))
  have hclass (r : ℕ × (ι → ℕ)) (_ : r ∈ partClasses ι S) :=
    hX _ (supported_adjoin_base S hD) _ (fun i => supported_adjoin_base S (hP i))
      ((D:ℤ)*r.1) (fun i => (P i:ℤ)*r.2 i) h hh
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hclass)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul] at hs
  rw [exactRows_split hx hu hD hP h, Nat.cast_sum, ← exactRows_main,
    mul_assoc ((partClasses ι S).card:ℝ) C]
  exact hs

omit [DecidableEq ι] in
/-- In the range of the local minimum theorem one row simultaneously
meets all exact parts and all coordinate upper bounds. Clipping the
exponent at the modulus saving keeps the chosen radii at most one half. -/
theorem ExactDiscrepancy.minimum_upper [Nonempty ι] {S : Finset Nat.Primes}
    {u : ℕ → ι → ℝ} (hd : ExactDiscrepancy S u) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
      ((D:ℝ) * ∏ i, (P i:ℝ)) ≤ X^(1-δ) →
      ∃ n : ℕ, X ≤ n ∧ (n:ℝ) < 2*X ∧ sPart S n = D ∧
        ∀ i, distZ (u n i) ≤ (((D:ℝ) * ∏ j, (P j:ℝ))/X * X^ε)^(1/(Fintype.card ι:ℝ)) ∧
          sPart S (round (u n i)).natAbs = P i := by
  let κ := min ε δ
  have hk : 0 < κ := lt_min hε hδ
  let ω := partDensity S ^ (Fintype.card ι + 1)
  have hw : 0 < ω := pow_pos (partDensity_pos S) _
  obtain ⟨C,_,he⟩ := hd (κ/2) (by positivity)
  filter_upwards [he,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < κ/2)).eventually (eventually_gt_atTop (C/ω))]
    with X hX hx hc
  intro D hD P hP hM
  have hx' := zero_lt_one.trans_le hx
  have hp : 0 < ∏ i, (P i:ℝ) :=
    prod_pos fun i _ => Nat.cast_pos.mpr (hP i ▸ sPart_pos S _)
  have hd' : 0 < (D:ℝ) := Nat.cast_pos.mpr (hD ▸ sPart_pos S _)
  let M := (D:ℝ) * ∏ i, (P i:ℝ)
  have hm : 0 < M := mul_pos hd' hp
  have hbase : M/X * X^κ ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hx']
    calc
      _ ≤ X^(1-δ) * X^δ := mul_le_mul hM (Real.rpow_le_rpow_of_exponent_le hx
        (min_le_right _ _)) (by positivity) (by positivity)
      _ = X := by rw [← Real.rpow_add hx',sub_add_cancel,Real.rpow_one]
  let t := (M/X * X^κ)^(1/(Fintype.card ι:ℝ))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := Real.rpow_le_one (by positivity) hbase (by positivity)
  have hv : X/D * (∏ i, 2*(t/2)/P i) = X^κ := by
    have ht'' : t^Fintype.card ι = M/X * X^κ := by
      unfold t
      rw [one_div, Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]
    rw [prod_div_distrib, prod_const, card_univ, show 2*(t/2) = t by ring, ht'']
    unfold M
    field_simp
  have hs := hX D hD P hP (fun _ => t/2) (fun _ => ⟨by positivity, by linarith⟩)
  rw [hv] at hs
  have hl : C*X^(κ/2) < ω * X^κ := by
    calc
      _ < (X^(κ/2) * ω) * X^(κ/2) :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ hw).mp hc) (by positivity)
      _ = _ := by rw [mul_comm _ ω, mul_assoc, ← Real.rpow_add hx', add_halves]
  have hc' : 0 < ((exactRows S u X D P (fun _ => t/2)).card:ℝ) := by
    unfold ω at hl
    linarith only [hl, (abs_le.mp hs).1]
  obtain ⟨n,hn⟩ := card_pos.mp (Nat.cast_pos.mp hc')
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_exactRows.mp hn
  refine ⟨n,h₁,h₂,h₃,fun i => ⟨?_,(h₄ i).2⟩⟩
  have hi : distZ (u n i) ≤ t := (h₄ i).1.le.trans (by linarith)
  exact hi.trans (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (min_le_left _ _)) (by positivity)) (by positivity))

end OddZeta.Asym
end

#lint+ docBlameThm
