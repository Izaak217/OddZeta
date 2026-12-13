module

import Batteries.Tactic.Lint
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.PrimitiveCount
import Mathlib.Tactic.GCongr
public import OddZeta.Subspace
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FunProp

/-! # OddZeta.Prescribed · v0.2.0 -/

@[expose] public section

/-! ## Congruence blocks with real endpoints (§§7, 9) -/

noncomputable section
namespace OddZeta.Asym

open Finset

/-- Dyadic block of natural indices in one prescribed residue class. -/
def block (X : ℝ) (D : ℕ) (a : ℤ) : Finset ℕ :=
  (range ⌈2 * X⌉₊).filter fun n => X ≤ n ∧ (n : ℤ) ≡ a [ZMOD D]

/-- The literal real endpoints, even when the interval is empty. -/
theorem mem_block {X : ℝ} {D : ℕ} {a : ℤ} {n : ℕ} :
    n ∈ block X D a ↔ X ≤ n ∧ (n : ℝ) < 2 * X ∧ (n : ℤ) ≡ a [ZMOD D] := by
  rw [block,mem_filter,mem_range,Nat.lt_ceil]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

/-- The zero class is the set of multiples of D. -/
theorem mem_block_zero {X : ℝ} {D n : ℕ} :
    n ∈ block X D 0 ↔ X ≤ n ∧ (n : ℝ) < 2 * X ∧ D ∣ n := by
  rw [mem_block,Int.modEq_zero_iff_dvd,Int.natCast_dvd,Int.natAbs_natCast]

/-- The least representative above the left endpoint is less than one step away. -/
theorem block_first {X : ℝ} {D : ℕ} (hD : 0 < D) (hd : (D : ℝ) ≤ X) (a : ℤ) :
    ∃ n₀ : ℕ, X ≤ n₀ ∧ (n₀ : ℝ) < X + D ∧ (n₀ : ℤ) ≡ a [ZMOD D] := by
  have hdp : 0 < (D : ℝ) := by exact_mod_cast hD
  let t := (X - a) / D
  let m : ℤ := a + D * ⌈t⌉
  have h1 : X ≤ (m : ℝ) := by
    unfold m
    push_cast
    have he := (div_le_iff₀ hdp).mp (Int.le_ceil t)
    linarith
  have h2 : (m : ℝ) < X + D := by
    unfold m
    push_cast
    have he := (lt_div_iff₀ hdp).mp (show (⌈t⌉ : ℝ) - 1 < (X - a) / D from
      sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one t))
    linarith
  have hm : 0 ≤ m := by exact_mod_cast (hdp.le.trans (hd.trans h1))
  refine ⟨m.toNat,?_,?_,?_⟩
  · exact_mod_cast (show X ≤ ((m.toNat : ℤ) : ℝ) by rw [Int.toNat_of_nonneg hm]; exact h1)
  · exact_mod_cast (show ((m.toNat : ℤ) : ℝ) < X+D by rw [Int.toNat_of_nonneg hm]; exact h2)
  · rw [Int.toNat_of_nonneg hm]
    exact (Int.modEq_iff_add_fac.mpr ⟨⌈t⌉,rfl⟩).symm

/-- Every permitted class occurs in a full dyadic block of length at least D. -/
theorem block_nonempty {X : ℝ} {D : ℕ} (hD : 0 < D) (hd : (D : ℝ) ≤ X) (a : ℤ) :
    (block X D a).Nonempty := by
  obtain ⟨n,hn,hn',ha⟩ := block_first hD hd a
  exact ⟨n,mem_block.mpr ⟨hn,by linarith,ha⟩⟩

/-- Exact parametrization starting from the first index in a residue class. -/
theorem block_progression {X : ℝ} {D n₀ : ℕ} {a : ℤ} (hD : 0 < D) (h0 : X ≤ n₀)
    (h1 : (n₀ : ℝ) < X + D) (ha : (n₀ : ℤ) ≡ a [ZMOD D]) :
    block X D a = (range ⌈(2*X - n₀) / D⌉₊).image (fun j => n₀ + D*j) := by
  have hdp : 0 < (D : ℝ) := by exact_mod_cast hD
  ext n
  rw [mem_block,mem_image]
  constructor
  · rintro ⟨hl,hu,hm⟩
    obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp (ha.trans hm.symm)
    have hr : (n : ℝ) = n₀ + (D : ℝ) * k := by exact_mod_cast hk
    have hn : 0 ≤ k := by
      by_contra! hneg
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_left hk' hdp.le]
    have hc : n₀ + D*k.toNat = n := by
      apply Nat.cast_injective (R := ℤ)
      rw [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg hn,hk]
    refine ⟨k.toNat,?_,hc⟩
    rw [mem_range,Nat.lt_ceil,lt_div_iff₀ hdp]
    rw [← hc] at hu
    push_cast at hu
    linarith
  · rintro ⟨j,hj,rfl⟩
    rw [mem_range,Nat.lt_ceil,lt_div_iff₀ hdp] at hj
    refine ⟨?_,?_,?_⟩
    · push_cast
      exact h0.trans (le_add_of_nonneg_right (by positivity))
    · push_cast
      linarith
    · exact (Int.modEq_iff_add_fac.mpr ⟨j,by push_cast; rfl⟩).symm.trans ha

/-- Both the exact length and the initial representative in one statement. -/
theorem block_start {X : ℝ} {D : ℕ} (hD : 0 < D) (hd : (D : ℝ) ≤ X) (a : ℤ) :
    ∃ n₀ : ℕ, X ≤ n₀ ∧ (n₀ : ℝ) < X + D ∧
      (block X D a).card = ⌈(2*X - n₀) / D⌉₊ ∧
      block X D a = (range (block X D a).card).image (fun j => n₀ + D*j) := by
  obtain ⟨n₀,h0,h1,ha⟩ := block_first hD hd a
  have hi : Function.Injective (fun j : ℕ => n₀ + D*j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel h)
  have hp := block_progression hD h0 h1 ha
  have hc := congrArg Finset.card hp
  rw [card_image_of_injective _ hi,card_range] at hc
  exact ⟨n₀,h0,h1,hc,by rw [hc]; exact hp⟩

/-- Parametrize the block by consecutive integers starting at zero. -/
theorem block_image {X : ℝ} {D : ℕ} (hD : 0 < D) (hd : (D : ℝ) ≤ X) (a : ℤ) :
    ∃ n₀ : ℕ, block X D a = (range (block X D a).card).image (fun j => n₀ + D*j) := by
  obtain ⟨n₀,_,_,_,hp⟩ := block_start hD hd a
  exact ⟨n₀,hp⟩

/-- The count is within two of the length divided by the modulus. -/
theorem block_card {X : ℝ} {D : ℕ} (hD : 0 < D) (hd : (D : ℝ) ≤ X) (a : ℤ) :
    |((block X D a).card : ℝ) - X/D| ≤ 2 := by
  obtain ⟨n,h0,h1,hc,_⟩ := block_start hD hd a
  have hp : 0 < (D : ℝ) := by exact_mod_cast hD
  have hz : 0 < 2 * X - n := by linarith
  have hl := Nat.le_ceil ((2*X-n)/D)
  have hu := Nat.ceil_lt_add_one (div_pos hz hp).le
  have h2 := div_le_div_of_nonneg_right (by linarith : 2*X-n ≤ X) hp.le
  have h3 := (div_lt_div_iff_of_pos_right hp).mpr (show X-D < 2*X-n by linarith)
  rw [sub_div,div_self hp.ne'] at h3
  rw [hc,abs_le]
  constructor <;> linarith

end OddZeta.Asym
end

/-! ## Passage between primitive indices and reduced fractions (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Matrix

/-- Positive reduced pairs (numerator first), before imposing a target residual. -/
def allowed (S : Finset Nat.Primes) (P D : ℕ) (X : ℝ) (f : ℕ × ℕ) : Prop :=
  0 < f.1 ∧ 0 < f.2 ∧ X ≤ f.2 ∧ (f.2 : ℝ) < 2*X ∧ f.1.Coprime f.2 ∧
    sPart S f.1 = P ∧ sPart S f.2 = D

/-- The exact set counted in the theorem, in the positive integers. -/
def fractions (S : Finset Nat.Primes) (P D : ℕ) (X ξ Δ : ℝ) : Set (ℕ × ℕ) :=
  {f | allowed S P D X f ∧ |(f.2 : ℝ)*ξ - f.1| < Δ}

variable {S : Finset Nat.Primes}

/-- A unit modulo the prime product is coprime to any supported number. -/
theorem unit_coprime {a P : ℕ} (ha : a.Coprime (primeBase S)) (hp : sPart S P = P) :
    a.Coprime P := by
  have he : a.Coprime (sPart S P) := by
    rw [sPart,Nat.coprime_prod_right_iff]
    exact fun p h => (Nat.coprime_prod_right_iff.mp ha p h).pow_right _
  rwa [hp] at he

namespace Window

variable (w : Window S)

/-- Scaling out the two prescribed parts identifies the target inequalities. -/
theorem inside_iff (ξ : ℝ) (i : Z2) :
    inside (w.lattice ξ *ᵥ point i) ↔
      w.X ≤ w.D * (i 0 : ℝ) ∧ w.D * (i 0 : ℝ) < 2 * w.X ∧
        |(w.D : ℝ) * i 0 * ξ - w.P * (i 1 : ℝ)| < w.delta := by
  rw [inside, w.fst,w.snd,one_le_div w.X_pos,div_lt_iff₀ w.X_pos,
    abs_div,abs_of_pos w.delta_pos,div_lt_one w.delta_pos]

/-- Exact arithmetic reduction including both divisibility and coprimality. -/
theorem scaled_iff (ξ : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (w.P * a, w.D * b) ∈ fractions S w.P w.D w.X ξ w.delta ↔
      pair (b,a) ∈ primitiveSet (w.lattice ξ) (primeBase S) := by
  have hp := Nat.mul_pos w.P_pos ha
  have hd := Nat.mul_pos w.D_pos hb
  simp only [fractions, Set.mem_ofPred_eq, allowed, primitiveSet, candidates, units,
    common, w.inside_iff, pair, Matrix.cons_val_zero,Matrix.cons_val_one,
    Int.natAbs_natCast,Int.cast_natCast, hp,hd,Nat.cast_mul,
    sPart_exact S w.hP ha.ne', sPart_exact S w.hD hb.ne', true_and]
  rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨⟨hx,hy,⟨⟨_,_⟩,_,hab⟩,ha',hb'⟩,hz⟩
    exact ⟨⟨⟨hb',ha'⟩,hx,hy,hz⟩,hab.symm⟩
  · rintro ⟨⟨⟨hb',ha'⟩,hx,hy,hz⟩,hba⟩
    exact ⟨⟨hx,hy,⟨⟨w.coprime,(unit_coprime hb' w.hP).symm⟩,
      unit_coprime ha' w.hD,hba.symm⟩,ha',hb'⟩,hz⟩

/-- The denominator index is necessarily positive. -/
theorem first_pos {ξ : ℝ} {i : Z2} (hi : inside (w.lattice ξ *ᵥ point i)) : 0 < i 0 := by
  have he := (w.inside_iff ξ i).mp hi
  have hx := w.X_pos.trans_le he.1
  exact Int.cast_pos.mp (pos_of_mul_pos_right hx (Nat.cast_nonneg _))

/-- Positivity of the numerator index once the lower endpoint is large enough. -/
theorem second_pos {ξ : ℝ} (hξ : 0 < ξ) (hx : 1 ≤ w.X * ξ) {i : Z2}
    (hi : inside (w.lattice ξ *ᵥ point i)) : 0 < i 1 := by
  have he := (w.inside_iff ξ i).mp hi
  have hl := hx.trans (mul_le_mul_of_nonneg_right he.1 hξ.le)
  have hu := (abs_lt.mp he.2.2).2.trans_le w.delta_le
  exact Int.cast_pos.mp (pos_of_mul_pos_right (by linarith : 0 < w.P * (i 1 : ℝ))
    (Nat.cast_nonneg _))

/-- Strip a fraction down to its denominator and numerator coordinates. -/
def reducePair (f : ℕ × ℕ) : Z2 := pair (f.2 / w.D, f.1 / w.P)

/-- Recover a positive fraction by rescaling the two coordinates. -/
def restore (i : Z2) : ℕ × ℕ := (w.P * (i 1).natAbs, w.D * (i 0).natAbs)

/-- Rescaling is a left inverse on the permitted positive pairs. -/
theorem restore_reduce {f : ℕ × ℕ} (hf : allowed S w.P w.D w.X f) :
    w.restore (w.reducePair f) = f := by
  obtain ⟨_,_,_,_,_,hp,hd⟩ := hf
  have h1 : w.P ∣ f.1 := hp ▸ sPart_dvd S f.1
  have h2 : w.D ∣ f.2 := hd ▸ sPart_dvd S f.2
  simp only [restore,reducePair,pair,Matrix.cons_val_zero,Matrix.cons_val_one,Int.natAbs_natCast,
    Nat.mul_div_cancel' h1,Nat.mul_div_cancel' h2,Prod.mk.eta]

/-- Stripping is a right inverse on the positive integral quadrant. -/
theorem reduce_restore {i : Z2} (h0 : 0 < i 0) (h1 : 0 < i 1) :
    w.reducePair (w.restore i) = i := by
  ext j
  fin_cases j <;> simp [reducePair,restore,pair,Nat.mul_div_cancel_left _ w.P_pos,
    Nat.mul_div_cancel_left _ w.D_pos,Int.natAbs_of_nonneg h0.le,Int.natAbs_of_nonneg h1.le]

end Window

end OddZeta.Curve.Plane
end

/-! ## Uniform prescribed-part asymptotic for positive fractions (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Matrix

variable {S : Finset Nat.Primes} {ξ ε : ℝ}

namespace Window

variable (w : Window S)

/-- Positive numerator indices inside the signed primitive count. -/
def positive (ξ : ℝ) : Set Z2 :=
  {i ∈ primitiveSet (w.lattice ξ) (primeBase S) | 0 < i 1}

/-- The reduced-coordinate map is a bijection onto the positive part. -/
theorem stripping (ξ : ℝ) : Set.BijOn w.reducePair (fractions S w.P w.D w.X ξ w.delta)
    (w.positive ξ) := by
  refine ⟨?_,?_,?_⟩
  · intro f hf
    have he := w.restore_reduce hf.1
    have hpair : (w.P * (f.1 / w.P), w.D * (f.2 / w.D)) = f := by
      simpa only [restore,reducePair,pair,Matrix.cons_val_zero,Matrix.cons_val_one,
        Int.natAbs_natCast] using he
    have h' : (w.P * (f.1 / w.P), w.D * (f.2 / w.D)) ∈
        fractions S w.P w.D w.X ξ w.delta := hpair.symm ▸ hf
    have ha := Nat.pos_of_mul_pos_left h'.1.1
    have hb := Nat.pos_of_mul_pos_left h'.1.2.1
    exact ⟨(w.scaled_iff ξ ha hb).mp h',Nat.cast_pos.mpr ha⟩
  · intro f hf g hg he
    exact (w.restore_reduce hf.1).symm.trans ((congrArg w.restore he).trans (w.restore_reduce hg.1))
  · rintro i ⟨hi,h1⟩
    have h0 := w.first_pos hi.1.2
    have hpair : pair ((i 0).natAbs,(i 1).natAbs) = i := by
      ext j
      fin_cases j <;> simp [pair,Int.natAbs_of_nonneg h0.le,Int.natAbs_of_nonneg h1.le]
    refine ⟨w.restore i,?_, w.reduce_restore h0 h1⟩
    exact (w.scaled_iff ξ (Int.natAbs_pos.mpr h1.ne') (Int.natAbs_pos.mpr h0.ne')).mpr
      (by rw [hpair]; exact hi)

/-- Finiteness of the literal pairs being counted. -/
theorem fractions_finite (ξ : ℝ) : (fractions S w.P w.D w.X ξ w.delta).Finite :=
  Set.Finite.of_injOn (w.stripping ξ).mapsTo (w.stripping ξ).injOn
    ((primitive_finite (w.nonsingular ξ) (primeBase S)).sep _)

/-- The signed and positive counts agree for large X. -/
theorem positive_eq (hξ : 0 < ξ) (hx : 1 ≤ w.X * ξ) :
    w.positive ξ = primitiveSet (w.lattice ξ) (primeBase S) :=
  Set.Subset.antisymm (fun _ hi => hi.1)
    (fun _ hi => ⟨hi,w.second_pos hξ hx hi.1.2⟩)

end Window

/-- Prescribed prime powers in the strip, including the initially bounded range
where the target can also contain indices with nonpositive numerator. -/
theorem count (hξ : 0 < ξ) (hr : RidoutStrip S ξ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Window S,
      |((fractions S w.P w.D w.X ξ w.delta).ncard : ℝ) - 2 * leading S * w.H| ≤
        C * w.X ^ ε * Real.sqrt w.H := by
  obtain ⟨C,hC,h⟩ := primitive_count hξ hr he
  have hc := leading_pos S
  refine ⟨C + 2 * leading S / ξ, by positivity, fun w => ?_⟩
  rw [(w.stripping ξ).ncard_eq]
  have hx := Real.one_le_rpow w.X_one he.le
  have ha : 0 ≤ C * w.X ^ ε * Real.sqrt w.H := by positivity
  have hb : 0 ≤ 2 * leading S / ξ * w.X ^ ε * Real.sqrt w.H := by positivity
  rw [add_mul,add_mul,abs_sub_le_iff]
  have hs := abs_sub_le_iff.mp (h w)
  refine ⟨?_,?_⟩
  · have hi : w.positive ξ ⊆ primitiveSet (w.lattice ξ) (primeBase S) := fun _ hi => hi.1
    have hn := Set.ncard_le_ncard hi (primitive_finite (w.nonsingular ξ) _)
    exact (sub_le_sub_right (Nat.cast_le.mpr hn) _).trans (hs.1.trans (le_add_of_nonneg_right hb))
  by_cases ht : 1 ≤ w.X * ξ
  · rw [w.positive_eq hξ ht]
    exact hs.2.trans (le_add_of_nonneg_right hb)
  have hm := w.H_le.trans ((le_div_iff₀ hξ).mpr (le_of_not_ge ht))
  have hl : 2 * leading S * w.H ≤ 2 * leading S / ξ := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (hl.trans
    ((le_mul_of_one_le_right (by positivity) hx).trans
      ((le_mul_of_one_le_right (by positivity) w.sqrt_one).trans (le_add_of_nonneg_left ha))))

end OddZeta.Curve.Plane
end

/-! ## Uniform lower bound and existence of a closest fraction (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Filter Finset

/-- Absolute error in the usual rational approximation convention. -/
def approximation (ξ : ℝ) (f : ℕ × ℕ) : ℝ := |ξ - (f.1 : ℝ) / f.2|

/-- Convert between the residual and the usual error. -/
theorem approximation_mul (ξ : ℝ) {f : ℕ × ℕ} (hq : 0 < f.2) :
    (f.2 : ℝ) * approximation ξ f = |(f.2 : ℝ)*ξ - f.1| := by
  have hp : 0 < (f.2 : ℝ) := by exact_mod_cast hq
  unfold approximation
  conv_lhs => lhs; rw [← abs_of_pos hp]
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hp.ne']

variable {S : Finset Nat.Primes} {ξ ε δ X : ℝ} {P D : ℕ}

/-- Fractions no worse than a known witness form a finite set. -/
theorem bounded_allowed (hξ : 0 < ξ) {u : ℝ} (hu : 0 ≤ u) :
    {f | allowed S P D X f ∧ approximation ξ f ≤ u}.Finite := by
  let T := range ⌈2*X*(ξ+u)⌉₊ ×ˢ range ⌈2*X⌉₊
  refine T.finite_toSet.subset ?_
  rintro f ⟨hf,ha⟩
  obtain ⟨_,hq,_,hx,_⟩ := hf
  have hp : 0 < (f.2 : ℝ) := by exact_mod_cast hq
  have he : (f.1 : ℝ) / f.2 ≤ ξ + u := by linarith [(abs_le.mp ha).1]
  have ht := (div_le_iff₀ hp).mp he
  have hb : (f.1 : ℝ) < 2*X*(ξ+u) := by
    linarith [mul_lt_mul_of_pos_right hx (by positivity : 0 < ξ+u)]
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hb),mem_range.mpr (Nat.lt_ceil.mpr hx)⟩

/-- An admissible witness suffices for attainment of the unrestricted minimum. -/
theorem closest (hξ : 0 < ξ) {f : ℕ × ℕ} (hf : allowed S P D X f) :
    ∃ b, allowed S P D X b ∧ ∀ a, allowed S P D X a →
      approximation ξ b ≤ approximation ξ a := by
  have ht := bounded_allowed (S := S) (P := P) (D := D) (X := X) hξ
    (show 0 ≤ approximation ξ f from abs_nonneg _)
  obtain ⟨b,hb,hmin⟩ := ht.toFinset.exists_min_image (approximation ξ)
    (ht.toFinset_nonempty.mpr ⟨f,hf,le_rfl⟩)
  have hb' := ht.mem_toFinset.mp hb
  refine ⟨b,hb'.1,fun a ha => ?_⟩
  rcases le_total (approximation ξ a) (approximation ξ f) with h|h
  · exact hmin a (ht.mem_toFinset.mpr ⟨ha,h⟩)
  · exact hb'.2.trans h

/-- The product of the exact parts is the exact part of the product. -/
theorem allowed_product {f : ℕ × ℕ} (hf : allowed S P D X f) :
    sPart S ((f.1 : ℤ) * f.2).natAbs = P * D := by
  obtain ⟨hp,hq,_,_,_,ha,hb⟩ := hf
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,sPart_mul S hp.ne' hq.ne',ha,hb]

/-- The uniform lower estimate includes the complement of the strip, since any
counterexample would automatically have residual less than two. -/
theorem best_lower (hr : RidoutStrip S ξ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (P D : ℕ), (P : ℝ) * D ≤ X →
      ∀ f, allowed S P D X f →
      (P : ℝ) * D / X^2 * X^(-ε) ≤ approximation ξ f := by
  obtain ⟨c,hc,h⟩ := hr (ε/4) (by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).eventually (eventually_ge_atTop (4/c))]
    with X hX hbig
  intro P D hpd f hf
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hq : 0 < (f.2 : ℝ) := by exact_mod_cast hf.2.1
  have hu := hf.2.2.2.1
  have ht := Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr he.le)
  by_contra! ha
  have hstrip : |(f.2 : ℝ)*ξ-f.1| ≤ 3 := by
    rw [← approximation_mul ξ hf.2.1]
    calc
      _ ≤ 2*X * ((P : ℝ)*D/X^2 * X^(-ε)) :=
        mul_le_mul hu.le ha.le (abs_nonneg _) (by positivity)
      _ ≤ 2*X * (X/X^2 * 1) := by gcongr
      _ ≤ 3 := by field_simp; linarith
  have hrid := h f.1 f.2 (by exact_mod_cast hf.1.ne') (by exact_mod_cast hf.2.1.ne')
    (by push_cast; exact hstrip)
  rw [allowed_product hf] at hrid
  push_cast at hrid
  rw [abs_of_pos hq,← approximation_mul ξ hf.2.1] at hrid
  have hg : 4 * X^(-ε) ≤ c * (f.2 : ℝ)^(-(ε/4)) := by
    have hsq : (f.2 : ℝ) ≤ X^2 := by nlinarith
    have hl := Real.rpow_le_rpow_of_nonpos hq hsq (by linarith : -(ε/4) ≤ 0)
    have hp : (X^2)^(-(ε/4)) = X^(ε/2) * X^(-ε) := by
      rw [← Real.rpow_natCast_mul hx.le 2,← Real.rpow_add hx]
      congr 1
      push_cast
      ring
    rw [hp] at hl
    have hm := (div_le_iff₀ hc).mp hbig
    exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ X^(-ε))).trans
      (by rw [mul_comm (X ^ (ε/2)),mul_assoc]; exact mul_le_mul_of_nonneg_left hl hc.le)
  have hf' : (f.2 : ℝ) * (f.2 * approximation ξ f) <
      c * (P * (D : ℝ)) * (f.2 : ℝ)^(-(ε/4)) := by
    calc
      _ = (f.2 : ℝ)^2 * approximation ξ f := by ring
      _ < (2*X)^2 * ((P : ℝ)*D/X^2 * X^(-ε)) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg _))
          (mul_lt_mul_of_pos_left ha (by positivity))
      _ = ((P : ℝ)*D) * (4 * X^(-ε)) := by field_simp; ring
      _ ≤ _ := by
        rw [mul_comm c, mul_assoc ((P : ℝ)*D) c]
        exact mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (P : ℝ)*D)
  exact (not_lt_of_ge hrid) hf'

end OddZeta.Curve.Plane
end

/-! ## Two-sided asymptotics for the attained minimum (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Filter

variable {S : Finset Nat.Primes} {ξ ε δ X : ℝ} {P D : ℕ}

/-- If the area grows as a fixed positive power, the main term dominates. -/
theorem main_dominates {ν C : ℝ} (hν : 0 < ν) (S : Finset Nat.Primes) :
    ∀ᶠ X : ℝ in atTop,
      C * X^(ν/4) * Real.sqrt (X^ν) < 2 * leading S * X^ν := by
  have hp : 0 < 2 * leading S := mul_pos (by norm_num) (leading_pos _)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < ν/4)).eventually
      (eventually_gt_atTop (C/(2*leading S)))] with X hx ht
  have hh : C < 2 * leading S * X^(ν/4) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hp).mp ht
  have hu := mul_lt_mul_of_pos_right hh
    (by positivity : 0 < X ^ (ν/4) * Real.sqrt (X^ν))
  rw [mul_assoc C]
  refine hu.trans_eq ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx.le, mul_assoc,← Real.rpow_add hx,
    ← Real.rpow_add hx]
  congr 2
  ring

/-- At a power scale the primitive count furnishes a witness in every
allowed residue configuration. -/
theorem best_upper (hξ : 0 < ξ) (hr : RidoutStrip S ξ) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (P D : ℕ), sPart S P = P → sPart S D = D → P.Coprime D →
      (P : ℝ) * D ≤ X^(1-δ) →
      ∃ f, allowed S P D X f ∧ approximation ξ f ≤ (P : ℝ) * D / X^2 * X^ε := by
  let ν := min δ ε
  have hν : 0 < ν := lt_min hd he
  obtain ⟨C,_,hb⟩ := count hξ hr (by positivity : 0 < ν/4)
  filter_upwards [eventually_ge_atTop (2 : ℝ),main_dominates (C := C) hν S]
    with X hX hm
  intro P D hP hD hc hpd
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have ha : (P : ℝ)*D*X^ν ≤ X := by
    calc
      _ ≤ X^(1-δ) * X^δ := mul_le_mul hpd (Real.rpow_le_rpow_of_exponent_le hx1
        (min_le_left _ _)) (by positivity) (by positivity)
      _ = X := by rw [← Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
  let w : Window S := ⟨P,D,X,X^ν,hP,hD,hc,hX,Real.one_le_rpow hx1 hν.le,ha⟩
  have hpos : 0 < (fractions S P D X ξ w.delta).ncard := by
    have ht := (abs_sub_le_iff.mp (hb w)).2
    have hh : 0 < ((fractions S P D X ξ w.delta).ncard : ℝ) := by
      change 2 * leading S * X^ν - ((fractions S P D X ξ w.delta).ncard : ℝ) ≤
        C * X^(ν/4) * Real.sqrt (X^ν) at ht
      linarith
    exact Nat.cast_pos.mp hh
  obtain ⟨f,hf⟩ := (Set.ncard_pos (w.fractions_finite ξ)).mp hpos
  refine ⟨f,hf.1,?_⟩
  have hl : X * approximation ξ f ≤ w.delta :=
    (mul_le_mul_of_nonneg_right hf.1.2.2.1 (abs_nonneg _)).trans
      ((approximation_mul ξ hf.1.2.1).trans_le hf.2.le)
  have hf' : approximation ξ f ≤ (P : ℝ)*D / X^2 * X^ν := by
    apply (mul_le_mul_iff_right₀ hx).mp
    refine hl.trans (le_of_eq ?_)
    change (P : ℝ)*D*X^ν/X = X * _
    field_simp
  exact hf'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
    (min_le_right _ _)) (by positivity))

/-- Precise meaning of the subpower estimate, including attainment of the
minimum over positive reduced fractions with prescribed numerator and denominator parts. -/
def Best (S : Finset Nat.Primes) (ξ : ℝ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ P D : ℕ, sPart S P = P → sPart S D = D → P.Coprime D → (P : ℝ)*D ≤ X^(1-δ) →
      ∃ f, allowed S P D X f ∧
        (∀ a, allowed S P D X a → approximation ξ f ≤ approximation ξ a) ∧
        (P : ℝ)*D/X^2 * X^(-ε) ≤ approximation ξ f ∧
        approximation ξ f ≤ (P : ℝ)*D/X^2 * X^ε

/-- The dyadic minimum is the prescribed scale times a subpower factor. -/
theorem best (hξ : 0 < ξ) (hr : RidoutStrip S ξ) : Best S ξ := by
  intro δ ε hd he
  filter_upwards [eventually_ge_atTop (1 : ℝ),best_lower hr he,best_upper hξ hr hd he]
    with X hx hlo hhi
  intro P D hP hD hc hpd
  obtain ⟨a,ha,hu⟩ := hhi P D hP hD hc hpd
  obtain ⟨f,hf,hbest⟩ := closest hξ ha
  have hl := hpd.trans (Real.rpow_le_self_of_one_le hx (by linarith))
  exact ⟨f,hf,hbest,hlo P D hl f hf,(hbest a ha).trans hu⟩

end OddZeta.Curve.Plane
end

/-! ## Prescribed parts for the seventh value and each fixed error (§§8–9) -/

noncomputable section
namespace OddZeta.Curve

open Plane PrimeLogs Kernel

/-- The prescribed-part counting statement with the error constant quantified
before the two scales and the two supported integers. -/
def Prescribed (S : Finset Nat.Primes) (ξ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ P D : ℕ,
    sPart S P = P → sPart S D = D → P.Coprime D →
      ∀ X H : ℝ, 2 ≤ X → 1 ≤ H → H ≤ X / ((P : ℝ)*D) →
        let Δ := (P : ℝ)*D*H/X
        (fractions S P D X ξ Δ).Finite ∧
        |((fractions S P D X ξ Δ).ncard : ℝ) - 2 * leading S * H| ≤
          C * X ^ ε * Real.sqrt H

/-- The entire argument in the plane only needs the two-variable strip estimate. -/
theorem RidoutStrip.prescribed {S : Finset Nat.Primes} {ξ : ℝ}
    (h : RidoutStrip S ξ) (hp : 0 < ξ) : Prescribed S ξ ∧ Best S ξ := by
  refine ⟨?_,best hp h⟩
  intro ε he
  obtain ⟨C,hC,hcount⟩ := Plane.count hp h he
  refine ⟨C,hC,?_⟩
  intro P D hP hD hc X H hX hH hle
  have hp' : 0 < P := hP ▸ sPart_pos S P
  have hd' : 0 < D := hD ▸ sPart_pos S D
  have ha : (P : ℝ)*D*H ≤ X := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hle
  let w : Window S := ⟨P,D,X,H,hP,hD,hc,hX,hH,ha⟩
  exact ⟨w.fractions_finite ξ,hcount w⟩

/-- Both assertions of the prescribed-powers theorem under the coordinate form of (C). -/
theorem CoordinateSubspace.prescribed (hyp : CoordinateSubspace) (S : Finset Nat.Primes)
    {ξ : ℝ} (hp : 0 < ξ) (hx : (ξ : ℂ) ∈ curvePeriodField) (hi : Irrational ξ) :
    Prescribed S ξ ∧ Best S ξ :=
  (hyp.ridout S hx hi).prescribed hp

/-- The same theorem under the full integer subspace input. -/
theorem IntegerSubspace.prescribed (hyp : IntegerSubspace) (S : Finset Nat.Primes)
    {ξ : ℝ} (hp : 0 < ξ) (hx : (ξ : ℂ) ∈ curvePeriodField) (hi : Irrational ξ) :
    Prescribed S ξ ∧ Best S ξ :=
  hyp.toCoordinate.prescribed S hp hx hi

/-- Irrationality alone, in addition to (C), suffices for the application to ζ(7). -/
theorem CoordinateSubspace.seven_prescribed (hyp : CoordinateSubspace)
    (hi : Irrational (zetaReal 7)) (S : Finset Nat.Primes) :
    Prescribed S (zetaReal 7) ∧ Best S (zetaReal 7) :=
  hyp.prescribed S (zetaReal_pos (by decide)) (zeta_mem (by decide)) hi

variable {T : RowTheory Gamma ℚ_[2]}

/-- The applications to all fixed positive-index errors, with explicit inputs. -/
theorem CoordinateSubspace.errors_prescribed (hyp : CoordinateSubspace)
    (E : GeometricInput T) (test : T.FixedLine) (S : Finset Nat.Primes)
    (n : ℕ) {u : ℕ} (hu : 0 < u) :
    Prescribed S (J 4 u n) ∧ Best S (J 4 u n) :=
  hyp.prescribed S (J_pos 4 n hu) (error_mem 4 n hu) (Kernel.seven_errors E test n hu).irrational

/-- For the exponent, count and minimum at order seven, (C) and
irrationality of the one real value suffice for every fixed error. -/
theorem CoordinateSubspace.seven_from_irrational (hyp : CoordinateSubspace)
    (hi : Irrational (zetaReal 7)) :
    (reducedExponent (zetaReal 7) = 2 ∧ irrationalityExponent (zetaReal 7) = 2) ∧
    (∀ S, Prescribed S (zetaReal 7) ∧ Best S (zetaReal 7)) ∧
    ∀ n u, 0 < u →
      (reducedExponent (J 4 u n) = 2 ∧ irrationalityExponent (J 4 u n) = 2) ∧
      ∀ S, Prescribed S (J 4 u n) ∧ Best S (J 4 u n) := by
  refine ⟨hyp.seven_of_irrational hi, hyp.seven_prescribed hi, ?_⟩
  intro n u hu
  have hirr : Irrational (J 4 u n) := by
    rw [rectangle 4 n hu]
    exact (hi.sub_ratCast (R 4 u n)).ratCast_mul (Z_ne n)
  exact ⟨hyp.exponent (error_mem 4 n hu) hirr,
    fun S => hyp.prescribed S (J_pos 4 n hu) (error_mem 4 n hu) hirr⟩

/-- Corollary 9.2 under precisely the coordinate version of (C)
and the geometric and fixed-line inputs from the single-column argument. -/
theorem CoordinateSubspace.seven_corollary (hyp : CoordinateSubspace)
    (E : GeometricInput T) (test : T.FixedLine) :
    (reducedExponent (zetaReal 7) = 2 ∧ irrationalityExponent (zetaReal 7) = 2) ∧
    (∀ S, Prescribed S (zetaReal 7) ∧ Best S (zetaReal 7)) ∧
    ∀ n u, 0 < u →
      (reducedExponent (J 4 u n) = 2 ∧ irrationalityExponent (J 4 u n) = 2) ∧
      ∀ S, Prescribed S (J 4 u n) ∧ Best S (J 4 u n) :=
  hyp.seven_from_irrational (E.seventh test).2.2

/-- The order-seven exponent, counting and minimum corollary, with all
dependencies visible at the level of the two external inputs. -/
theorem IntegerSubspace.seven_corollary (hyp : IntegerSubspace) (E : GeometricInput T)
    (test : T.FixedLine) :
    (reducedExponent (zetaReal 7) = 2 ∧ irrationalityExponent (zetaReal 7) = 2) ∧
    (∀ S, Prescribed S (zetaReal 7) ∧ Best S (zetaReal 7)) ∧
    ∀ n u, 0 < u →
      (reducedExponent (J 4 u n) = 2 ∧ irrationalityExponent (J 4 u n) = 2) ∧
      ∀ S, Prescribed S (J 4 u n) ∧ Best S (J 4 u n) :=
  ⟨hyp.toCoordinate.seven E test,
    hyp.toCoordinate.seven_prescribed (E.seventh test).2.2,
    fun n _ hu => ⟨hyp.toCoordinate.seven_errors E test n hu,
      fun S => hyp.toCoordinate.errors_prescribed E test S n hu⟩⟩

end OddZeta.Curve
end

/-! ## The support convention and the displayed loop constants (§§8–9) -/

noncomputable section
namespace OddZeta.Curve

open Finset

/-- The local-part equality encodes exactly positivity and containment of the
prime support. It automatically excludes zero, even for the empty set of primes. -/
theorem supported_iff (S : Finset Nat.Primes) (d : ℕ) :
    sPart S d = d ↔ 0 < d ∧ ∀ p : Nat.Primes, p.val ∣ d → p ∈ S := by
  constructor
  · intro h
    have hp : 0 < d := h ▸ sPart_pos S d
    refine ⟨hp,fun p hd => ?_⟩
    by_contra hn
    have ht := sPart_factor S d p
    rw [h,ite_eq_right hn] at ht
    exact (p.property.factorization_pos_of_dvd hp.ne' hd).ne' ht
  · rintro ⟨hp,h⟩
    refine Nat.eq_of_factorization_eq (sPart_pos S d).ne' hp.ne' (fun p => ?_)
    by_cases hpr : p.Prime
    · have ht := sPart_factor S d ⟨p,hpr⟩
      dsimp only at ht
      rw [ht]
      split
      · rfl
      · exact (Nat.factorization_eq_zero_of_not_dvd (fun hd => by
          have := h ⟨p,hpr⟩ hd
          contradiction)).symm
    · rw [Nat.factorization_eq_zero_of_not_prime _ hpr,
        Nat.factorization_eq_zero_of_not_prime _ hpr]

/-- The rational series factor has the usual integer-exponent expression. -/
theorem factor_eq (s : ℕ) : (factor s : ℂ) = 1 - 2^((1 : ℤ) - s) := by
  rw [zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0),zpow_one,zpow_natCast]
  simp [factor,div_eq_mul_inv]

/-- The integral formula with the factor exactly in the convention of the paper. -/
theorem curve_formula {s : ℕ} (hs : 2 ≤ s) :
    riemannZeta s = (-1 : ℂ)^s / ((1 - 2^((1 : ℤ)-s))*tau) * integral s ∧
      riemannZeta s ∈ curvePeriodField := by
  constructor
  · rw [← factor_eq, loop_formula hs]
  · rw [← zetaReal_eq hs]
    exact zeta_mem hs

/-- Sixth Bernoulli number from the integer sum recurrence. -/
theorem bernoulli_six : bernoulli 6 = 1 / 42 := by
  have h5 := bernoulli'_eq_zero_of_odd (n := 5) (by decide) (by decide)
  have h := sum_bernoulli' 7
  norm_num [sum_range_succ, Nat.choose,bernoulli'_four,h5] at h
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
  linarith

/-- The polynomial displayed at order seven, evaluated at any complex argument. -/
theorem bernoulli_seven (x : ℂ) :
    Polynomial.aeval x (Polynomial.bernoulli 7) =
      x^7 - 7/2*x^6 + 7/2*x^5 - 7/6*x^3 + 1/6*x := by
  have h3 := bernoulli_eq_zero_of_odd (n := 3) (by decide) (by decide)
  have h4 : bernoulli 4 = -1/30 :=
    (bernoulli_eq_bernoulli'_of_ne_one (by decide)).trans bernoulli'_four
  have h5 := bernoulli_eq_zero_of_odd (n := 5) (by decide) (by decide)
  have h7 := bernoulli_eq_zero_of_odd (n := 7) (by decide) (by decide)
  norm_num [Polynomial.bernoulli, sum_range_succ, Nat.choose, Polynomial.aeval_monomial,
    h3,h4,h5,bernoulli_six,h7]
  ring

/-- The signed prefactor of the ordinary order-seven loop. -/
theorem loop_seven : riemannZeta 7 = -64 / (63 * tau) * integral 7 := by
  have h := loop_formula (s := 7) (by decide)
  norm_num [factor] at h
  rw [h]
  field_simp [tau_ne]

end OddZeta.Curve
end

#lint+ docBlameThm
