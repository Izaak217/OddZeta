module

import Batteries.Tactic.Lint
public import OddZeta.BettiRows
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # OddZeta.TateActions · v0.3.1 -/

@[expose] public section

/-! ## A fourth-root test for the Kummer coordinate (§3.4)

One finite cover detects the obstruction to splitting. If every commutator
fixed the positive fourth root of two, all its conjugates would be real.
Their squares would be equal, forcing the square root of two to be rational.
-/

namespace OddZeta
open scoped Real

/-- The absolute Galois group using the algebraic numbers in the complex plane. -/
abbrev Gamma := AlgNumbers ≃ₐ[ℚ] AlgNumbers

/-- A positive real algebraic lift of the endpoint of the interval to the fourth cover. -/
noncomputable def fourthRoot : AlgNumbers :=
  ⟨((√(√2) : ℝ) : ℂ), mem_algebraicClosure_iff.mpr (by
    apply IsAlgebraic.of_pow (n := 4) (by decide)
    have e : (√(√2)) ^ 4 = 2 := by
      rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by norm_num)]
    rw [← Complex.ofReal_pow, e, Complex.ofReal_ofNat]
    simpa using (isAlgebraic_ratCast ℚ (2 : ℚ) (A := ℂ)))⟩

/-- The chosen lift is a fourth root of two. -/
theorem fourthRoot_pow : fourthRoot ^ 4 = 2 := by
  apply (algebraMap AlgNumbers ℂ).injective
  rw [map_pow, map_ofNat]
  change ((√(√2) : ℝ) : ℂ) ^ 4 = 2
  rw [← Complex.ofReal_pow, show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]

/-- Complex conjugation on the algebraic closure. -/
noncomputable def conjugation : Gamma :=
  (Complex.conjAe.restrictScalars ℚ).algebraicClosure

/-- Compatibility of conjugation with the complex embedding. -/
theorem conjugation_apply (x : AlgNumbers) :
    ((conjugation x : AlgNumbers) : ℂ) = starRingEnd ℂ (x : ℂ) := rfl

/-- The fourth root cannot be fixed by all commutators. -/
theorem fourthRoot_noncommuting :
    ∃ g h : Gamma, (g * h) fourthRoot ≠ (h * g) fourthRoot := by
  by_contra! he
  have hc : conjugation fourthRoot = fourthRoot := by
    apply Subtype.ext
    exact Complex.conj_ofReal _
  have hf (g : Gamma) : g (fourthRoot ^ 2) = fourthRoot ^ 2 := by
    have h := he conjugation g
    change conjugation (g fourthRoot) = g (conjugation fourthRoot) at h
    rw [hc] at h
    have hh := (conjugation_apply (g fourthRoot)).symm.trans
      (congrArg (fun a : AlgNumbers => (a : ℂ)) h)
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hh
    have hv : (g fourthRoot) ^ 4 = 2 := by rw [← map_pow, fourthRoot_pow, map_ofNat]
    have hw := congrArg (algebraMap AlgNumbers ℂ) hv
    rw [map_pow, map_ofNat] at hw
    change ((g fourthRoot : AlgNumbers) : ℂ) ^ 4 = 2 at hw
    rw [hr, ← Complex.ofReal_pow] at hw
    have heq : r ^ 4 = 2 := by exact_mod_cast hw
    have heq' : r ^ 2 = √2 := by
      apply (pow_left_inj₀ (sq_nonneg r) (Real.sqrt_nonneg 2) (by decide : 2 ≠ 0)).mp
      rw [← pow_mul, Real.sq_sqrt (by norm_num)]
      exact heq
    rw [map_pow]
    apply Subtype.ext
    change ((g fourthRoot : AlgNumbers) : ℂ) ^ 2 = ((√(√2) : ℝ) : ℂ) ^ 2
    rw [hr, ← Complex.ofReal_pow, heq', ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  let : IsAlgClosed AlgNumbers := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ)
    (fourthRoot ^ 2)).mpr hf
  have h := congrArg (algebraMap AlgNumbers ℂ) hq
  rw [← IsScalarTower.algebraMap_apply, map_pow] at h
  change (q : ℂ) = ((√(√2) : ℝ) : ℂ) ^ 2 at h
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)] at h
  exact irrational_sqrt_two ⟨q, by exact_mod_cast h⟩

/-- The only Kummer comparison needed from the cover. A trivial action on
the Tate line and zero translation fixes the endpoint on the fourth cover. -/
def Triangular.deck {ι : Type} (T : Triangular ι Gamma ℚ_[2]) (i : ι) : Prop :=
  ∀ g, T.t g = 1 → T.b g i = 0 → g fourthRoot = fourthRoot

/-- A retraction would kill the translation on the entire Tate kernel,
contradicting the explicit fourth-root action. -/
theorem Triangular.kummer {ι : Type} (T : Triangular ι Gamma ℚ_[2]) (i : ι)
    (h : T.deck i) : ¬ ∃ u : ℚ_[2], ∀ g, T.b g i + u * T.t g ^ T.w i = u := by
  rintro ⟨u, hu⟩
  obtain ⟨g, k, hne⟩ := fourthRoot_noncommuting
  have ht := (T.divide_eq (a := g*k) (b := k*g) (by rw [map_mul, map_mul, mul_comm])).1
  have hb := hu ((g*k)⁻¹ * (k*g))
  rw [ht, one_pow, mul_one, add_eq_right] at hb
  have he := h _ ht hb
  exact hne (by simpa using (congrArg (g*k) he).symm)

end OddZeta

/-! ## An explicit infinite-order dyadic Tate parameter (§3.4)

Cyclotomic irreducibility supplies the residue 3 at each finite level.
Compactness supplies a single element mapping to 3 on the full tower.
-/

namespace OddZeta

open Polynomial

/-- The unit-valued cyclotomic character restricted to the absolute Galois group. -/
noncomputable def chi : Gamma →* ℤ_[2]ˣ :=
  (cyclotomicCharacter AlgNumbers 2).comp (MulSemiringAction.toRingAut Gamma AlgNumbers)

/-- The inverse character of the negative Tate twist, in the dyadic field. -/
noncomputable def tate : Gamma →* ℚ_[2] where
  toFun g := ((chi g).val : ℚ_[2])⁻¹
  map_one' := by simp
  map_mul' g h := by simp [mul_comm]

/-- At every level ≥ 2 some automorphism acts by cubing. -/
theorem chi_mod_three (n : ℕ) (hn : 2 ≤ n) :
    ∃ g : Gamma, PadicInt.toZModPow n (chi g).val = 3 := by
  let : IsAlgClosed AlgNumbers := IsAlgClosure.isAlgClosed ℚ
  have hlt : 3 < 2 ^ n := by
    exact lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot AlgNumbers (2 ^ n)
  have hcop : Nat.Coprime 3 (2 ^ n) := (by decide : Nat.Coprime 3 2).pow_right n
  have he : IsConjRoot ℚ z (z ^ 3) := by
    have hi := cyclotomic.irreducible_rat (by positivity : 0 < 2 ^ n)
    exact (hz.minpoly_eq_cyclotomic_of_irreducible hi).symm.trans
      ((hz.pow_of_coprime 3 hcop).minpoly_eq_cyclotomic_of_irreducible hi)
  obtain ⟨g, hg⟩ := he.symm.exists_algEquiv
  have h : g z = z ^ (PadicInt.toZModPow n (chi g).val).val :=
    cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut Gamma AlgNumbers g) z hz.pow_eq_one
  have eq := hz.pow_inj (ZMod.val_lt _) hlt (h.symm.trans hg)
  exact ⟨g, by rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow n (chi g).val), eq]; norm_num⟩

/-- The full tower admits a common lift of cubing. -/
theorem chi_three : ∃ g : Gamma, (chi g).val = 3 := by
  let : IsAlgClosed AlgNumbers := IsAlgClosure.isAlgClosed ℚ
  have hc : Continuous (fun g => (chi g).val) :=
    Units.continuous_val.comp (cyclotomicCharacter.continuous 2 ℚ AlgNumbers)
  change (3 : ℤ_[2]) ∈ Set.range (fun g => (chi g).val)
  rw [← (isCompact_range hc).isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt 2 hε
  obtain ⟨g, hg⟩ := chi_mod_three (k + 2) (by omega)
  refine ⟨_, ⟨g, rfl⟩, lt_of_le_of_lt ?_ hk⟩
  rw [dist_eq_norm]
  refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ ↑(2 : ℕ))
    (by omega : -((k+2 : ℕ) : ℤ) ≤ -(k : ℤ)))
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, map_ofNat, hg, sub_self]

/-- The inverse Tate parameter has an element with pairwise distinct powers. -/
theorem tate_infinite : ∃ g : Gamma, Function.Injective (fun n : ℕ => tate g ^ n) := by
  obtain ⟨g, hg⟩ := chi_three
  have he : tate g = (3 : ℚ_[2])⁻¹ := by
    change ((chi g).val : ℚ_[2])⁻¹ = _
    rw [hg]
    exact congrArg Inv.inv (PadicInt.coe_natCast (p := 2) 3)
  refine ⟨g, ?_⟩
  intro i j h
  simp only [he, inv_pow, inv_inj] at h
  apply (pow_right_strictMono₀ (by decide : 1 < (3 : ℕ))).injective
  exact_mod_cast h

end OddZeta

/-! ## The conditional period theorems (§3)

This module exposes the exact geometric inputs separately from the fixed-line
implication. Constructs over schemes and the comparison of their realizations
are not provided by the coordinate lemmas.
-/

namespace OddZeta

/-- Odd orders greater than one. -/
abbrev Order := {s : ℕ // 1 < s ∧ Odd s}

/-- Adjoin the Kummer index to the list of odd orders. -/
def degree : Option Order → ℕ
  | none => 1
  | some s => s.val

/-- The coordinates of the two-dimensional extensions. -/
noncomputable def period : Option Order → ℂ
  | none => Real.log 2
  | some s => riemannZeta s.val

/-- One more index for the split Tate coordinate. -/
noncomputable def periods : Option (Option Order) → ℂ
  | none => tau
  | some i => period i

/-- The exact inputs concerning the geometric realizations. The group,
coefficient field, Tate character and period coordinates are fixed.
The test itself is a separate hypothesis, uniform in all presented systems. -/
structure Realizations (R : RowTheory Gamma ℚ_[2]) where
  /-- Matrices in a basis adapted to the weight filtration. -/
  T : Triangular (Option Order) Gamma ℚ_[2]
  /-- The diagonal is the inverse cyclotomic character to the indicated power. -/
  t_eq : T.t = tate
  /-- The weights are those of the summands. -/
  w_eq : T.w = degree
  /-- Admissibility of the split row on the sum of the two lines. -/
  split : R.presented Bool (fun g => pairRow (tate g)) (pairRow tau)
  /-- Admissibility of the chosen rows in the comparison bases.
  Index one comes from the pair with endpoints, the others from the pullbacks. -/
  rows : ∀ i, R.presented Bool (fun g => pairRow (T.b g i)) (pairRow (period i))
  /-- The consequence of the full-faithfulness and comparison theorems
  on morphisms to the trivial system. -/
  morphisms : ∀ s : Order, T.homComparison (some s)
  /-- Transport of the arithmetic action to the endpoint of the fourth cover. -/
  cover : T.deck none

/-- Distinct indices have distinct weights, including weight one. -/
theorem degree_injective : Function.Injective degree := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact False.elim (j.property.1.ne h)
  · exact False.elim (i.property.1.ne h.symm)
  · exact congrArg some (Subtype.ext h)

/-- Restriction to any list of indices. -/
def Triangular.select {ι G K σ : Type} [Group G] [Field K] (T : Triangular ι G K)
    (f : σ → ι) : Triangular σ G K where
  t := T.t
  w := T.w ∘ f
  b g := T.b g ∘ f
  comp g h i := T.comp g h (f i)

/-- Nonsplitting and all other group-theoretic requirements survive an injective choice. -/
theorem Triangular.Regular.select {ι G K σ : Type} [Group G] [Field K]
    {T : Triangular ι G K} (ht : T.Regular) {f : σ → ι} (hf : Function.Injective f) :
    (T.select f).Regular where
  inj := ht.inj.comp hf
  pos i := ht.pos (f i)
  inf := ht.inf
  nonsplit i := ht.nonsplit (f i)

namespace Realizations

variable {R : RowTheory Gamma ℚ_[2]} (D : Realizations R)

/-- Simultaneous nonsplitting and separation of the weights are derived. -/
theorem regular : D.T.Regular where
  inj := D.w_eq.symm ▸ degree_injective
  pos i := by
    rw [D.w_eq]
    cases i with
    | none => exact Nat.one_pos
    | some s => exact Nat.zero_lt_one.trans s.property.1
  inf := by rw [D.t_eq]; exact tate_infinite
  nonsplit i := by
    cases i with
    | none => exact D.T.kummer none D.cover
    | some s =>
      apply D.T.no_retraction _ _ _ (D.morphisms s)
      · rw [D.w_eq]; exact s.property.1
      · rw [D.w_eq]; exact s.property.2

include D in
/-- The joint theorem for every finite injective list of extension indices,
with the Tate period included. No final odd-zeta theorem is used. -/
theorem independent {σ : Type} [Fintype σ] (test : R.FixedLine)
    {f : σ → Option Order} (hf : Function.Injective f) :
    AlgebraicIndependent AlgNumbers (fun i : Option σ => periods (i.map f)) := by
  apply (D.T.select f).independent (D.regular.select hf) R test
  rintro (_ | i)
  · simpa only [Triangular.select, Triangular.point, Option.elim_none, D.t_eq,
      Option.map_none, periods] using D.split
  · simpa only [Triangular.select, Triangular.point, Option.elim_some,
      Pi.zero_apply, Function.comp_apply, add_zero, Option.map_some, periods] using D.rows (f i)

include D in
/-- The odd-zeta subfamily of Theorem 3.1 for an arbitrary finite set of orders. -/
theorem odd_zeta_independent {ι : Type} [Fintype ι] (test : R.FixedLine)
    {s : ι → Order} (hs : Function.Injective s) :
    AlgebraicIndependent AlgNumbers
      (fun i : Option (Option ι) => periods (i.map (Option.map s))) := by
  apply D.independent test
  rintro (_ | i) (_ | j) h
  · rfl
  · cases h
  · cases h
  · exact congrArg some (hs (Option.some.inj h))

include D in
/-- The short argument at every odd order greater than one, with the actual
two-coordinate column. This theorem does not use the joint result. -/
theorem shifted_column (test : R.FixedLine) (s : Order) (Z r : ℚ) (hZ : Z ≠ 0) :
    Transcendental ℚ ((Z : ℂ) * (riemannZeta s.val - r)) :=
  D.T.one_column D.regular R test (some s) (D.rows (some s)) Z r hZ

include D in
/-- Conditional transcendence of each individual odd value. -/
theorem zeta_transcendental (test : R.FixedLine) (s : Order) :
    Transcendental ℚ (riemannZeta s.val) := by
  simpa using D.shifted_column test s 1 0 one_ne_zero

include D in
/-- Transfer the result to the real Dirichlet series. -/
theorem real_transcendental (test : R.FixedLine) (s : Order) :
    Transcendental ℚ (zetaReal s.val) := by
  apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  change Transcendental ℚ (zetaReal s.val : ℂ)
  rw [zetaReal_eq s.property.1]
  exact D.zeta_transcendental test s

include D in
/-- Order seven explicitly, including the original real irrationality target. -/
theorem seven (test : R.FixedLine) :
    Transcendental ℚ (riemannZeta 7) ∧ Transcendental ℚ (zetaReal 7) ∧
    Irrational (zetaReal 7) := by
  let s : Order := ⟨7, by decide, ⟨3, rfl⟩⟩
  have h := D.real_transcendental test s
  exact ⟨by simpa [s] using D.zeta_transcendental test s, h, h.irrational⟩

end Realizations
end OddZeta

/-! ## Independence after the changes used for the actual errors -/

namespace OddZeta

/-- The real slope in the seventh-order theorem. -/
noncomputable def kappa7 : ℝ := (128 / 225) * Real.log 2 ^ 4

/-- The imaginary unit as an algebraic number. -/
noncomputable def algI : AlgNumbers :=
  ⟨Complex.I, mem_algebraicClosure_iff.mpr (by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg)⟩

/-- Replace the normalized Tate period, the Kummer coordinate, and the odd
periods simultaneously. The replacement of log 2 can have any positive degree. -/
theorem Realizations.change {R : RowTheory Gamma ℚ_[2]} (D : Realizations R)
    (test : R.FixedLine) {ι : Type} [Fintype ι] {s : ι → Order} (hs : Function.Injective s)
    (Z r : ι → ℚ) (hZ : ∀ i, Z i ≠ 0) (c : ℚ) (hc : c ≠ 0) (d : ℕ) (hd : d ≠ 0) :
    AlgebraicIndependent AlgNumbers (fun j : Option (Option ι) =>
      j.elim (Real.pi : ℂ) fun k => k.elim ((c : ℂ) * (Real.log 2 : ℂ) ^ d)
        fun i => (Z i : ℂ) * (riemannZeta (s i).val - r i)) := by
  let a : Option (Option ι) → AlgNumbers := fun j =>
    j.elim (2 * algI)⁻¹ fun k => k.elim (c : AlgNumbers) (fun i => (Z i : AlgNumbers))
  let b : Option (Option ι) → AlgNumbers := fun j =>
    j.elim 0 fun k => k.elim 0 (fun i => -(Z i : AlgNumbers) * r i)
  let n : Option (Option ι) → ℕ := fun j => j.elim 1 fun k => k.elim d (fun _ => 1)
  have ha : ∀ j, a j ≠ 0 := by
    rintro (_ | (_ | i))
    · exact inv_ne_zero (mul_ne_zero (by norm_num)
        (show algI ≠ 0 from fun e => Complex.I_ne_zero (congrArg Subtype.val e)))
    · exact Rat.cast_ne_zero.mpr hc
    · exact Rat.cast_ne_zero.mpr (hZ i)
  have hn : ∀ j, n j ≠ 0 := by
    rintro (_ | (_ | i))
    · exact one_ne_zero
    · exact hd
    · exact one_ne_zero
  convert affine_powers (D.odd_zeta_independent test hs) a b n ha hn using 1
  funext j
  rcases j with (_ | (_ | i))
  · simp only [a, b, n, Option.elim_none, Option.map_none, periods, pow_one, map_zero,
      add_zero, map_inv₀, map_mul, map_ofNat, tau]
    change (Real.pi : ℂ) = (2 * Complex.I)⁻¹ * _
    rw [show 2 * (Real.pi : ℂ) * Complex.I = 2 * Complex.I * Real.pi by ring,
      inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  · simp [a, b, n, periods, period]
  · simp only [a, b, n, Option.elim_some, Option.map_some, periods, period,
      map_ratCast, pow_one, map_mul, map_neg]
    ring

/-- Corollary with the original logarithm. -/
theorem Realizations.log_errors {R : RowTheory Gamma ℚ_[2]} (D : Realizations R)
    (test : R.FixedLine) {ι : Type} [Fintype ι] {s : ι → Order} (hs : Function.Injective s)
    (Z r : ι → ℚ) (hZ : ∀ i, Z i ≠ 0) :
    AlgebraicIndependent AlgNumbers (fun j : Option (Option ι) =>
      j.elim (Real.pi : ℂ) fun k => k.elim (Real.log 2 : ℂ)
        fun i => (Z i : ℂ) * (riemannZeta (s i).val - r i)) := by
  simpa only [Rat.cast_one, pow_one, one_mul] using
    D.change test hs Z r hZ 1 one_ne_zero 1 one_ne_zero

/-- Corollary with the slope at seven replacing the logarithm. -/
theorem Realizations.kappa_errors {R : RowTheory Gamma ℚ_[2]} (D : Realizations R)
    (test : R.FixedLine) {ι : Type} [Fintype ι] {s : ι → Order} (hs : Function.Injective s)
    (Z r : ι → ℚ) (hZ : ∀ i, Z i ≠ 0) :
    AlgebraicIndependent AlgNumbers (fun j : Option (Option ι) =>
      j.elim (Real.pi : ℂ) fun k => k.elim (kappa7 : ℂ)
        fun i => (Z i : ℂ) * (riemannZeta (s i).val - r i)) := by
  have h : (kappa7 : ℂ) = ((128 / 225 : ℚ) : ℂ) * (Real.log 2 : ℂ) ^ 4 := by
    unfold kappa7
    push_cast
    rfl
  rw [h]
  exact D.change test hs Z r hZ _ (by norm_num) _ (by decide)

end OddZeta

/-! ## Independence of prime quadratic characters (§3)

For arbitrary distinct primes, any nonempty subproduct has a square root
outside the rationals. This computes the full mod-two rank without any
Kummer image theorem or restriction on ramification at two.
-/

namespace OddZeta.PrimeLogs

open Finset
open scoped Real

/-- The positive lift of a prime through the fourth-power covering. -/
noncomputable def root (p : Nat.Primes) : AlgNumbers :=
  ⟨((√(√(p.val : ℝ)) : ℝ) : ℂ), mem_algebraicClosure_iff.mpr (by
    apply IsAlgebraic.of_pow (n := 4) (by decide)
    rw [← Complex.ofReal_pow, show 4 = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
    exact isAlgebraic_natCast _)⟩

/-- The fourth power is the endpoint. -/
theorem root_four (p : Nat.Primes) : root p ^ 4 = (p.val : AlgNumbers) := by
  apply (algebraMap AlgNumbers ℂ).injective
  rw [map_pow, map_natCast]
  change ((√(√(p.val : ℝ)) : ℝ) : ℂ) ^ 4 = _
  rw [← Complex.ofReal_pow, show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

/-- The endpoint is never zero. -/
theorem root_ne (p : Nat.Primes) : root p ≠ 0 := by
  intro h
  have he := root_four p
  rw [h, zero_pow (by decide : 4 ≠ 0)] at he
  exact (Nat.cast_ne_zero.mpr p.property.ne_zero) he.symm

/-- Quadratic sign of an automorphism, with 1 recording negation. -/
noncomputable def bit (g : Gamma) (p : Nat.Primes) : ZMod 2 := by
  classical
  exact if g (root p ^ 2) = root p ^ 2 then 0 else 1

/-- The multiplicative sign encoded by a bit. -/
noncomputable def sign (a : ZMod 2) : AlgNumbers := if a = 0 then 1 else -1

/-- The two representatives of a residue class. -/
theorem dichotomy : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Addition of bits corresponds to multiplication of signs. -/
theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  rcases dichotomy a with rfl | rfl <;> rcases dichotomy b with rfl | rfl <;>
    simp [sign, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Galois action on the square root. -/
theorem act (g : Gamma) (p : Nat.Primes) :
    g (root p ^ 2) = sign (bit g p) * (root p ^ 2) := by
  classical
  have h : g (root p ^ 2) ^ 2 = (root p ^ 2) ^ 2 := by
    rw [← map_pow, ← pow_mul, show 2 * 2 = 4 by decide, root_four, map_natCast]
  by_cases e : g (root p ^ 2) = root p ^ 2
  · simp [bit, e, sign]
  · have h' := (eq_or_eq_neg_of_sq_eq_sq _ _ h).resolve_left e
    rw [bit, ite_eq_right e, h']
    simp [sign]

variable {P : Type}

/-- A nonempty product of distinct primes is not a square. -/
theorem nonsquare {p : P → Nat.Primes} (hp : Function.Injective p)
    (S : Finset P) (hs : S.Nonempty) : ¬IsSquare (∏ i ∈ S, (p i).val) := by
  intro h
  have hsf : Squarefree (∏ i ∈ S, (p i).val) := by
    apply squarefree_prod_of_pairwise_isCoprime
    · intro i _ j _ hij
      apply Nat.coprime_iff_isRelPrime.mp
      exact (Nat.coprime_primes (p i).property (p j).property).mpr
        (fun e => hij (hp (Subtype.ext e)))
    · exact fun i _ => (Nat.prime_iff.mp (p i).property).squarefree
  obtain ⟨i, hi⟩ := hs
  exact (p i).property.not_dvd_one
    ((dvd_prod_of_mem (fun j => (p j).val) hi).trans
      (hsf.dvd_of_isSquare_mul (by simpa using h)))

/-- Converting a sum of bits to a product of signs. -/
theorem sign_sum (f : P → ZMod 2) (S : Finset P) :
    sign (∑ i ∈ S, f i) = ∏ i ∈ S, sign (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | @insert a S ha ih => rw [sum_insert ha, prod_insert ha, sign_add, ih]

/-- A parity relation would make a square root rational by Galois descent. -/
theorem some_odd {p : P → Nat.Primes} (hp : Function.Injective p)
    (S : Finset P) (hs : S.Nonempty) :
    ∃ g : Gamma, (∑ i ∈ S, bit g (p i)) ≠ 0 := by
  by_contra! h
  let : IsAlgClosed AlgNumbers := IsAlgClosure.isAlgClosed ℚ
  let x := ∏ i ∈ S, root (p i) ^ 2
  have hinv (g : Gamma) : g x = x := by
    unfold x
    rw [map_prod]
    simp_rw [act]
    rw [prod_mul_distrib, ← sign_sum, h g]
    simp [sign]
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr hinv
  apply nonsquare hp S hs
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨q, ?_⟩
  apply (algebraMap ℚ AlgNumbers).injective
  rw [map_mul, hq, ← sq, map_natCast, Nat.cast_prod]
  unfold x
  rw [← prod_pow]
  exact prod_congr rfl (fun i _ => by rw [← pow_mul, show 2 * 2 = 4 by decide, root_four])

/-- The quadratic characters are independent over the field with two elements. -/
theorem bit_independent [Fintype P] {p : P → Nat.Primes} (hp : Function.Injective p) :
    LinearIndependent (ZMod 2) (fun i g => bit g (p i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let S := univ.filter (fun j => c j ≠ 0)
  have hs : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨g, hg⟩ := some_odd hp S hs
  apply hg
  have he := congrFun hc g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  unfold S
  rw [sum_filter]
  refine Eq.trans (sum_congr rfl (g := fun j => c j * bit g (p j)) ?_) he
  intro j _
  change (if c j ≠ 0 then bit g (p j) else 0) = c j * bit g (p j)
  generalize c j = a
  rcases dichotomy a with rfl | rfl <;> simp

end OddZeta.PrimeLogs

/-! ## Fourth covers and the second binary digit (§3)

We work with inverse translates for the cohomological row, in accord with
duality. Only elements with trivial Tate character enter the calculation.
The second binary digit on a commutator is the quadratic character of the
original automorphism, even at the prime two.
-/

namespace OddZeta.PrimeLogs

/-- A commutator with the real structure. -/
noncomputable def delta (g : Gamma) : Gamma := (g * conjugation)⁻¹ * (conjugation * g)

/-- Every multiplicative character kills the commutator. -/
theorem delta_tate (t : Gamma →* ℚ_[2]) (g : Gamma) : t (delta g)⁻¹ = 1 := by
  have he : t (conjugation * g) = t (g * conjugation) := by
    rw [map_mul, map_mul, mul_comm]
  rw [delta, mul_inv_rev, inv_inv, map_mul, ← he, ← map_mul, inv_mul_cancel, map_one]

/-- Rationality of the real structure on a positive lift. -/
theorem conjugation_root (p : Nat.Primes) : conjugation (root p) = root p :=
  Subtype.ext (Complex.conj_ofReal _)

/-- The imaginary unit changes sign. -/
theorem conjugation_algI : conjugation algI = -algI := Subtype.ext Complex.conj_I

/-- On the fourth roots the commutator acts through the quadratic characters. -/
theorem delta_action (g : Gamma) (p : Nat.Primes) :
    delta g (root p) = sign (bit g p) * root p := by
  change (g * conjugation).symm ((conjugation * g) (root p)) = _
  rw [AlgEquiv.symm_apply_eq, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    map_mul, conjugation_root, map_mul]
  have e := act g p
  rw [map_pow] at e
  rcases dichotomy (bit g p) with h | h
  · rw [h] at e ⊢
    simp only [sign, ite_true, one_mul, map_one] at e ⊢
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with he | he <;>
      rw [he] <;> simp [conjugation_root]
  · rw [h] at e ⊢
    simp only [sign, one_ne_zero, ite_false, neg_one_mul, map_neg, map_one] at e ⊢
    have hi : algI ^ 2 = -1 := by
      apply (algebraMap AlgNumbers ℂ).injective
      rw [map_pow, map_neg, map_one]
      exact Complex.I_sq
    have hsq : g (root p) ^ 2 = (algI * root p) ^ 2 := by rw [e, mul_pow, hi, neg_one_mul]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with he | he <;>
      rw [he] <;> simp [conjugation_algI, conjugation_root]

/-- A power of the imaginary unit equal to a real sign has exponent
twice the corresponding bit modulo four. -/
theorem fourth_exponent (a : ZMod (2 ^ 2)) (b : ZMod 2) (h : algI ^ a.val = sign b) :
    a.val = 2 * b.val := by
  have hi : IsPrimitiveRoot algI 4 :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap AlgNumbers ℂ)
      Complex.isPrimitiveRoot_I (algebraMap AlgNumbers ℂ).injective
  apply hi.pow_inj (ZMod.val_lt a) (by have := ZMod.val_lt b; omega)
  rw [h]
  rcases dichotomy b with rfl | rfl
  · simp [sign]
  · have e : algI ^ 2 = -1 := by
      apply (algebraMap AlgNumbers ℂ).injective
      rw [map_pow, map_neg, map_one]
      exact Complex.I_sq
    simp [sign, show (1 : ZMod 2).val = 1 by decide, e]

/-- Decode a dyadic integer whose residue modulo four is even. -/
theorem half_digit (a : ℤ_[2]) (b : ZMod 2)
    (h : (PadicInt.toZModPow 2 a).val = 2 * b.val) :
    ∃ y : ℤ_[2], a = 2 * y ∧ PadicInt.toZMod y = b := by
  have hr : (a - 2 * (b.val : ℤ_[2])) ∈ RingHom.ker (PadicInt.toZModPow 2) := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_ofNat, map_natCast, sub_eq_zero]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using
      congrArg (fun n : ℕ => (n : ZMod (2 ^ 2))) h
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hr
  obtain ⟨c, hc⟩ := hr
  refine ⟨b.val + 2 * c, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add.mp hc]
    push_cast
    ring
  · rw [map_add, map_mul, map_natCast, map_ofNat, ZMod.natCast_zmod_val,
      show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]

variable {ι : Type}

/-- Power-cover compatibility for one coordinate. Inverse appears because
the deck transformation is on homology and our matrices act on cohomology. -/
def FourthCover (T : Triangular ι Gamma ℚ_[2]) (i : ι) (p : Nat.Primes) : Prop :=
  ∀ a, T.t a⁻¹ = 1 → ∃ z : ℤ_[2], T.b a⁻¹ i = (z : ℚ_[2]) ∧
    a (root p) = algI ^ (PadicInt.toZModPow 2 z).val * root p

/-- Division by two gives precisely the quadratic character after reduction. -/
theorem second_digit {T : Triangular ι Gamma ℚ_[2]} {i : ι} {p : Nat.Primes}
    (h : FourthCover T i p) (g : Gamma) :
    ∃ y : ℤ_[2], T.b (delta g)⁻¹ i = 2 * (y : ℚ_[2]) ∧ PadicInt.toZMod y = bit g p := by
  obtain ⟨z, hz, he⟩ := h (delta g) (delta_tate T.t g)
  rw [delta_action] at he
  obtain ⟨y, hy, hb⟩ := half_digit z _ (fourth_exponent _ _
    (mul_right_cancel₀ (root_ne p) he.symm))
  refine ⟨y, ?_, hb⟩
  rw [hz, hy, PadicInt.coe_mul]
  exact congrArg (fun a : ℚ_[2] => a * y) (PadicInt.coe_natCast (p := 2) 2)

end OddZeta.PrimeLogs

/-! ## Lifting the sign rank to the rational dyadic field -/

namespace OddZeta.PrimeLogs

open Finset
variable {P A : Type} [Fintype P]

/-- Pointwise form of the independence criterion. -/
theorem independence_iff {K : Type} [Field K] {f : P → A → K} :
    LinearIndependent K f ↔
      ∀ c : P → K, (∀ a, ∑ i, c i * f i a = 0) → ∀ i, c i = 0 := by
  rw [Fintype.linearIndependent_iff]
  have he (c : P → K) (a : A) :
      (∑ i, c i • f i) a = ∑ i, c i * f i a := by
    rw [Finset.sum_apply]
    rfl
  simp only [funext_iff, he, Pi.zero_apply]

/-- A dependent family of integral-valued functions would have a relation
with integral coefficients, one of which is a unit. The index set A may
be infinite. -/
theorem lift_independent (f : P → A → ℤ_[2])
    (h : LinearIndependent (ZMod 2) (fun i a => PadicInt.toZMod (f i a))) :
    LinearIndependent ℚ_[2] (fun i a => (f i a : ℚ_[2])) := by
  rw [independence_iff] at h ⊢
  intro c hc i
  by_contra hi
  obtain ⟨m, _, hm⟩ := exists_max_image univ (fun j => ‖c j‖) ⟨i, mem_univ _⟩
  have hn : c m ≠ 0 := norm_pos_iff.mp
    ((norm_pos_iff.mpr hi).trans_le (hm _ (mem_univ i)))
  let d : P → ℤ_[2] := fun j =>
    ⟨c j / c m, by rw [PadicInt.mem_subring_iff, norm_div]; exact div_le_one_of_le₀ (hm j (mem_univ _)) (norm_nonneg _)⟩
  have hd : d m = 1 := PadicInt.ext (div_self hn)
  have hz (a : A) : (∑ j, d j * f j a) = 0 := by
    apply PadicInt.ext
    rw [PadicInt.coe_sum, PadicInt.coe_zero]
    calc
      _ = (∑ j, c j * (f j a : ℚ_[2])) / c m := by
        rw [sum_div]
        apply sum_congr rfl
        intro j _
        change c j / c m * (f j a : ℚ_[2]) = _
        rw [div_mul_eq_mul_div]
      _ = 0 := by rw [hc a, zero_div]
  have hr (a : A) : ∑ j, PadicInt.toZMod (d j) * PadicInt.toZMod (f j a) = 0 := by
    simpa only [map_sum, map_mul, map_zero] using congrArg PadicInt.toZMod (hz a)
  have he := h (fun j => PadicInt.toZMod (d j)) hr m
  rw [hd, map_one] at he
  exact one_ne_zero he

/-- Full rank of the projected translation space on the weight-one block.
This conclusion is obtained from the fourth covers alone. -/
theorem log_span {ι : Type} {T : Triangular ι Gamma ℚ_[2]} (j : P → ι)
    {p : P → Nat.Primes} (hp : Function.Injective p)
    (cover : ∀ i, FourthCover T (j i) (p i)) :
    Submodule.span ℚ_[2] (Set.range (fun g : Gamma => fun i => T.b (delta g)⁻¹ (j i))) = ⊤ := by
  choose f hf he using fun i g => second_digit (cover i) g
  have hr := bit_independent hp
  have hi : LinearIndependent ℚ_[2] (fun i g => (f i g : ℚ_[2])) := by
    apply lift_independent
    simpa only [he] using (show LinearIndependent (ZMod 2)
      (fun i g => bit g (p i)) from hr)
  let v : P → Gamma → ℚ_[2] := fun i g => T.b (delta g)⁻¹ (j i)
  change Submodule.span ℚ_[2] (Set.range (flip v)) = ⊤
  rw [span_flip_eq_top_iff_linearIndependent, independence_iff]
  intro c hc i
  apply independence_iff.mp hi c _ i
  intro g
  have h := hc g
  simp only [v, hf] at h
  apply mul_left_cancel₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)
  rw [mul_zero, mul_sum]
  simpa only [mul_left_comm (2 : ℚ_[2])] using h

end OddZeta.PrimeLogs

/-! ## Separating whole blocks of equal weight

A projection is prescribed on one entire eigenspace. Each interpolation
step preserves that projection while eliminating a different eigenvalue.
Finite-index subgroups have the same translation span. -/

namespace OddZeta.Triangular

open Finset MvPolynomial

variable {ι G K : Type} [Group G] [Field K]

/-- A finite version of the spectral projector that permits repeated weights. -/
theorem project_block (W : Submodule K (ι → K)) (d : ι → K)
    (stable : ∀ v ∈ W, (fun j => d j * v j) ∈ W)
    (i : ι) (x : ι → K) (proj : ∃ v ∈ W, ∀ j, d j = d i → v j = x j) (s : Finset ι) :
    ∃ v ∈ W, (∀ j, d j = d i → v j = x j) ∧ ∀ j ∈ s, d j ≠ d i → v j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v, hv, hi⟩ := proj
    exact ⟨v, hv, hi, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨v, hv, hi, hz⟩ := ih
    by_cases hj : d j = d i
    · refine ⟨v, hv, hi, ?_⟩
      intro k hk e
      rcases mem_insert.mp hk with rfl | hk
      · exact (e hj).elim
      · exact hz k hk e
    refine ⟨_, W.smul_mem (d i - d j)⁻¹ (W.sub_mem (stable v hv) (W.smul_mem (d j) hv)),
      ?_, ?_⟩
    · intro k hk
      change (d i - d j)⁻¹ * (d k * v k - d j * v k) = x k
      rw [hk, ← sub_mul, inv_mul_cancel_left₀ (sub_ne_zero.mpr (Ne.symm hj)), hi k hk]
    · intro k hk e
      change (d i - d j)⁻¹ * (d k * v k - d j * v k) = 0
      rcases mem_insert.mp hk with rfl | hk
      · rw [sub_self, mul_zero]
      · rw [hz k hk e, mul_zero, mul_zero, sub_self, mul_zero]

/-- A stable space surjecting onto each block is full. -/
theorem full_blocks [Fintype ι] (W : Submodule K (ι → K)) (d : ι → K)
    (stable : ∀ v ∈ W, (fun j => d j * v j) ∈ W)
    (proj : ∀ i, ∀ x : ι → K, ∃ v ∈ W, ∀ j, d j = d i → v j = x j) :
    ∀ x : ι → K, x ∈ W := by
  classical
  intro x
  let delta := fun i j : ι => if j = i then x i else 0
  have he : x = ∑ i, delta i := by
    funext j
    simp [delta]
  rw [he]
  apply W.sum_mem
  intro i _
  obtain ⟨v, hv, hi, hz⟩ := project_block W d stable i (delta i) (proj i _) univ
  have e : delta i = v := by
    funext j
    by_cases h : d j = d i
    · exact (hi j h).symm
    · exact (ite_eq_right (ne_of_apply_ne d h)).trans (hz j (mem_univ _) h).symm
  rw [e]
  exact hv

variable (T : Triangular ι G K)

/-- Powers of each generator show that passing to a subgroup of finite
index does not shrink the translation span. -/
theorem trans_le [CharZero K] (H : Subgroup G) (hH : H.index ≠ 0) :
    T.trans ⊤ ≤ T.trans H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g, _, hg, rfl⟩
  obtain ⟨m, hm, _, hpow⟩ := H.exists_pow_mem_of_index_ne_zero hH g
  have h : T.b (g^m) ∈ T.trans H :=
    Submodule.subset_span ⟨_, hpow, by rw [map_pow, hg, one_pow], rfl⟩
  have he : T.b (g^m) = (m : K) • T.b g := funext (T.b_pow hg m)
  rw [he] at h
  have hv := (T.trans H).smul_mem (m : K)⁻¹ h
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at hv
  exact hv

/-- Enough arithmetic information for any finite set of weights.
In particular, the multiplicity of weight one may be arbitrary. -/
structure Blocks : Prop where
  /-- One element with infinite-order diagonal. -/
  inf : ∃ a, Function.Injective (fun n : ℕ => T.t a ^ n)
  /-- Surjectivity of the translation span on each entire weight space. -/
  proj : ∀ i, ∀ x : ι → K, ∃ v ∈ T.trans ⊤, ∀ j, T.w j = T.w i → v j = x j

/-- Polynomial separation with repeated weights, for all finite extensions. -/
theorem separates_blocks [CharZero K] [Fintype ι] (ht : T.Blocks)
    (H : Subgroup G) (hH : H.index ≠ 0) (p : MvPolynomial (Option ι) K)
    (hp : ∀ g ∈ H, eval (T.point g 0) p = 0) : p = 0 := by
  obtain ⟨a, ha⟩ := ht.inf
  have ball : ∀ x : ι → K, x ∈ T.trans ⊤ := by
    apply full_blocks (T.trans ⊤) (fun i => T.t a ^ T.w i)
      (T.stable ⊤ a (Subgroup.mem_top _))
    intro i x
    obtain ⟨v, hv, he⟩ := ht.proj i x
    exact ⟨v, hv, fun j hj => he j (ha hj)⟩
  obtain ⟨r, hr, _, har⟩ := H.exists_pow_mem_of_index_ne_zero hH a
  have he : Function.Injective (fun n : ℕ => T.t (a ^ r) ^ n) := by
    intro i j e
    simp only [map_pow, ← pow_mul] at e
    exact Nat.eq_of_mul_eq_mul_left hr (ha e)
  apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℕ => T.t (a ^ r) ^ n))
    (fun _ => Set.infinite_range_of_injective he)
  intro x hx
  obtain ⟨m, hm⟩ := hx none (Set.mem_univ _)
  let v := fun i => x (some i) - T.b ((a ^ r) ^ m) i
  have eq : x = T.point ((a ^ r) ^ m) v := by
    funext j
    cases j with
    | none => exact hm.symm.trans (map_pow T.t (a ^ r) m).symm
    | some j => simp [point, v]
  rw [eq, map_zero]
  exact T.extend_translations H p hp v (T.trans_le H hH (ball v)) _ (H.pow_mem har m)

/-- Fixed-line application for the combined family. -/
theorem independent_blocks [CharZero K] [Fintype ι]
    (ht : T.Blocks) (R : RowTheory G K) (test : R.FixedLine)
    (z : Option ι → ℂ)
    (base : ∀ i, R.presented Bool (fun g => pairRow (T.point g 0 i)) (pairRow (z i))) :
    AlgebraicIndependent AlgNumbers z := by
  classical
  apply algebraicIndependent_iff.mpr
  intro p hp
  have hb := R.box_rows (fun g => T.point g 0) z base p.totalDegree
  have hs (H : Subgroup G) (hH : H.index ≠ 0) : Submodule.span K
      (Set.range fun g : H => fun i => powerValue (T.point g.val 0) (boxIndex p.totalDegree i)) =
        ⊤ := by
    apply span_powerValue (fun g : H => T.point g.val 0) _ _ (boxIndex_injective _)
    intro q hq
    exact T.separates_blocks ht H hH q fun g hg => hq ⟨g, hg⟩
  have he := test _ _ _ hb hs (fun a => p.coeff (boxIndex _ a)) ((box_aeval p z).trans hp)
  apply MvPolynomial.eq_zero_iff.mpr
  intro d
  by_cases h : d ∈ p.support
  · obtain ⟨a, rfl⟩ := boxIndex_covers p d h
    exact congrFun he a
  · simpa only [mem_support_iff, not_not] using h

end OddZeta.Triangular

/-! ## Prime logarithms and odd zeta values in one test (§3)

The two lists of extension coordinates use the same absolute Galois group.
Surjectivity on each block is proved before any conclusion about periods.
-/

namespace OddZeta.PrimeLogs

/-- The geometric data of the pair with endpoints 1 and p. The power-cover
field asks only for the fourth-cover comparison on the Tate kernel. -/
structure PrimePair (R : RowTheory Gamma ℚ_[2]) (p : Nat.Primes) where
  /-- Arithmetic row coordinate. -/
  b : Gamma → ℚ_[2]
  /-- Multiplication of matrices. -/
  comp : ∀ g h, b (g*h) = b h + b g * tate h
  /-- Betti row of the path from 1 to the endpoint, in the two realizations. -/
  row : R.presented Bool (fun g => pairRow (b g)) (pairRow (Real.log p.val : ℂ))
  /-- Finite power-cover comparison on the Tate kernel. -/
  cover : ∀ a, tate a⁻¹ = 1 → ∃ z : ℤ_[2], b a⁻¹ = (z : ℚ_[2]) ∧
    a (root p) = algI ^ (PadicInt.toZModPow 2 z).val * root p

variable {R : RowTheory Gamma ℚ_[2]} (D : Realizations R) (L : ∀ p, PrimePair R p)
variable {P S : Type} (p : P → Nat.Primes) (s : S → Order)

/-- Simultaneous restriction to arbitrary finite lists, without assuming
that the two arithmetic images form a direct product. -/
noncomputable def join : Triangular (P ⊕ S) Gamma ℚ_[2] where
  t := tate
  w := Sum.elim (fun _ => 1) (fun j => (s j).val)
  b g := Sum.elim (fun i => (L (p i)).b g) (fun j => D.T.b g (some (s j)))
  comp g h k := by
    cases k with
    | inl i => simpa only [Sum.elim_inl, pow_one] using (L (p i)).comp g h
    | inr j =>
      simpa only [Sum.elim_inr, D.t_eq, D.w_eq, degree] using D.T.comp g h (some (s j))

/-- A full projected span lifts to vectors of the actual simultaneous
translation space. No arithmetic independence between blocks is used. -/
theorem log_projection [Fintype P] (hp : Function.Injective p) (x : P → ℚ_[2]) :
    ∃ v ∈ (join D L p s).trans ⊤, ∀ i, v (Sum.inl i) = x i := by
  let T := join D L p s
  have hc : ∀ i, FourthCover T (Sum.inl i) (p i) := fun i => (L (p i)).cover
  have hx : x ∈ Submodule.span ℚ_[2]
      (Set.range fun g : Gamma => fun i => T.b (delta g)⁻¹ (Sum.inl i)) := by
    rw [log_span Sum.inl hp hc]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    exact ⟨_, Submodule.subset_span
      ⟨_, Subgroup.mem_top _, delta_tate T.t g, rfl⟩, fun _ => rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv, he⟩ := hx
    obtain ⟨w, hw, hf⟩ := hy
    exact ⟨_, Submodule.add_mem _ hv hw, fun i => by simp only [Pi.add_apply, he, hf]⟩
  | smul a y _ hy =>
    obtain ⟨v, hv, he⟩ := hy
    exact ⟨_, Submodule.smul_mem _ a hv, fun i => by simp only [Pi.smul_apply, he]⟩

/-- The repeated weight is handled simultaneously and each odd weight
by a single nonzero translation. -/
theorem blocks [Fintype P] (hp : Function.Injective p) (hs : Function.Injective s) :
    (join D L p s).Blocks where
  inf := tate_infinite
  proj i x := by
    cases i with
    | inl a =>
      obtain ⟨v, hv, he⟩ := log_projection D L p s hp (fun k => x (Sum.inl k))
      refine ⟨v, hv, ?_⟩
      rintro (k | k) h
      · exact he k
      · exact ((s k).property.1.ne h.symm).elim
    | inr a =>
      obtain ⟨g, _, hg, hn⟩ := D.T.translation_exists D.regular ⊤
        (by rw [Subgroup.index_top]; exact one_ne_zero) (some (s a))
      rw [D.t_eq] at hg
      let T := join D L p s
      have hm : T.b g ∈ T.trans ⊤ :=
        Submodule.subset_span ⟨g, Subgroup.mem_top _, hg, rfl⟩
      refine ⟨_, (T.trans ⊤).smul_mem (x (Sum.inr a) / T.b g (Sum.inr a)) hm, ?_⟩
      rintro (k | k) h
      · exact ((s a).property.1.ne h).elim
      · have he : k = a := hs (Subtype.ext h)
        subst k
        exact div_mul_cancel₀ _ hn

/-- Tate, prime logarithms and odd zeta values in complex coordinates. -/
noncomputable def allValues : Option (Nat.Primes ⊕ Order) → ℂ
  | none => tau
  | some (.inl q) => Real.log q.val
  | some (.inr n) => riemannZeta n.val

include D L in
/-- One joint fixed-line test for any finite lists of distinct primes
and distinct odd orders. Either list may be empty. -/
theorem finite_joint [Fintype P] [Fintype S] (test : R.FixedLine)
    (hp : Function.Injective p) (hs : Function.Injective s) :
    AlgebraicIndependent AlgNumbers (fun i => allValues (Option.map (Sum.map p s) i)) := by
  apply (join D L p s).independent_blocks (blocks D L p s hp hs) R test
  rintro (_ | (a | j))
  · exact D.split
  · simp only [Triangular.point, Option.elim_some, Pi.zero_apply, add_zero]
    exact (L (p a)).row
  · simp only [Triangular.point, Option.elim_some, Pi.zero_apply, add_zero]
    exact D.rows (some (s j))

end OddZeta.PrimeLogs

/-! ## The infinite joint family (§3) -/

namespace OddZeta.PrimeLogs

/-- Infinite version with the Tate period in complex coordinates. -/
theorem all_joint {R : RowTheory Gamma ℚ_[2]} (D : Realizations R) (L : ∀ p, PrimePair R p)
    (test : R.FixedLine) : AlgebraicIndependent AlgNumbers allValues := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let u := ht.toFinset.eraseNone
  let f := Sum.map (fun i : u.toLeft => i.val) (fun j : u.toRight => j.val)
  have hc (i : t) : ∃ a, Option.map f a = i.val := by
    rcases i with ⟨_ | (q | n), hi⟩
    · exact ⟨none, rfl⟩
    · have hm : q ∈ u.toLeft := Finset.mem_toLeft.mpr
        (Finset.mem_eraseNone.mpr (ht.mem_toFinset.mpr hi))
      exact ⟨some (.inl ⟨q, hm⟩), rfl⟩
    · have hm : n ∈ u.toRight := Finset.mem_toRight.mpr
        (Finset.mem_eraseNone.mpr (ht.mem_toFinset.mpr hi))
      exact ⟨some (.inr ⟨n, hm⟩), rfl⟩
  choose e he using hc
  have hinj : Function.Injective e := by
    intro i j h
    exact Subtype.ext ((he i).symm.trans ((congrArg (Option.map f) h).trans (he j)))
  have h : AlgebraicIndependent AlgNumbers (fun a => allValues (Option.map f a)) :=
    finite_joint D L _ _ test Subtype.val_injective Subtype.val_injective
  simpa only [Function.comp_def, he] using h.comp e hinj

/-- The family in real coordinates, with the logarithm of every prime. -/
noncomputable def realValues : Option (Nat.Primes ⊕ Order) → ℝ
  | none => Real.pi
  | some (.inl q) => Real.log q.val
  | some (.inr n) => zetaReal n.val

/-- The full joint conclusion over the field of algebraic numbers.
The geometric assumptions are precisely listed as arguments. -/
theorem pi_prime_logs_odd_zeta {R : RowTheory Gamma ℚ_[2]} (D : Realizations R)
    (L : ∀ p, PrimePair R p) (test : R.FixedLine) :
    AlgebraicIndependent AlgNumbers (fun i => (realValues i : ℂ)) := by
  let a : Option (Nat.Primes ⊕ Order) → AlgNumbers :=
    fun i => i.elim (2 * algI)⁻¹ (fun _ => 1)
  have ha : ∀ i, a i ≠ 0 := by
    rintro (_ | i)
    · exact inv_ne_zero (mul_ne_zero (by norm_num)
        (show algI ≠ 0 from fun e => Complex.I_ne_zero (congrArg Subtype.val e)))
    · exact one_ne_zero
  convert affine_powers (all_joint D L test) a (fun _ => 0)
    (fun _ => 1) ha (fun _ => one_ne_zero) using 1
  funext i
  rcases i with (_ | (p | n))
  · simp only [realValues, allValues, a, Option.elim_none, map_zero, add_zero,
      map_inv₀, map_mul, map_ofNat, pow_one, tau]
    change (Real.pi : ℂ) = (2 * Complex.I)⁻¹ * _
    rw [show 2 * (Real.pi : ℂ) * Complex.I = 2 * Complex.I * Real.pi by ring,
      inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  · simp [realValues, allValues, a]
  · simp [realValues, allValues, a, zetaReal_eq n.property.1]

/-- The same joint family viewed inside the reals over the rationals. -/
theorem real_joint {R : RowTheory Gamma ℚ_[2]} (D : Realizations R)
    (L : ∀ p, PrimePair R p) (test : R.FixedLine) :
    AlgebraicIndependent ℚ realValues := by
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  exact AlgebraicIndependent.restrictScalars (algebraMap ℚ AlgNumbers).injective
    (pi_prime_logs_odd_zeta D L test)

end OddZeta.PrimeLogs

#lint+ docBlameThm
