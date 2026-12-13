module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.MvPolynomial.Monad

/-! # OddZeta.BettiRows · v0.2.0 -/

@[expose] public section

/-! ## Separating translations and monomial rows (§§3.4, 3.6)

The existence of the arithmetic systems and their comparison maps is not asserted.
The hypotheses expose exactly which linear and orbit data are used here.
-/

namespace OddZeta

open Finset
variable {ι K : Type} [Field K]

/-- If an upper triangular action admits no invariant retraction, the
differences between the two orders of multiplication cannot all vanish. -/
theorem nonzero_translation {G : Type} (b d : G → K)
    (h : ¬ ∃ u : K, ∀ g, b g + u * d g = u) (g : G) (hg : d g ≠ 1) :
    ∃ a, b a * (1 - d g) - b g * (1 - d a) ≠ 0 := by
  by_contra! hz
  apply h
  refine ⟨b g / (1 - d g), fun a => ?_⟩
  have hd : 1 - d g ≠ 0 := sub_ne_zero.mpr hg.symm
  apply (mul_right_cancel₀ hd)
  rw [add_mul, mul_right_comm _ (d a), div_mul_cancel₀ _ hd, sub_eq_zero.mp (hz a)]
  ring

/-- Distinct diagonal weights allow us to kill the unwanted coordinates
one at a time without killing the chosen coordinate. -/
theorem isolate (W : Submodule K (ι → K)) (d : ι → K) (hd : Function.Injective d)
    (stable : ∀ v ∈ W, (fun j => d j * v j) ∈ W)
    (i : ι) (proj : ∃ v ∈ W, v i ≠ 0) (s : Finset ι) :
    ∃ v ∈ W, v i ≠ 0 ∧ ∀ j ∈ s, j ≠ i → v j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v, hv, hi⟩ := proj
    exact ⟨v, hv, hi, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨v, hv, hi, hz⟩ := ih
    by_cases hj : j = i
    · subst j
      exact ⟨v, hv, hi, by simpa using hz⟩
    refine ⟨_, W.sub_mem (stable v hv) (W.smul_mem (d j) hv), ?_, ?_⟩
    · change d i * v i - d j * v i ≠ 0
      rw [← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (hd.ne (Ne.symm hj))) hi
    · intro k hk hki
      change d k * v k - d j * v k = 0
      rcases mem_insert.mp hk with rfl | hk
      · exact sub_self _
      · rw [hz k hk hki, mul_zero, mul_zero, sub_self]

/-- The stable translation space is the entire vector group. -/
theorem translations_full [Fintype ι] (W : Submodule K (ι → K)) (d : ι → K)
    (hd : Function.Injective d) (stable : ∀ v ∈ W, (fun j => d j * v j) ∈ W)
    (proj : ∀ i, ∃ v ∈ W, v i ≠ 0) (x : ι → K) : x ∈ W := by
  classical
  choose v hv hn hz using fun i => isolate W d hd stable i (proj i) univ
  have hx : x = ∑ i : ι, (x i / v i i) • v i := by
    funext j
    let ev : (ι → K) →+ K := ⟨⟨fun u => u j, rfl⟩, fun _ _ => rfl⟩
    change x j = ev (∑ i : ι, (x i / v i i) • v i)
    rw [map_sum, sum_eq_single j]
    · exact (div_mul_cancel₀ _ (hn j)).symm
    · intro i _ hij
      change x i / v i i * v i j = 0
      rw [hz i j (mem_univ j) (Ne.symm hij), mul_zero]
    · simp
  rw [hx]
  exact W.sum_mem fun i _ => W.smul_mem _ (hv i)

end OddZeta

/-! ## Upper triangular actions without a Zariski closure (§3.4)

The translation space is taken directly from every finite-index subgroup.
A power of a commutator in the ambient group supplies a nonzero entry.
No connectedness, density, or splitting theorem over a base change is assumed.
-/

namespace OddZeta

variable {ι G K : Type} [Group G] [Field K]

/-- Coordinates of simultaneous right actions by matrices [1 b; 0 t^w].
The multiplicative character never vanishes since its domain is a group. -/
structure Triangular (ι G K : Type) [Group G] [Field K] where
  /-- Tate parameter. -/
  t : G →* K
  /-- Distinct extension degrees in applications. -/
  w : ι → ℕ
  /-- Upper right entries. -/
  b : G → ι → K
  /-- Multiplication on upper triangular matrices. -/
  comp : ∀ g h i, b (g * h) i = b h i + b g i * t h ^ w i

namespace Triangular

variable (T : Triangular ι G K)

/-- A simultaneous choice of a separating element, plus nonsplitting
over the original group only. -/
structure Regular : Prop where
  /-- Distinct weights. -/
  inj : Function.Injective T.w
  /-- The trivial weight is not one of the chosen degrees. -/
  pos : ∀ i, 0 < T.w i
  /-- An element whose Tate parameter has infinite multiplicative order. -/
  inf : ∃ g : G, Function.Injective (fun n : ℕ => T.t g ^ n)
  /-- No coordinate permits an equivariant projection to the trivial line. -/
  nonsplit : ∀ i, ¬ ∃ u : K, ∀ g, T.b g i + u * T.t g ^ T.w i = u

/-- Identity matrix. -/
@[simp] theorem b_one (i : ι) : T.b 1 i = 0 := by
  have h := T.comp 1 1 i
  simp only [map_one, one_pow, mul_one] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

/-- Equal Tate parameters give a pure translation on taking a quotient. -/
theorem divide_eq {a b : G} (h : T.t a = T.t b) :
    T.t (a⁻¹ * b) = 1 ∧ ∀ i, T.b (a⁻¹ * b) i = T.b b i - T.b a i := by
  constructor
  · rw [map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]
  intro i
  have e := T.comp a⁻¹ a i
  rw [inv_mul_cancel, b_one] at e
  rw [T.comp, ← h, sub_eq_add_neg, neg_eq_of_add_eq_zero_right e.symm]

/-- Repeating a translation multiplies each entry by the exponent. -/
theorem b_pow {a : G} (h : T.t a = 1) (n : ℕ) (i : ι) :
    T.b (a ^ n) i = n * T.b a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, T.comp, ih, h, one_pow, Nat.cast_succ]
    ring

/-- Translation generators in a subgroup. -/
def gens (H : Subgroup G) : Set (ι → K) :=
  {v | ∃ g ∈ H, T.t g = 1 ∧ v = T.b g}

/-- Their linear span over the coefficient field. -/
def trans (H : Subgroup G) : Submodule K (ι → K) :=
  Submodule.span K (T.gens H)

/-- Conjugation scales each coordinate by the corresponding power. -/
theorem stable (H : Subgroup G) (a : G) (ha : a ∈ H)
    (v : ι → K) (hv : v ∈ T.trans H) :
    (fun i => T.t a ^ T.w i * v i) ∈ T.trans H := by
  unfold trans at hv ⊢
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, ht, rfl⟩ := hx
    apply Submodule.subset_span
    have hta : T.t a = T.t (g * a) := by rw [map_mul, ht, one_mul]
    obtain ⟨h1, h2⟩ := T.divide_eq hta
    refine ⟨a⁻¹ * (g * a), H.mul_mem (H.inv_mem ha) (H.mul_mem hg ha), h1, ?_⟩
    funext i
    rw [h2 i, T.comp]
    ring
  | zero => simp only [Pi.zero_apply, mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simpa only [Pi.add_apply, mul_add, Pi.add_def] using
      (Submodule.add_mem (Submodule.span K (T.gens H)) hx hy)
  | smul c x _ hx =>
    have h := Submodule.smul_mem (Submodule.span K (T.gens H)) c hx
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm c, Pi.smul_def] using h

/-- Every finite-index subgroup still has an infinite-order Tate parameter. -/
theorem finite_index_parameter (ht : T.Regular) (H : Subgroup G) (hH : H.index ≠ 0) :
    ∃ a ∈ H, Function.Injective (fun n : ℕ => T.t a ^ n) := by
  obtain ⟨g, hg⟩ := ht.inf
  obtain ⟨m, hm, _, hgH⟩ := H.exists_pow_mem_of_index_ne_zero hH g
  refine ⟨g ^ m, hgH, ?_⟩
  intro i j e
  simp only [map_pow, ← pow_mul] at e
  exact Nat.eq_of_mul_eq_mul_left hm (hg e)

/-- Each coordinate occurs nontrivially on an actual translation of H.
This also proves nonsplitting after restriction without corestriction. -/
theorem translation_exists [CharZero K] (ht : T.Regular)
    (H : Subgroup G) (hH : H.index ≠ 0) (i : ι) :
    ∃ g ∈ H, T.t g = 1 ∧ T.b g i ≠ 0 := by
  obtain ⟨g, hg⟩ := ht.inf
  have dg : T.t g ^ T.w i ≠ 1 := by
    rw [← pow_zero (T.t g)]
    exact hg.ne (Nat.ne_of_gt (ht.pos i))
  obtain ⟨a, ha⟩ := nonzero_translation (fun x => T.b x i)
    (fun x => T.t x ^ T.w i) (ht.nonsplit i) g dg
  have e : T.t (a * g) = T.t (g * a) := by rw [map_mul, map_mul, mul_comm]
  obtain ⟨he, hf⟩ := T.divide_eq e
  have hb : T.b ((a * g)⁻¹ * (g * a)) i ≠ 0 := by
    rw [hf, T.comp, T.comp]
    convert ha using 1
    ring
  obtain ⟨n, hn, _, hx⟩ := H.exists_pow_mem_of_index_ne_zero hH ((a * g)⁻¹ * (g * a))
  exact ⟨_, hx, by rw [map_pow, he, one_pow],
    by rw [T.b_pow he]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hb⟩

/-- Translation span after restriction to any finite-index subgroup. -/
theorem trans_full [CharZero K] [Fintype ι] (ht : T.Regular)
    (H : Subgroup G) (hH : H.index ≠ 0) (x : ι → K) : x ∈ T.trans H := by
  obtain ⟨g, hg, htg⟩ := T.finite_index_parameter ht H hH
  apply translations_full (T.trans H) (fun i => T.t g ^ T.w i)
    (htg.comp ht.inj) (T.stable H g hg) _ x
  intro i
  obtain ⟨a, ha, hat, hi⟩ := T.translation_exists ht H hH i
  exact ⟨T.b a, Submodule.subset_span ⟨a, ha, hat, rfl⟩, hi⟩

end Triangular
end OddZeta

/-! ## Polynomial separation on actual group elements (§3.6) -/

namespace OddZeta

open MvPolynomial
variable {ι G K : Type} [Group G] [Field K]

/-- Vanishing along the nonnegative integral points of an affine line
implies vanishing everywhere on that line. -/
theorem integral_line {σ : Type} [CharZero K] (p : MvPolynomial σ K)
    (u v : σ → K) (h : ∀ n : ℕ, eval (u + (n : K) • v) p = 0) (a : K) :
    eval (u + a • v) p = 0 := by
  let q : MvPolynomial Unit K :=
    eval₂ C (fun i => C (u i) + X () * C (v i)) p
  have eq (f : Unit → K) : eval f q = eval (u + f () • v) p := by
    have ec : (eval f).comp C = RingHom.id K := by ext; simp
    unfold q
    rw [eval_eval₂, ec, eval₂_id]
    simp only [map_add, map_mul, eval_C, eval_X, Pi.add_def, Pi.smul_def, smul_eq_mul]
  have hq : q = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → K))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro f hf
    obtain ⟨n, hn⟩ := hf () (Set.mem_univ _)
    rw [eq, ← hn, h, map_zero]
  simpa only [hq, map_zero, eq_comm (a := (0 : K))] using (eq (fun _ => a)).symm

namespace Triangular
variable (T : Triangular ι G K)

/-- Points in a fiber, allowing an additional translation. -/
def point (g : G) (v : ι → K) (a : Option ι) : K :=
  a.elim (T.t g) (fun i => T.b g i + v i)

/-- Translation by an integral multiple comes from the group. -/
theorem point_mul_pow (g u : G) (hu : T.t u = 1) (n : ℕ) (x : ι → K) :
    T.point (g * u ^ n) x = T.point g x + (n : K) • (fun a : Option ι => a.elim 0 (T.b u)) := by
  funext i
  cases i with
  | none => simp [point, hu]
  | some i =>
    simp only [point, Option.elim_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      T.comp, T.b_pow hu, map_pow, hu, one_pow]
    ring

/-- Polynomial vanishing on a restricted orbit survives any shift in
the linear span of the translation generators. -/
theorem extend_translations [CharZero K] (H : Subgroup G)
    (p : MvPolynomial (Option ι) K)
    (hp : ∀ g ∈ H, eval (T.point g 0) p = 0)
    (v : ι → K) (hv : v ∈ T.trans H) :
    ∀ g ∈ H, eval (T.point g v) p = 0 := by
  let good := fun x : ι → K => ∀ g ∈ H, eval (T.point g x) p = 0
  have extend : ∀ w ∈ T.trans H, ∀ x, good x → ∀ c : K, good (x + c • w) := by
    intro w hw
    unfold trans at hw
    induction hw using Submodule.span_induction with
    | zero => intro x hx c; simpa using hx
    | mem w hw =>
      obtain ⟨u, hu, ht, rfl⟩ := hw
      intro x hx c g hg
      let dir := fun a : Option ι => a.elim 0 (T.b u)
      have h (n : ℕ) : eval (T.point g x + (n : K) • dir) p = 0 := by
        rw [← T.point_mul_pow g u ht n x]
        exact hx _ (H.mul_mem hg (H.pow_mem hu n))
      have he : T.point g (x + c • T.b u) = T.point g x + c • dir := by
        funext j
        cases j <;> simp [point, dir, add_assoc]
      rw [he]
      exact integral_line p _ _ h c
    | add v w _ _ hv hw =>
      intro x hx c
      rw [smul_add, ← add_assoc]
      exact hw _ (hv _ hx c) c
    | smul a w _ hw =>
      intro x hx c
      rw [smul_smul]
      exact hw _ hx _
  have h := extend v hv 0 hp 1
  simpa only [one_smul, zero_add] using h

/-- Arbitrary finite extension, actual group orbit, all multidegrees.
No assertion about periods enters the argument. -/
theorem separates [CharZero K] [Fintype ι] (ht : T.Regular)
    (H : Subgroup G) (hH : H.index ≠ 0)
    (p : MvPolynomial (Option ι) K)
    (hp : ∀ g ∈ H, eval (T.point g 0) p = 0) : p = 0 := by
  obtain ⟨a, ha, he⟩ := T.finite_index_parameter ht H hH
  apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℕ => T.t a ^ n))
    (fun _ => Set.infinite_range_of_injective he)
  intro x hx
  obtain ⟨m, hm⟩ := hx none (Set.mem_univ _)
  let v := fun i => x (some i) - T.b (a ^ m) i
  have eq : x = T.point (a ^ m) v := by
    funext j
    cases j <;> simp [point, v, hm]
  rw [eq, map_zero]
  exact T.extend_translations H p hp v (T.trans_full ht H hH v) _ (H.pow_mem ha m)

end Triangular
end OddZeta

/-! ## Span on an arbitrary finite list of monomials (§3.6) -/

namespace OddZeta

open MvPolynomial
variable {ι G K σ : Type} [Group G] [Field K]

/-- The value of a monomial, without its coefficient. -/
noncomputable def powerValue (x : σ → K) (d : σ →₀ ℕ) : K :=
  d.prod fun i k => x i ^ k

/-- A separating set of evaluation points spans the full dual on each
finite list of *distinct* exponents. The set of evaluation points need
not have a decidable equality or a finiteness hypothesis. -/
theorem span_powerValue {α β : Type} [Fintype α] (x : β → σ → K)
    (sep : ∀ p : MvPolynomial σ K, (∀ g, eval (x g) p = 0) → p = 0)
    (d : α → σ →₀ ℕ) (hd : Function.Injective d) :
    Submodule.span K (Set.range fun g i => powerValue (x g) (d i)) = ⊤ := by
  classical
  let f : α → β → K := fun i g => powerValue (x g) (d i)
  change Submodule.span K (Set.range (flip f)) = ⊤
  rw [span_flip_eq_top_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro c hc i
  let p := ∑ j, monomial (d j) (c j)
  have hp : p = 0 := by
    apply sep
    intro g
    have h := congrFun hc g
    rw [Finset.sum_apply] at h
    simpa only [p, eval_sum, eval_monomial, Pi.smul_apply, smul_eq_mul, f,
      powerValue, Pi.zero_apply] using h
  have h := congrArg (fun q : MvPolynomial σ K => q.coeff (d i)) hp
  change (∑ j, monomial (d j) (c j)).coeff (d i) = 0 at h
  simpa only [coeff_sum, coeff_monomial, hd.eq_iff, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using h

/-- The exact spanning assertion on every finite-index subgroup, before
applying any external fixed-line test. -/
theorem Triangular.span_restricted [Fintype ι] [CharZero K]
    (T : Triangular ι G K) (ht : T.Regular) (H : Subgroup G) (hH : H.index ≠ 0)
    {α : Type} [Fintype α] (d : α → Option ι →₀ ℕ) (hd : Function.Injective d) :
    Submodule.span K
      (Set.range fun g : H => fun i => powerValue (T.point g.val 0) (d i)) = ⊤ := by
  apply span_powerValue (fun g : H => T.point g.val 0) _ d hd
  intro p hp
  exact T.separates ht H hH p fun g hg => hp ⟨g, hg⟩

end OddZeta

/-! ## From a uniform fixed-line test to independence (§3.6)

A row is recorded in its arithmetic coordinates and in the complex
comparison. The input is a test for *all* admissible rows. It makes
no reference to the target numbers or to polynomial relations.
-/

namespace OddZeta

open MvPolynomial
variable {ι σ K G : Type} [Group G] [Field K]

/-- Finite box of exponents, using one common degree bound. -/
abbrev Box (σ : Type) (n : ℕ) := σ → Fin (n + 1)

/-- Regard a bounded tuple as a finitely supported exponent. -/
noncomputable def boxIndex [Fintype σ] (n : ℕ) (a : Box σ n) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

/-- Reading one exponent. -/
@[simp] theorem boxIndex_apply [Fintype σ] (n : ℕ) (a : Box σ n) (i : σ) :
    boxIndex n a i = (a i).val := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i => (a i).val)) i

/-- No repetition among the exponent vectors. -/
theorem boxIndex_injective [Fintype σ] (n : ℕ) :
    Function.Injective (boxIndex (σ := σ) n) := by
  intro a b e
  funext i
  apply Fin.ext
  simpa using congrArg (fun d : σ →₀ ℕ => d i) e

/-- The box of total degree bound contains every supported exponent. -/
theorem boxIndex_covers [Fintype σ] {F : Type} [Field F] (p : MvPolynomial σ F)
    (d : σ →₀ ℕ) (hd : d ∈ p.support) : ∃ a : Box σ p.totalDegree, boxIndex _ a = d := by
  refine ⟨fun i => ⟨d i, Nat.lt_succ_of_le
    ((le_degreeOf_of_mem_support i hd).trans (degreeOf_le_totalDegree p i))⟩, ?_⟩
  ext i
  rw [boxIndex_apply]

/-- The evaluation functional in the full rectangular basis. -/
theorem box_aeval [Fintype σ] [DecidableEq σ] {F : Type} [Field F] [Algebra F K]
    (p : MvPolynomial σ F) (z : σ → K) :
    (∑ a : Box σ p.totalDegree, algebraMap F K (p.coeff (boxIndex _ a)) *
      powerValue z (boxIndex _ a)) = aeval z p := by
  classical
  let f := fun d => algebraMap F K (p.coeff d) * powerValue z d
  let s := Finset.univ.image (boxIndex (σ := σ) p.totalDegree)
  have sub : p.support ⊆ s := by
    intro d hd
    obtain ⟨a, rfl⟩ := boxIndex_covers p d hd
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  calc
    _ = ∑ d ∈ s, f d := (Finset.sum_image (f := f) (boxIndex_injective _).injOn).symm
    _ = ∑ d ∈ p.support, f d := by
      symm
      apply Finset.sum_subset sub
      intro d _ hd
      have he : p.coeff d = 0 := by simpa only [mem_support_iff, not_not] using hd
      simp [f, he]
    _ = aeval z p := by
      conv_rhs => rw [p.as_sum, aeval_sum]
      simp only [aeval_monomial, f, powerValue]

/-- The field of algebraic complex numbers. -/
noncomputable abbrev AlgNumbers := algebraicClosure ℚ ℂ

/-- A row presentation predicate with only the two tensor operations
used in the proof. The predicate is a parameter from the geometric theory.
The tensor operation takes one factor for each index. -/
structure RowTheory (G K : Type) [Field K] where
  /-- Admissibility of a pair of row tables in fixed bases. -/
  presented : ∀ (α : Type), (G → α → K) → (α → ℂ) → Prop
  /-- Symmetric powers in the monomial basis. -/
  symmetric : ∀ (n : ℕ) (u : G → Bool → K) (v : Bool → ℂ),
    presented Bool u v →
    presented (Fin (n+1))
      (fun g j => u g false ^ (n - j.val) * u g true ^ j.val)
      (fun j => v false ^ (n - j.val) * v true ^ j.val)
  /-- Finite products of rows on tensor products of their systems. -/
  tensor : ∀ (σ α : Type) [Fintype σ] [Fintype α]
    (u : σ → G → α → K) (v : σ → α → ℂ), (∀ i, presented α (u i) (v i)) →
    presented (σ → α) (fun g j => ∏ i, u i g (j i)) (fun j => ∏ i, v i (j i))

/-- Fixed-line hypothesis in coordinates. The scalar field of the dual is
the arithmetic field K, while de Rham coefficients are algebraic complex
numbers. All finite-index subgroups are tested. -/
def RowTheory.FixedLine (R : RowTheory G K) : Prop :=
  ∀ (α : Type) [Fintype α] (u : G → α → K) (v : α → ℂ),
    R.presented α u v →
    (∀ H : Subgroup G, H.index ≠ 0 →
      Submodule.span K (Set.range fun g : H => u g.val) = ⊤) →
    ∀ c : α → AlgNumbers,
      (∑ i, algebraMap AlgNumbers ℂ (c i) * v i) = 0 → c = 0

/-- Normalized two-coordinate row. The split input on the Tate coordinate
is the sum of the trivial and Tate lines. -/
def pairRow {A : Type} [One A] (z : A) (j : Bool) : A := if j then z else 1

omit [Group G] in
/-- Tensoring the symmetric powers creates exactly the required rows. -/
theorem RowTheory.box_rows (R : RowTheory G K) [Fintype σ]
    (x : G → σ → K) (z : σ → ℂ)
    (base : ∀ i, R.presented Bool (fun g => pairRow (x g i)) (pairRow (z i)))
    (n : ℕ) :
    R.presented (Box σ n) (fun g a => powerValue (x g) (boxIndex n a))
      (fun a => powerValue z (boxIndex n a)) := by
  have h (i : σ) : R.presented (Fin (n+1))
      (fun g j => x g i ^ j.val) (fun j => z i ^ j.val) := by
    simpa only [pairRow, Bool.false_eq_true, ite_false, ite_true, one_pow, one_mul] using
      R.symmetric n _ _ (base i)
  have he {A : Type} [Field A] (y : σ → A) (a : Box σ n) :
      powerValue y (boxIndex n a) = ∏ i, y i ^ (a i).val := by
    unfold powerValue
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp only [boxIndex_apply]
  simp_rw [he]
  exact R.tensor σ (Fin (n+1)) (fun i g j => x g i ^ j.val)
    (fun i j => z i ^ j.val) h

/-- No polynomial or monomial-separation assertion is an input here.
The test is used on a system constructed by symmetric powers and tensor
products, with the actual translates on every finite-index subgroup. -/
theorem Triangular.independent [CharZero K] [Fintype ι]
    (T : Triangular ι G K) (ht : T.Regular) (R : RowTheory G K) (test : R.FixedLine)
    (z : Option ι → ℂ)
    (base : ∀ i, R.presented Bool (fun g => pairRow (T.point g 0 i)) (pairRow (z i))) :
    AlgebraicIndependent AlgNumbers z := by
  classical
  apply algebraicIndependent_iff.mpr
  intro p hp
  have hb := R.box_rows (fun g => T.point g 0) z base p.totalDegree
  have hs := fun H hH => T.span_restricted ht H hH
    (boxIndex p.totalDegree) (boxIndex_injective _)
  have he := test _ _ _ hb hs (fun a => p.coeff (boxIndex _ a)) ((box_aeval p z).trans hp)
  apply MvPolynomial.eq_zero_iff.mpr
  intro d
  by_cases h : d ∈ p.support
  · obtain ⟨a, rfl⟩ := boxIndex_covers p d h
    exact congrFun he a
  · simpa only [mem_support_iff, not_not] using h

end OddZeta

/-! ## The Hodge obstruction at each positive odd weight ≥ 3 -/

namespace OddZeta

/-- The real Dirichlet series starting at 1, defined here for natural orders. -/
noncomputable def zetaReal (s : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s

/-- Absolute convergence of the shifted expansion. -/
theorem zetaReal_summable {s : ℕ} (hs : 1 < s) :
    Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hs)

/-- Strict positivity without assuming any transcendence result. -/
theorem zetaReal_pos {s : ℕ} (hs : 1 < s) : 0 < zetaReal s :=
  (zetaReal_summable hs).tsum_pos (fun _ => by positivity) 0 (by norm_num)

/-- Identification with the analytic Riemann zeta function in Mathlib. -/
theorem zetaReal_eq {s : ℕ} (hs : 1 < s) : (zetaReal s : ℂ) = riemannZeta s := by
  unfold zetaReal
  have h : 1 < (s : ℂ).re := by simpa using hs
  rw [Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow h]
  apply tsum_congr
  intro n
  rw [Complex.cpow_natCast]
  push_cast
  rfl

/-- Tate period, with the positive loop orientation. -/
noncomputable def tau : ℂ := 2 * Real.pi * Complex.I

/-- The Tate coordinate is nonzero. -/
theorem tau_ne : tau ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    Complex.I_ne_zero

/-- Complex conjugation is negation on odd Tate powers. -/
theorem conj_tau_pow {s : ℕ} (ho : Odd s) : starRingEnd ℂ (tau ^ s) = -(tau ^ s) := by
  have h : starRingEnd ℂ tau = -tau := by simp [tau, map_ofNat]
  rw [map_pow, h, ho.neg_pow]

/-- The filtration line in Betti coordinates contains no nonzero rational pair.
We retain both coordinates, so a hypothetical splitting in either basis can
be transported to this obstruction. -/
theorem hodge_obstruction {s : ℕ} (hs : 1 < s) (ho : Odd s)
    {x y : ℚ} {c : ℂ} (hx : (x : ℂ) = c * riemannZeta s) (hy : (y : ℂ) = c * tau ^ s) :
    x = 0 ∧ y = 0 := by
  have hz : riemannZeta s ≠ 0 := by
    rw [← zetaReal_eq hs]
    exact Complex.ofReal_ne_zero.mpr (zetaReal_pos hs).ne'
  have hc : starRingEnd ℂ c = c := by
    have h := congrArg (starRingEnd ℂ) hx
    rw [map_ratCast, map_mul, ← zetaReal_eq hs, Complex.conj_ofReal, zetaReal_eq hs] at h
    exact mul_right_cancel₀ hz (h.symm.trans hx)
  have h := congrArg (starRingEnd ℂ) hy
  rw [map_ratCast, map_mul, hc, conj_tau_pow ho, mul_neg, ← hy] at h
  have ey : (y : ℂ) = 0 := by
    have h2 : (2 : ℂ) * y = 0 := by rw [two_mul, ← sub_neg_eq_add, ← h, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have h0 := (mul_eq_zero.mp (hy.symm.trans ey)).resolve_right (pow_ne_zero _ tau_ne)
  have ex : (x : ℂ) = 0 := by rw [hx, h0, zero_mul]
  exact ⟨by exact_mod_cast ex, by exact_mod_cast ey⟩

end OddZeta

/-! ## Polynomial changes of each coordinate (§3.6) -/

namespace OddZeta

open MvPolynomial

/-- Nonconstant affine functions of arbitrary positive powers, independently
in each coordinate, preserve algebraic independence. The proof tests the
substitution on infinite grids and works even for an infinite family. -/
theorem affine_powers {σ F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {x : σ → K} (hx : AlgebraicIndependent F x)
    (a b : σ → F) (n : σ → ℕ) (ha : ∀ i, a i ≠ 0) (hn : ∀ i, n i ≠ 0) :
    AlgebraicIndependent F
      (fun i => algebraMap F K (a i) * x i ^ n i + algebraMap F K (b i)) := by
  let f : σ → MvPolynomial σ F := fun i => C (a i) * X i ^ n i + C (b i)
  apply algebraicIndependent_iff.mpr
  intro p hp
  have he : bind₁ f p = 0 := by
    apply algebraicIndependent_iff.mp hx
    rw [aeval_bind₁]
    simpa only [f, map_add, map_mul, map_pow, aeval_C, aeval_X] using hp
  let g : σ → ℕ → F := fun i j => a i * (j : F) ^ n i + b i
  have hi (i : σ) : Function.Injective (g i) := by
    intro k l h
    have hu := mul_left_cancel₀ (ha i) (add_right_cancel h)
    apply Nat.pow_left_injective (hn i)
    exact_mod_cast hu
  apply MvPolynomial.funext_set (fun i => Set.range (g i))
    (fun i => Set.infinite_range_of_injective (hi i))
  intro y hy
  choose u hu using fun i => hy i (Set.mem_univ i)
  have e : (fun i => a i * (u i : F) ^ n i + b i) = y := funext hu
  have h := congrArg (aeval (fun i => (u i : F))) he
  rw [aeval_bind₁, map_zero] at h
  simp only [f, map_add, map_mul, map_pow, aeval_C, aeval_X,
    aeval_eq_eval] at h
  rw [map_zero, ← e]
  exact h

end OddZeta

/-! ## The rank-two case and descent of morphisms (§§3.4–3.5) -/

namespace OddZeta

variable {ι G K : Type} [Group G] [Field K]

/-- Rational rows killing the Hodge filtration line, after scalar extension.
The coefficient field is allowed to differ from the comparison field. -/
def hodgeHomSpan (K : Type) [Field K] (s : ℕ) : Submodule K (Bool → K) :=
  Submodule.span K {v | ∃ x y : ℚ, (x : ℂ) * riemannZeta s + y * tau ^ s = 0 ∧
    v = fun i => if i then (y : K) else (x : K)}

/-- The descent step for morphisms. Every rational generator vanishes, hence
so does the whole span after scalar extension. -/
theorem hodgeHomSpan_eq_bot {s : ℕ} (hs : 1 < s) (ho : Odd s) :
    hodgeHomSpan K s = ⊥ := by
  rw [hodgeHomSpan, Submodule.span_eq_bot]
  rintro v ⟨x, y, he, rfl⟩
  have h := hodge_obstruction hs ho (x := -y) (y := x) (c := x / tau ^ s)
  have e : (x : ℂ) / tau ^ s * riemannZeta s = -(y : ℂ) := by
    rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ tau_ne), neg_mul]
    exact eq_neg_of_add_eq_zero_left he
  obtain ⟨hy, hx⟩ := h (by rw [e, Rat.cast_neg]) (div_mul_cancel₀ _ (pow_ne_zero _ tau_ne)).symm
  simp [hx, neg_eq_zero.mp hy, funext_iff]

/-- The inclusion on Hom spaces used from the mixed Tate comparison.
It is uniform in the row and contains no nonsplitting premise. -/
def Triangular.homComparison (T : Triangular ι G K) (i : ι) : Prop :=
  ∀ x y : K, (∀ g, x * T.b g i + y * T.t g ^ T.w i = y) →
    (fun j => if j then y else x) ∈ hodgeHomSpan K (T.w i)

/-- A Galois retraction would give a nonzero element of a zero span. -/
theorem Triangular.no_retraction (T : Triangular ι G K) (i : ι)
    (hs : 1 < T.w i) (ho : Odd (T.w i)) (hm : T.homComparison i) :
    ¬ ∃ u : K, ∀ g, T.b g i + u * T.t g ^ T.w i = u := by
  rintro ⟨u, hu⟩
  have h := hm 1 u (by simpa only [one_mul] using hu)
  rw [hodgeHomSpan_eq_bot hs ho, Submodule.mem_bot] at h
  exact one_ne_zero (congrFun h false)

/-- Two rows suffice for the rank-two argument, with no symmetric power. -/
theorem span_pair {β : Type} (b : β → K) (h : ∃ u, b u = 0) (h' : ∃ v, b v ≠ 0) :
    Submodule.span K (Set.range fun g => pairRow (b g)) = ⊤ := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  let f : Bool → β → K := fun i g => pairRow (b g) i
  change Submodule.span K (Set.range (flip f)) = ⊤
  rw [span_flip_eq_top_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro c hc i
  have he (g : β) : c true * b g + c false = 0 := by
    simpa [Fintype.sum_bool, f, pairRow] using congrFun hc g
  have h0 : c false = 0 := by simpa [hu] using he u
  have h1 := (mul_eq_zero.mp (by simpa [h0] using he v : c true * b v = 0)).resolve_right hv
  cases i <;> assumption

/-- Single-column argument for a nonzero rational multiple of a shift.
It uses the same general fixed-line test as the joint argument. -/
theorem Triangular.one_column [CharZero K] (T : Triangular ι G K) (ht : T.Regular)
    (R : RowTheory G K) (test : R.FixedLine) (i : ι) {z : ℂ}
    (base : R.presented Bool (fun g => pairRow (T.b g i)) (pairRow z))
    (Z r : ℚ) (hZ : Z ≠ 0) :
    Transcendental ℚ ((Z : ℂ) * (z - r)) := by
  have hs (H : Subgroup G) (hH : H.index ≠ 0) :
      Submodule.span K (Set.range fun g : H => pairRow (T.b g.val i)) = ⊤ := by
    obtain ⟨g, hg, _, hne⟩ := T.translation_exists ht H hH i
    exact span_pair (fun a : H => T.b a.val i) ⟨1, T.b_one i⟩ ⟨⟨g, hg⟩, hne⟩
  intro h
  let J : AlgNumbers := ⟨_, mem_algebraicClosure_iff.mpr h⟩
  let c : Bool → AlgNumbers := fun j => if j then Z else -(Z : AlgNumbers) * r - J
  have he : (∑ j, algebraMap AlgNumbers ℂ (c j) * pairRow z j) = 0 := by
    simp only [Fintype.sum_bool, c, pairRow, ite_true, Bool.false_eq_true,
      ite_false, map_sub, map_mul, map_neg, map_ratCast]
    change (Z : ℂ) * z + (-(Z : ℂ) * r - Z * (z - r)) * 1 = 0
    ring
  have eq : (Z : AlgNumbers) = 0 := congrFun (test _ _ _ base hs c he) true
  exact hZ (Rat.cast_eq_zero.mp eq)

end OddZeta

#lint+ docBlameThm
