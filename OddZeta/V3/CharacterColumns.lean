module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterRank
public import OddZeta.V3.LerchIndependence
import Mathlib.Tactic.Ring

/-! # A rational basis of actual projected columns · v3.0.0

At each conductor the two opposite phases are projected with the sign
of the noncritical direction. All subsequent sampling is on the common
field. At the identity one obtains exactly the original projected value.
A rational basis chosen from these columns therefore gives simultaneous
coordinates for numerical values and for every archimedean component.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open DirichletCharacter Finset

variable (p : Finset Nat.Primes) (s : Finset Index)

/-- The finite pool of two-column extensions, before choosing any basis. -/
abbrev Column := p ⊕ Σ i : s, (ZMod i.val.f)ˣ

/-- Weight of an extension, with prime logarithms at weight one. -/
def weight : Column p s → ℕ
  | .inl _ => 1
  | .inr ⟨i, _⟩ => i.val.j

/-- All extensions have strictly positive weight. -/
theorem weight_pos (c : Column p s) : 0 < weight p s c := by
  rcases c with _ | ⟨i, _⟩
  · exact Nat.zero_lt_one
  · exact i.val.hj

/-- The marked archimedean coordinate in each embedding. For conductor one
the zero angle gives the ordinary zeta value, supplied by the v2 system. -/
def arch : Column p s → (ZMod (level s))ˣ → ℂ
  | .inl q, _ => primeLog q.val
  | .inr ⟨i, a⟩, b => projected i.val.j (a.val * (ZMod.unitsMap (divides i) b).val)

/-- Tag the different weights. The common sign projections already removed
the real Tate ambiguity before making these rational columns. -/
def column (c : Column p s) (x : Sample s) : ℂ :=
  (weight p s c : ℂ) ^ x.1.toAdd * arch p s c x.2

/-- The identity sample is the exact number occurring in the marked row. -/
theorem column_one (c : Column p s) : column p s c 1 = arch p s c 1 := by
  change (weight p s c : ℂ) ^ 0 * arch p s c 1 = _
  rw [pow_zero, one_mul]

/-- Prime logarithms are fixed under every sampled embedding and weight marker. -/
theorem column_prime (u : p) (x : Sample s) :
    column p s (.inl u) x = primeLog u.val := by
  simp only [column, weight, Nat.cast_one, one_pow, one_mul, arch]

/-- The normalized character combination evaluated at every embedding and
every weight marker. The multiplicative action is solely on the arguments. -/
theorem column_transform (i : s) (x : Sample s) :
    ∑ a : (ZMod i.val.f)ˣ, (coefficient i.val.χ a : ℂ) *
      column p s (.inr ⟨i, a⟩) x = eigen i x * i.val.value := by
  have hh := transform i.val (ZMod.unitsMap (divides i) x.2)
  have he : changeLevel (divides i) i.val.χ x.2 =
      i.val.χ (ZMod.unitsMap (divides i) x.2) := by
    rw [← MulChar.coe_toUnitHom, changeLevel_toUnitHom, MonoidHom.comp_apply,
      MulChar.coe_toUnitHom]
  change _ = (i.val.j : ℂ) ^ x.1.toAdd * changeLevel (divides i) i.val.χ x.2 * _
  rw [he, mul_assoc, ← hh, mul_sum]
  apply sum_congr rfl
  intro a _
  exact mul_left_comm _ _ _

/-- The output family on a finite set. -/
def outputs : p ⊕ s → ℂ
  | .inl u => primeLog u.val
  | .inr i => i.val.value

/-- Rational coordinates of each embedded column in a selected basis. -/
def Coordinates {ι : Type} [Fintype ι] (e : ι → Column p s)
    (q : Column p s → ι → ℚ) : Prop :=
  ∀ c t, ∑ k, (q c k : ℂ) * column p s (e k) t = column p s c t

/-- A basis can be chosen from the given finite list, before doing anything
over the field of algebraic coefficients. -/
theorem basis_exists :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → Column p s) (q : Column p s → ι → ℚ),
      LinearIndependent ℚ (column p s ∘ e) ∧ Coordinates p s e q := by
  classical
  obtain ⟨ι, e, he, hs, hli⟩ := exists_linearIndependent' ℚ (column p s)
  let : Fintype ι := Fintype.ofInjective e he
  have hex (c : Column p s) :
      ∃ q : ι → ℚ, ∑ i, q i • column p s (e i) = column p s c := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ (v := column p s ∘ e)).mp
    rw [hs]
    exact Submodule.subset_span ⟨c, rfl⟩
  choose q hq using hex
  refine ⟨ι, inferInstance, e, q, hli, ?_⟩
  intro c t
  let E : (Sample s → ℂ) →ₗ[ℚ] ℂ := LinearMap.proj t
  have h := congrArg E (hq c)
  simp only [map_sum, map_smul, Rat.smul_def] at h
  exact h

variable {ι : Type} [Fintype ι] (e : ι → Column p s) (q : Column p s → ι → ℚ)

/-- Algebraic row for the L-value after passing through the rational basis. -/
def lrow (i : s) (k : ι) : AlgNumbers :=
  ∑ a : (ZMod i.val.f)ˣ, coefficient i.val.χ a * (q (.inr ⟨i, a⟩) k : AlgNumbers)

/-- The basis change recovers each normalized character sum on the whole sample. -/
theorem lrow_eval (hq : Coordinates p s e q) (i : s) (t : Sample s) :
    ∑ k, (lrow p s q i k : ℂ) * column p s (e k) t = eigen i t * i.val.value := by
  rw [← column_transform p s i t]
  change ∑ k, algebraMap AlgNumbers ℂ (lrow p s q i k) * _ = _
  simp only [lrow, map_sum, map_mul, map_ratCast, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [mul_assoc, ← mul_sum, IntermediateField.algebraMap_apply]
  rw [hq]

/-- The combined matrix on the chosen rational basis. -/
def matrix : p ⊕ s → ι → AlgNumbers :=
  Sum.elim (fun (i : p) k => (q (.inl i) k : AlgNumbers)) (lrow p s q)

/-- No auxiliary rank assumption enters the numerical change of variables. -/
theorem matrix_independent (hq : Coordinates p s e q) :
    LinearIndependent AlgNumbers (matrix p s q) := by
  apply rows_independent p s (fun k => column p s (e k)) (fun i => q (.inl i)) (lrow p s q)
  · intro i t
    rw [hq, column_prime]
  · exact lrow_eval p s e q hq

/-- The identity embedding gives numerical equality, with no Tate correction. -/
theorem matrix_eval (hq : Coordinates p s e q) (i : p ⊕ s) :
    ∑ k, matrix p s q i k • arch p s (e k) 1 = outputs p s i := by
  simp only [← column_one, Algebra.smul_def]
  cases i with
  | inl u =>
    simp only [matrix, Sum.elim_inl, map_ratCast, outputs]
    rw [hq, column_prime]
  | inr i =>
    simp only [matrix, Sum.elim_inr, IntermediateField.algebraMap_apply,
      lrow_eval p s e q hq, map_one, one_mul, outputs]

/-- Preserve the separate Tate line in the rectangular row transformation. -/
def augment {I J K : Type} [Field K] (M : I → J → K) : Option I → Option J → K
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some i, some k => M i k

/-- Appending the identity row and column preserves full row rank. -/
theorem augment_independent {I J K : Type} [Field K] [Fintype I] (M : I → J → K)
    (hM : LinearIndependent K M) : LinearIndependent K (augment M) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  have hh (j : Option J) : c none * augment M none j +
      ∑ i, c (some i) * augment M (some i) j = 0 := by
    let E : (Option J → K) →ₗ[K] K := LinearMap.proj j
    have he := congrArg E h
    simp only [map_sum, map_smul, map_zero, map_add, Fintype.sum_option] at he
    exact he
  rintro (_ | i)
  · simpa only [augment, mul_one, mul_zero, sum_const_zero, add_zero] using hh none
  · apply Fintype.linearIndependent_iff.mp hM (fun i => c (some i)) _ i
    funext j
    let E : (J → K) →ₗ[K] K := LinearMap.proj j
    change E (∑ i, c (some i) • M i) = 0
    simp only [map_sum, map_smul]
    change (∑ i, c (some i) * M i j) = 0
    simpa only [augment, mul_zero, zero_add] using hh (some j)

/-- The normalized marked row, retaining one split Tate coordinate. -/
def periods (i : Option ι) : ℂ := i.elim tau (fun k => arch p s (e k) 1)

/-- The numerical change of coordinates for the full finite test. -/
theorem change_basis (hq : Coordinates p s e q)
    (ha : AlgebraicIndependent AlgNumbers (periods p s e)) :
    AlgebraicIndependent AlgNumbers (fun i : Option (p ⊕ s) => i.elim tau (outputs p s)) := by
  convert Lerch.algebraicIndependent_rows ha
    (augment_independent _ (matrix_independent p s e q hq)) using 1
  funext i
  rcases i with _ | i
  · simp only [Fintype.sum_option, augment, periods, Option.elim_none, one_smul,
      zero_smul, sum_const_zero, add_zero]
  · simp only [Fintype.sum_option, augment, periods, Option.elim_some, zero_smul,
      zero_add, matrix_eval p s e q hq]

end OddZeta.V3.Character

#lint+ docBlameThm

