module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterColumns
public import OddZeta.V3.CharacterProjection
public import OddZeta.V3.WeightRows
import Mathlib.Tactic.Ring

/-! # Marked comparison in one finite test · v3.0.0

The source is the rational span of the finitely many extension classes in the
test. In each degree one chooses its own basis and pads it with zeros to a
common size. The Hodge coordinates below are the parity projections themselves,
including their common weight-dependent normalization.

On the dyadic side an injection of the extended source into extension classes
gives linear coordinate readers: invert on the image, compose with the quotient
by split cocycles, and extend linearly. No continuity of these readers is used.
Their existence, the Hodge markings and geometric presentations are external
comparison inputs. The fixed-line test is kept separate. Neither non-splitting
of a selected family nor a numerical independence claim is an input.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Finset

variable {p : Finset Nat.Primes} {s : Finset Index}
  {H : Subgroup Gamma} {R : RowTheory H ℚ_[2]}

/-- Regulator reading in the comparison field, calculated from the positive
squared moduli at weight one and the normalized imaginary parts above it. -/
def regulator (p : Finset Nat.Primes) (s : Finset Index) :
    Column p s → (ZMod (level s))ˣ → ℂ
  | .inl q, _ => primeLog q.val
  | .inr ⟨i, a⟩, b => detector i.val (a.val * (ZMod.unitsMap (divides i) b).val)

/-- The regulator coincides with the actual numerical period after the
specified parity projection. -/
theorem regulator_eq (c : Column p s) (x : (ZMod (level s))ˣ) :
    regulator p s c x = arch p s c x := by
  rcases c with _ | ⟨i, a⟩
  · rfl
  · exact detector_eq i.val (a.isUnit.mul (ZMod.unitsMap (divides i) x).isUnit)

/-- Marked geometric data at one finite common level. The comparison maps are
asked for on the original pool, before a rational basis is selected. -/
structure Comparison (p : Finset Nat.Primes) (s : Finset Index)
    (H : Subgroup Gamma) (R : RowTheory H ℚ_[2]) where
  /-- Galois group of a finite extension over which the rows are presented. -/
  finite : H.index ≠ 0
  /-- Upper triangular entries for the geometric systems. -/
  b : H → Column p s → ℚ_[2]
  /-- Cohomological convention, with inverse cyclotomic character. -/
  comp : ∀ g h c, b (g * h) c = b h c + b g c * tate h.val ^ weight p s c
  /-- The pure Tate row. -/
  tateRow : R.presented Bool (fun g => pairRow (tate g.val)) (pairRow tau)
  /-- Two-column marked comparisons including the prime logarithms. -/
  row : ∀ c, R.presented Bool (fun g => pairRow (b g c)) (pairRow (arch p s c 1))
  /-- A common upper bound for the dimensions of the finite rational spans. -/
  d : ℕ
  /-- Rational coordinates of the given classes within each weight. -/
  mot : Column p s → Fin d → ℚ
  /-- Normalized regulator of the chosen rational generators at all embeddings. -/
  reg : ℕ → Fin d → (ZMod (level s))ˣ → ℂ
  /-- Archimedean marking on the same classes. -/
  hodge : ∀ c x, ∑ k, (mot c k : ℂ) * reg (weight p s c) k x = regulator p s c x
  /-- Dyadic component maps on cochains, indexed by the weight and source coordinate. -/
  read : ℕ → Fin d → (H → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2]
  /-- The components factor through the quotient by the split extensions. -/
  boundary : ∀ w k u, read w k (fun g => u - u * tate g.val ^ w) = 0
  /-- Agreement with the rational source on the given pool of extensions. -/
  arithmetic : ∀ c k, read (weight p s c) k (fun g => b g c) = (mot c k : ℚ_[2])

namespace Comparison

variable (D : Comparison p s H R) {ι : Type} (e : ι → Column p s)

/-- Restrict the actual upper triangular systems to any finite list. -/
def action : Triangular ι H ℚ_[2] where
  t := tate.comp H.subtype
  w i := weight p s (e i)
  b g i := D.b g (e i)
  comp g h i := D.comp g h (e i)

/-- Infinite order survives passage to the common field. -/
theorem infinite : ∃ g : H, Function.Injective (fun n : ℕ => (D.action e).t g ^ n) := by
  obtain ⟨g, hg⟩ := tate_infinite
  obtain ⟨m, hm, _, hm'⟩ := H.exists_pow_mem_of_index_ne_zero D.finite g
  refine ⟨⟨g ^ m, hm'⟩, ?_⟩
  intro i j he
  change tate (g ^ m) ^ i = tate (g ^ m) ^ j at he
  simp only [map_pow, ← pow_mul] at he
  exact Nat.eq_of_mul_eq_mul_left hm (hg he)

variable [Fintype ι]

/-- Apply the dyadic comparison map to one split pushout. -/
theorem split_coordinates (i : ι) (c : Fiber (D.action e) i → ℚ_[2]) (u : ℚ_[2])
    (hu : ∀ g, push (D.action e) i c g + u * (D.action e).t g ^ (D.action e).w i = u)
    (k : Fin D.d) :
    ∑ j, c j * (D.mot (e j.val) k : ℚ_[2]) = 0 := by
  let w := weight p s (e i)
  have hb : (∑ j, c j • (fun g => D.b g (e j.val))) =
      fun g => u - u * tate g.val ^ w := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact eq_sub_of_add_eq (hu g)
  have hr (j : Fiber (D.action e) i) :
      D.read w k (fun g => D.b g (e j.val)) = (D.mot (e j.val) k : ℚ_[2]) := by
    have hw : weight p s (e j.val) = w := j.property
    rw [← hw, D.arithmetic]
  have he := congrArg (D.read w k) hb
  simp only [map_sum, map_smul, smul_eq_mul, D.boundary, hr] at he
  exact he

/-- Any rational dependence in one weight is detected by the same dependence
of the marked archimedean columns, simultaneously at every embedding. -/
theorem rational_relation (i : ι) (a : Fiber (D.action e) i → ℚ)
    (ha : ∀ k, ∑ j, a j * D.mot (e j.val) k = 0) :
    ∑ j, a j • column p s (e j.val) = 0 := by
  let w := weight p s (e i)
  have hw (j : Fiber (D.action e) i) : weight p s (e j.val) = w := j.property
  funext x
  let E : (Sample s → ℂ) →ₗ[ℚ] ℂ := LinearMap.proj x
  change E (∑ j, a j • column p s (e j.val)) = 0
  simp only [map_sum, map_smul, Rat.smul_def]
  change ∑ j, (a j : ℂ) * column p s (e j.val) x = 0
  simp only [column, ← regulator_eq, ← D.hodge, hw]
  calc
    _ = (w : ℂ) ^ x.1.toAdd *
        ∑ k, ((∑ j, a j * D.mot (e j.val) k : ℚ) : ℂ) * D.reg w k x.2 := by
      simp only [Rat.cast_sum, Rat.cast_mul, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      ring
    _ = 0 := by simp only [ha, Rat.cast_zero, zero_mul, sum_const_zero, mul_zero]

/-- A nonzero dyadic relation would yield a nonzero rational one. No
independence statement over a larger field is inferred from a real rank alone. -/
theorem no_split (hi : LinearIndependent ℚ (column p s ∘ e)) (i : ι) :
    NoSplit (D.action e) i := by
  intro c hc hs
  obtain ⟨u, hu⟩ := hs
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ (show c j ≠ 0 from hj)
  have ha (k : Fin D.d) : ∑ l, φ (c l) * D.mot (e l.val) k = 0 := by
    have hh := D.split_coordinates e i c u hu k
    have hx (l : Fiber (D.action e) i) :
        c l * (D.mot (e l.val) k : ℚ_[2]) = D.mot (e l.val) k • c l := by
      rw [Rat.smul_def, mul_comm]
    simp_rw [hx] at hh
    have he := congrArg φ hh
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, map_zero] using he
  have hf := hi.comp (fun j : Fiber (D.action e) i => j.val) Subtype.val_injective
  exact hφ (Fintype.linearIndependent_iff.mp hf (fun j => φ (c j))
    (D.rational_relation e i _ ha) j)

include D in
/-- The common test acts on the whole selected family at once. -/
theorem selected (hi : LinearIndependent ℚ (column p s ∘ e)) (test : R.FixedLine) :
    AlgebraicIndependent AlgNumbers (periods p s e) := by
  apply OddZeta.V3.independent (D.action e) (fun i => weight_pos p s (e i)) (D.infinite e)
    (D.no_split e hi) R test
  rintro (_ | i)
  · exact D.tateRow
  · simpa only [Triangular.point, action, periods, Option.elim_some, Pi.zero_apply, add_zero]
      using D.row (e i)

end Comparison

end OddZeta.V3.Character

#lint+ docBlameThm

