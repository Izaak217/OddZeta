module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterReduction
public import OddZeta.V3.CharacterBasis
public import OddZeta.V3.CharacterJoint

/-! # Primitive Dirichlet values from the finite comparison maps · v3.0.0

The input at each weight consists of the source group, integral cochains for
a common multiple of the geometric classes, an additive regulator, and
the finite reduction maps into cochains modulo coboundaries. The kernel
condition is injectivity modulo each power of two. The proof constructs
the rational comparison readers required in `CharacterComparison`.

These geometric comparison statements are external. In weight one the
squared-modulus formula of `CharacterProjection` supplies the positive
arguments. The cochain condition still concerns the actual Kummer classes
over the common field. It makes no real-field assumption about that field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Finset IntegralExtension

/-- One weight in the finite comparison. The source need not be
torsion-free. Its regulator is a single additive map into the embedding rows. -/
structure IntegralSource (H : Subgroup Gamma) (w : ℕ) {I X : Type}
    (b : I → H → ℚ_[2]) (v : I → X → ℂ) where
  /-- Integral source in this degree. -/
  B : Type
  /-- Only the additive group law is used before tensoring. -/
  [group : AddCommGroup B]
  /-- Finite generation, allowing a finite set of places in weight one. -/
  [fg : Module.Finite ℤ B]
  /-- Integral multiples of the marked classes. -/
  c : I → B
  /-- Common denominator for all columns in this weight. -/
  m : ℕ
  /-- The denominator cannot vanish. -/
  positive : 0 < m
  /-- The additive archimedean regulator in the chosen normalization. -/
  reg : B →+ (X → ℂ)
  /-- The regulator of each multiple recovers its normalized marking. -/
  hodge : ∀ i x, reg (c i) x = (m : ℂ) * v i x
  /-- Integral representatives, before reduction. -/
  z : I → H → ℤ_[2]
  /-- The choices of lifts can differ by coboundaries. -/
  offset : I → ℚ_[2]
  /-- These representatives belong to the same geometric classes after twisting. -/
  twist : ∀ i g, (z i g : ℚ_[2]) =
    (m : ℚ_[2]) * ((chi g.val).val : ℚ_[2]) ^ w * b i g +
      (((chi g.val).val : ℚ_[2]) ^ w - 1) * offset i
  /-- The finite realizations on the integral source. -/
  red : ∀ a, B →+ Classes H w a
  /-- A zero reduction implies divisibility inside this source, as in (9). -/
  injective : ∀ a, 0 < a → ∀ x, red a x = 0 → ∃ y, x = ((2 : ℤ) ^ a) • y
  /-- Compatibility on the actual cochains at every positive level. -/
  compatible : ∀ a, 0 < a → ∀ i, red a (c i) = reduced H w a (z i)

attribute [instance] IntegralSource.group IntegralSource.fg

namespace IntegralSource

variable {H : Subgroup Gamma} {w : ℕ} {I X : Type}
  {b : I → H → ℚ_[2]} {v : I → X → ℂ} (D : IntegralSource H w b v)

/-- Recover the exact marked readings with integer coordinates in the source.
Unused weights put no constraint on the common bound. -/
theorem coordinates : ∃ n : ℕ, ∀ d : ℕ, (Nonempty I → n ≤ d) →
    ∃ (q : Fin d → D.B →+ ℤ) (r : Fin d → X → ℂ),
      ∀ i x, ∑ k, (q k (D.c i) : ℂ) * r k x = v i x := by
  obtain ⟨n, hn⟩ := finite_coordinates D.reg
  refine ⟨n, fun d hd => ?_⟩
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨0, 0, fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨q, r, hr⟩ := hn d (hd h)
    refine ⟨q, fun k x => r k x / D.m, fun i x => ?_⟩
    simp only [← mul_div_assoc, ← sum_div, hr, D.hodge]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr D.positive.ne')

/-- Construct a dyadic coordinate functional by the finite-coefficient argument. -/
theorem reader [Fintype I] (q : D.B →+ ℤ) :
    ∃ E : (H → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2],
      (∀ u, E (fun g => u - u * tate g.val ^ w) = 0) ∧
      ∀ i, E (b i) = (q (D.c i) : ℚ_[2]) :=
  finite_reader D.c D.z b D.red D.injective D.compatible D.m D.offset D.twist q

end IntegralSource

/-- All occurrences of columns of weight w in the original finite pool. -/
abbrev Grade (p : Finset Nat.Primes) (s : Finset Index) (w : ℕ) :=
  {c : Column p s // weight p s c = w}

/-- External geometric and arithmetic comparison at finite levels. All
columns can occur here, including any number of dependent copies. -/
structure IntegralComparison (p : Finset Nat.Primes) (s : Finset Index)
    (H : Subgroup Gamma) (R : RowTheory H ℚ_[2]) where
  /-- Finite field of definition. -/
  finite : H.index ≠ 0
  /-- Upper entries in the cohomological convention. -/
  b : H → Column p s → ℚ_[2]
  /-- Group law on the marked systems. -/
  comp : ∀ g h c, b (g * h) c = b h c + b g c * tate h.val ^ weight p s c
  /-- The split Tate coordinate. -/
  tateRow : R.presented Bool (fun g => pairRow (tate g.val)) (pairRow tau)
  /-- The exact numerical rows at the distinguished embedding. -/
  row : ∀ c, R.presented Bool (fun g => pairRow (b g c)) (pairRow (arch p s c 1))
  /-- Reduction and comparison data in each weight, with a common multiple
  inside a weight. Empty degrees can use a trivial source. -/
  source : ∀ w, IntegralSource H w (fun i : Grade p s w => fun g => b g i.val)
    (fun i => regulator p s i.val)

namespace IntegralComparison

variable {p : Finset Nat.Primes} {s : Finset Index} {H : Subgroup Gamma}
  {R : RowTheory H ℚ_[2]} (D : IntegralComparison p s H R)

include D in
/-- Finite generation and the reduction maps produce the whole dyadic
comparison. The common bound is chosen only over the active weights. -/
theorem comparison_exists : Nonempty (Comparison p s H R) := by
  classical
  choose n hn using fun w => (D.source w).coordinates
  let d := ∑ c : Column p s, n (weight p s c)
  have hd (w : ℕ) (h : Nonempty (Grade p s w)) : n w ≤ d := by
    obtain ⟨⟨c, hc⟩⟩ := h
    rw [← hc]
    exact single_le_sum (fun j _ => Nat.zero_le (n (weight p s j))) (mem_univ c)
  choose q r hr using fun w => hn w d (hd w)
  choose read hb he using fun w k => (D.source w).reader (q w k)
  let a := fun (c : Column p s) => (⟨c, rfl⟩ : Grade p s (weight p s c))
  refine ⟨{
    finite := D.finite
    b := D.b
    comp := D.comp
    tateRow := D.tateRow
    row := D.row
    d := d
    mot := fun c k => q (weight p s c) k ((D.source (weight p s c)).c (a c))
    reg := r
    hodge := ?_
    read := read
    boundary := hb
    arithmetic := ?_ }⟩
  · intro c x
    simp only [Rat.cast_intCast]
    exact hr (weight p s c) (a c) x
  · intro c k
    simp only [Rat.cast_intCast]
    exact he (weight p s c) k (a c)

/-- A choice of the comparison constructed above. -/
def comparison : Comparison p s H R := Classical.choice D.comparison_exists

include D in
/-- A finite joint list from integral finite-coefficient comparison and the
fixed-line test. No dyadic coordinate reader is required as input. -/
theorem finite_result (test : R.FixedLine) :
    AlgebraicIndependent AlgNumbers (fun i : Option (p ⊕ s) =>
      tateValues (Option.map (Sum.map Subtype.val Subtype.val) i)) :=
  finite_joint D.comparison test

end IntegralComparison

/-- A choice of geometric presentation and integral comparison data for
every finite test. The sources and extension fields may depend on the test. -/
structure IntegralSystems where
  /-- Arithmetic group of each comparison. -/
  group : Finset Nat.Primes → Finset Index → Subgroup Gamma
  /-- Geometric row theory on that group. -/
  rows : ∀ p s, RowTheory (group p s) ℚ_[2]
  /-- The finite-level arithmetic and archimedean comparisons. -/
  data : ∀ p s, IntegralComparison p s (group p s) (rows p s)

/-- Passage from the integral comparison to the rationalized marked data. -/
def IntegralSystems.systems (D : IntegralSystems) : Systems where
  group := D.group
  rows := D.rows
  comparison p s := (D.data p s).comparison

/-- Joint primitive character theorem from the explicit finite-level
comparison and the fixed-line test. The values are the actual π, prime
logarithms, and Mathlib Dirichlet L-functions at every allowed index. -/
theorem joint_integral (D : IntegralSystems) (test : ∀ p s, (D.rows p s).FixedLine) :
    AlgebraicIndependent AlgNumbers values :=
  joint D.systems test

end OddZeta.V3.Character

#lint+ docBlameThm

