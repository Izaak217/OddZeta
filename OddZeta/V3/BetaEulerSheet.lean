module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerRecover
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerSheet · v3.0.0

The retained and full tables at mixed levels. All constants of the
relations are explicit elements of the base field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta Beta.Euler Finset

variable {n : ℕ} {D : Type} [LinearOrder D]
variable {R W : Type*} [Field R] [CharZero R] [AddCommGroup W] [Module R W]


variable {ι : Type} {q : ι → ℕ} {J : ι → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

/-- The full array, including the elementary and repeated entries. -/
abbrev Sheet (q : ι → ℕ) (J : ι → Type) :=
  (Σ i, J i × Slot (q i)) ⊕ (Σ i, J i × J i × Slot (q i))

/-- Compact-column evaluation on an arbitrary full array. -/
def firstAt {R : Type*} (x : Sheet q J → R) (i : ι) (j : J i) (a : Slot (q i)) : R :=
  x (.inl ⟨i,j,a⟩)

/-- Pole-column evaluation on an arbitrary full array. -/
def poleAt {R : Type*} (x : Sheet q J → R) (i : ι) (j l : J i) (k : Slot (q i)) : R :=
  x (.inr ⟨i,j,l,k⟩)

/-- The full array of actual complex integral values. -/
def readAll (q : ι → ℕ) (t : ∀ i, J i → ℝ) : Sheet q J → ℂ :=
  Sum.elim (fun x => (Beta.Euler.I x.2.2 (t x.1 x.2.1):ℂ))
    (fun x => Beta.Euler.J x.2.2.2 (t x.1 x.2.1) (t x.1 x.2.2.1))

/-- Inclusion of the retained columns in the full array. -/
def retain (q : ι → ℕ) (J : ι → Type) [∀ i, LinearOrder (J i)] :
    Affine q J → Sheet q J :=
  Sum.map (fun x => ⟨x.1,x.2.1,x.2.2.val⟩) (fun x => ⟨x.1,x.2.val⟩)

/-- The retained entries literally occur in the array. -/
theorem read_retain (a : Affine q J) : readAll q t (retain q J a) = readValues q t a := by
  cases a <;> rfl

/-- Elementary data of the arguments and the coefficient field. -/
structure Ground (B : IntermediateField ℚ ℂ) (q : ι → ℕ) (t : ∀ i, J i → ℝ) : Prop where
  /-- Positive genus. -/
  level : ∀ i, 3 ≤ q i
  /-- Interior endpoints. -/
  interval : ∀ i j, t i j ∈ Set.Ioo (0:ℝ) 1
  /-- All arguments are algebraic. -/
  algebraic : ∀ i j, (t i j:ℂ) ∈ algebraicClosure ℚ ℂ
  /-- Coefficients contain algebraic numbers. -/
  roots : algebraicClosure ℚ ℂ ≤ B
  /-- They contain principal logarithms of nonzero algebraic numbers. -/
  logs : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B

omit [∀ i, LinearOrder (J i)] in
/-- The full compact coordinates evaluate to the Euler integrals. -/
theorem readAll_first (i : ι) (j : J i) (a : Slot (q i)) :
    firstAt (readAll q t) i j a = (Beta.Euler.I a (t i j):ℂ) := rfl

omit [∀ i, LinearOrder (J i)] in
/-- The full pole coordinates evaluate to the rotated integrals. -/
theorem readAll_pole (i : ι) (j l : J i) (k : Slot (q i)) :
    poleAt (readAll q t) i j l k = Beta.Euler.J k (t i j) (t i l) := rfl

/-- The scalar term in reversal. -/
def axis (k : Slot n) (s t : ℝ) : ℂ :=
  (L n s:ℂ) - L n t - Complex.log (-root k)

namespace Ground

variable (H : Ground B q t)

/-- The middle entry, as a scalar. -/
def middle (i : ι) (j : J i) (a : Slot (q i)) (ha : 2*index a = q i) : B :=
  ⟨(Beta.Euler.I a (t i j):ℂ),I_middle_mem a ha H.roots H.logs
    (H.interval i j) (H.algebraic i j)⟩

/-- The elementary sum, as a scalar. -/
def oddSum (i : ι) (j l : J i) (he : Even (q i)) : B :=
  ⟨∑ k ∈ oddRotations (q i), Beta.Euler.J k (t i j) (t i l),
    odd_sum_mem he (by have := H.level i; omega) H.logs
      (H.interval i j) (H.interval i l) (H.algebraic i j) (H.algebraic i l)⟩

/-- The logarithmic terms in reversal, as a scalar. -/
def constant (i : ι) (j l : J i) (k : Slot (q i)) : B :=
  ⟨axis k (t i j) (t i l),B.sub_mem (B.sub_mem
    (L_mem (level_pos k) H.logs (H.interval i j) (H.algebraic i j))
    (L_mem (level_pos k) H.logs (H.interval i l) (H.algebraic i l)))
    (H.logs _ ((algebraicClosure ℚ ℂ).neg_mem (root_mem k)) (neg_ne_zero.mpr (root_ne_zero k)))⟩

/-- Scalar bilinear coefficient at a compact exponent. -/
def coefficient (hB : algebraicClosure ℚ ℂ ≤ B) (k a : Slot n) : B :=
  ⟨weight k a,hB (weight_mem k a)⟩

end Ground


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
