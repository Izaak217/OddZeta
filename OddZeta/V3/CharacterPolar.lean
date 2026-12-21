module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterWeights
public import OddZeta.V3.CharacterKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Projecting the actual geometric extensions · v3.0.0

The signed average of two conjugate arguments is taken in the same
weight and at the same conductor. The coefficient two is cleared on
the integral source. This construction uses the Baer operation only
on actual marked extensions with the same Tate quotient.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

variable {I X : Type} {H : Subgroup Gamma} {w : ℕ}
  {b : I → H → ℚ_[2]} {v : I → X → ℂ}

open IntegralExtension

/-- The average of a cohomological entry and a signed partner. -/
def average {K : Type} [Field K] (ε : ℤ) (x y : K) : K := (x + (ε : K) * y) / 2

/-- The signed combination of two Galois representatives has the
expected finite class. No division occurs in the finite quotient. -/
theorem reduced_pair (z z' : H → ℤ_[2]) (w a : ℕ) (ε : ℤ) :
    reduced H w a (fun g => z g + ε • z' g) =
      reduced H w a z + ε • reduced H w a z' := by
  unfold reduced
  rw [← map_zsmul, ← map_add]
  congr 1
  funext g
  rw [map_add, map_zsmul]
  rfl

namespace IntegralSource

/-- Comparison on a pairwise average. The same integral reduction map
works after clearing the denominator on every marked lift. -/
def pair (D : IntegralSource H w b v) (e : I → I) (ε : ℤ) :
    IntegralSource H w (fun i g => average ε (b i g) (b (e i) g))
      (fun i x => average ε (v i x) (v (e i) x)) where
  B := D.B
  c i := D.c i + ε • D.c (e i)
  m := 2 * D.m
  positive := Nat.mul_pos (by decide) D.positive
  reg := D.reg
  hodge i x := by
    rw [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, D.hodge, D.hodge,
      Nat.cast_mul, Nat.cast_ofNat, average]
    ring
  z i g := D.z i g + ε • D.z (e i) g
  offset i := D.offset i + (ε : ℚ_[2]) * D.offset (e i)
  twist i g := by
    rw [zsmul_eq_mul, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_intCast,
      D.twist, D.twist, Nat.cast_mul, Nat.cast_ofNat, average]
    ring
  red := D.red
  injective := D.injective
  compatible a ha i := by
    rw [map_add, map_zsmul, D.compatible a ha, D.compatible a ha, reduced_pair]

end IntegralSource

/-- A geometric class of marked Tate extensions with the same unit and
specified Tate quotient. Only the Baer operation for classes in this
predicate is used. -/
structure Extensions (H : Subgroup Gamma) (R : RowTheory H ℚ_[2]) where
  /-- A marked extension over the fixed field and its two comparison entries. -/
  realized : ℕ → (H → ℚ_[2]) → ℂ → Prop
  /-- A marked extension satisfies the triangular action law. -/
  comp : ∀ {w b z}, realized w b z → b ∈ entries H w
  /-- Its actual row is a geometric row. -/
  row : ∀ {w b z}, realized w b z →
    R.presented Bool (fun g => pairRow (b g)) (pairRow z)
  /-- Addition of extensions and integral pushout in the same degree. -/
  baer : ∀ {w b c z t}, realized w b z → realized w c t → ∀ ε : ℤ,
    realized w (fun g => b g + (ε : ℚ_[2]) * c g) (z + (ε : ℂ) * t)

variable {p : Finset Nat.Primes} {s : Finset Index} {R : RowTheory H ℚ_[2]}

/-- Reflect the argument inside the same conductor. -/
def opposite (i : Grade p s w) : Grade p s w :=
  match i with
  | ⟨.inl q, h⟩ => ⟨.inl q, h⟩
  | ⟨.inr ⟨k, a⟩, h⟩ => ⟨.inr ⟨k, -a⟩, h⟩

/-- The unprojected analytic value. Only degrees above one use this list. -/
def raw (i : Grade p s w) (x : (ZMod (level s))ˣ) : ℂ :=
  match i.val with
  | .inl q => primeLog q.val
  | .inr ⟨k, a⟩ =>
    HurwitzZeta.expZeta (ZMod.toAddCircle (a.val * (ZMod.unitsMap (divides k) x).val)) w

/-- The average gives the exact numerical value of the projected column. -/
theorem raw_average (hw : 1 < w) (i : Grade p s w) (x : (ZMod (level s))ˣ) :
    average ((-1 : ℤ) ^ (w - 1)) (raw i x) (raw (opposite i) x) = arch p s i.val x := by
  rcases i with ⟨q | ⟨k, a⟩, he⟩
  · exact (hw.ne he).elim
  have hj : k.val.j = w := he
  simp only [average, Int.cast_pow, Int.cast_neg, Int.cast_one, raw, opposite,
    Units.val_neg, neg_mul, arch, hj, projected]

/-- The normalized Hodge imaginary part in one weight. -/
def hodgePart (w : ℕ) (z : ℂ) : ℂ := ((z / tau ^ w).im : ℂ) * Complex.I * tau ^ w

/-- Discarding the real Tate component before or after pairing gives the
same marked reading. -/
theorem raw_marked (hw : 1 < w) (i : Grade p s w) (x : (ZMod (level s))ˣ) :
    hodgePart w (raw i x) = regulator p s i.val x := by
  rw [regulator_eq]
  rcases i with ⟨q | ⟨k, a⟩, he⟩
  · exact (hw.ne he).elim
  have hj : k.val.j = w := he
  simp only [raw, arch, hj, projected_hodge hw, hodgePart]

/-- The real Tate component makes no contribution to this reading. -/
theorem hodgePart_shift (w : ℕ) (z : ℂ) (a : ℝ) :
    hodgePart w (z + (a : ℂ) * tau ^ w) = hodgePart w z := by
  rw [hodgePart, hodgePart, add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ tau_ne),
    Complex.add_im, Complex.ofReal_im, add_zero]

/-- This reading is idempotent. -/
theorem hodgePart_twice (w : ℕ) (z : ℂ) :
    hodgePart w (hodgePart w z) = hodgePart w z := by
  unfold hodgePart
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ tau_ne), Complex.mul_I_im, Complex.ofReal_re]

/-- The reading is rational linear and commutes with the signed average. -/
theorem hodgePart_average (w : ℕ) (ε : ℤ) (x y : ℂ) :
    average ε (hodgePart w x) (hodgePart w y) = hodgePart w (average ε x y) := by
  have he : average ε x y / tau ^ w =
      (x / tau ^ w + (ε : ℂ) * (y / tau ^ w)) / (2 : ℝ) := by
    rw [average, Complex.ofReal_ofNat]
    ring
  rw [average, hodgePart, hodgePart, hodgePart, he, Complex.div_ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  push_cast
  ring

/-- Input from the individual unprojected extensions. The arithmetic
comparison takes the Hodge component in its own weight. -/
structure RawDegree (p : Finset Nat.Primes) (s : Finset Index) (w : ℕ)
    (H : Subgroup Gamma) (R : RowTheory H ℚ_[2]) (A : Extensions H R) where
  /-- Actual Galois entries before projection. -/
  b : Grade p s w → H → ℚ_[2]
  /-- The top marked extension at each argument. -/
  realized : ∀ i, A.realized w (b i) (raw i 1)
  /-- Integral comparison on the unprojected classes in the common field. -/
  source : IntegralSource H w b (fun i x => hodgePart w (raw i x))

namespace RawDegree

variable {A : Extensions H R} (D : RawDegree p s w H R A)

/-- The signed arithmetic average. -/
def projectedEntry (i : Grade p s w) (g : H) : ℚ_[2] :=
  average ((-1 : ℤ) ^ (w - 1)) (D.b i g) (D.b (opposite i) g)

/-- The group law is preserved by the projection. -/
theorem projectedEntry_mem (i : Grade p s w) : D.projectedEntry i ∈ entries H w := by
  intro g l
  have h := A.comp (D.realized i)
  have h' := A.comp (D.realized (opposite i))
  simp only [projectedEntry, average, h g l, h' g l]
  ring

/-- The geometric row follows by Baer sum and marked rational scaling. -/
theorem projected_row (hw : 1 < w) (scale : Kummer.ScaleRule R) (i : Grade p s w) :
    R.presented Bool (fun g => pairRow (D.projectedEntry i g)) (pairRow (arch p s i.val 1)) := by
  have he := A.baer (D.realized i) (D.realized (opposite i)) ((-1 : ℤ) ^ (w-1))
  have h := scale _ _ (A.row he) (1/2) (by norm_num)
  rw [← raw_average hw i 1]
  convert h using 1
  · funext g
    apply congrArg pairRow
    simp only [projectedEntry, average, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring
  · apply congrArg pairRow
    simp only [average, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring

/-- The regulator of the projected class is its exact column. -/
def projectedSource (hw : 1 < w) :
    IntegralSource H w D.projectedEntry (fun i => regulator p s i.val) := by
  let ε := (-1 : ℤ) ^ (w - 1)
  have he : (fun i : Grade p s w => fun x =>
      average ε (hodgePart w (raw i x)) (hodgePart w (raw (opposite i) x))) =
      fun i => regulator p s i.val := by
    funext i x
    rw [hodgePart_average, raw_average hw, ← regulator_eq, ← raw_marked hw i, hodgePart_twice]
  rw [← he]
  exact D.source.pair opposite ε

/-- Actual higher-weight inputs for the simultaneous theorem. -/
def degree (hw : 1 < w) (scale : Kummer.ScaleRule R) : Degree p s w H R where
  b := D.projectedEntry
  comp := D.projectedEntry_mem
  row := D.projected_row hw scale
  source := D.projectedSource hw

end RawDegree

end OddZeta.V3.Character

#lint+ docBlameThm

