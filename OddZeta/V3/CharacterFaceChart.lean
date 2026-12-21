module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterPair
public import OddZeta.V3.CharacterReset
import Mathlib.Tactic.Ring

/-! # Rational charts of the entire cubical suspension · v3.0.0

Choose at each coordinate one of its two face equations. Eliminate the
base coordinate using this equation. The other face contributes a torus
coordinate whenever its first factor is invertible. These charts cover
the whole suspension. All inverse formulas and denominator conditions
are given over an arbitrary field. Geometric smoothness from such a
regular atlas belongs to the scheme-theoretic interpretation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

variable {K : Type} [Field K] {n : ℕ} {z : K}

/-- Both original faces of each coordinate. -/
abbrev Label (n : ℕ) := Fin n × Bool

/-- Base of the marked suspension. -/
abbrev Base (z : K) (n : ℕ) := {t : Fin n → K // Pair.normal z t ≠ 0}

/-- Orientation of one affine coordinate at its chosen face. -/
def value (e : Bool) (x : K) : K := if e then 1 - x else x

/-- Either orientation is involutive. -/
theorem value_value (e : Bool) (x : K) : value e (value e x) = x := by
  cases e <;> simp [value]

/-- The opposite face is given by the complementary coordinate. -/
theorem value_not (e : Bool) (x : K) : value (!e) x = 1 - value e x := by
  cases e <;> simp [value]

/-- Equations of the marked faces. -/
def face (z : K) (n : ℕ) (b : Label n) (t : Base z n) : K := value b.2 (t.val b.1)

/-- Chart in which the unchosen first factors are invertible. -/
def Marked (e : Fin n → Bool) (x : Space (face z n)) : Prop :=
  ∀ i, x.u (i, !(e i)) ≠ 0

/-- The charts cover the suspension, even over fields of characteristic two. -/
theorem covered (x : Space (face z n)) : ∃ e, Marked e x := by
  classical
  refine ⟨fun i => if x.u (i, false) = 0 then false else true, fun i => ?_⟩
  by_cases h : x.u (i, false) = 0
  · have h₀ := x.prod (i, false)
    have h₁ := x.prod (i, true)
    simp only [h, zero_mul, face, value, Bool.false_eq_true, ite_false] at h₀
    intro hw
    simp only [h, ite_true, Bool.not_false] at hw
    simp [hw, face, value, ← h₀] at h₁
  · simp [h]

/-- Two affine coordinates and one invertible coordinate per pair of faces. -/
abbrev Coord (K : Type) [Field K] (n : ℕ) := Fin n → K × K × Kˣ

/-- Products of the two affine coordinates. -/
def products (p : Coord K n) (i : Fin n) : K := (p i).1 * (p i).2.1

/-- Base coordinates recovered by orientation. -/
def oriented (e : Fin n → Bool) (c : Fin n → K) (i : Fin n) : K := value (e i) (c i)

/-- The rational chart excludes only the pullback of the original divisor. -/
abbrev Domain (z : K) (e : Fin n → Bool) :=
  {p : Coord K n // Pair.normal z (oriented e (products p)) ≠ 0}

/-- Projection to coordinates in a chosen chart. -/
def extract {e : Fin n → Bool} (x : Space (face z n)) (h : Marked e x) : Coord K n :=
  fun i => (x.u (i, e i), x.v (i, e i), Units.mk0 (x.u (i, !(e i))) (h i))

/-- Recovering the base of a projected point. -/
theorem recover {e : Fin n → Bool} (x : Space (face z n)) (h : Marked e x) :
    oriented e (products (extract x h)) = x.base.val := by
  funext i
  change value (e i) (x.u (i, e i) * x.v (i, e i)) = x.base.val i
  rw [x.prod]
  exact value_value _ _

/-- Inverse coordinate formulas, with division only by the unchosen torus coordinate. -/
def assemble {e : Fin n → Bool} (p : Domain z e) : Space (face z n) where
  base := ⟨oriented e (products p.val), p.property⟩
  u b := if b.2 = e b.1 then (p.val b.1).1 else (p.val b.1).2.2.val
  v b := if b.2 = e b.1 then (p.val b.1).2.1 else
    value b.2 (oriented e (products p.val) b.1) / (p.val b.1).2.2.val
  prod b := by
    rcases b with ⟨i, j⟩
    by_cases h : j = e i
    · subst j
      simp [face, oriented, value_value, products]
    · simp only [h, ite_false, face]
      exact mul_div_cancel₀ _ (p.val i).2.2.ne_zero

/-- The reconstructed point belongs to the chosen chart. -/
theorem assembled {e : Fin n → Bool} (p : Domain z e) : Marked e (assemble p) := by
  intro i
  have hn : (!(e i)) ≠ e i := by cases e i <;> decide
  simpa only [assemble, hn, ite_false] using (p.val i).2.2.ne_zero

/-- Explicit regular coordinates on the covering charts, with both inverse laws. -/
def chartEquiv (z : K) (e : Fin n → Bool) :
    {x : Space (face z n) // Marked e x} ≃ Domain z e where
  toFun x := ⟨extract x.val x.property, by rw [recover]; exact x.val.base.property⟩
  invFun p := ⟨assemble p, assembled p⟩
  left_inv x := by
    apply Subtype.ext
    refine Space.ext (Subtype.ext (recover x.val x.property)) ?_ ?_
    · funext ⟨i, j⟩
      by_cases h : j = e i
      · simp [assemble, extract, h]
      have he : j = !(e i) := by cases j <;> cases he : e i <;> simp_all
      simp only [assemble, h, ite_false, extract, Units.val_mk0, ← he]
    · funext ⟨i, j⟩
      by_cases h : j = e i
      · simp [assemble, extract, h]
      have he : j = !(e i) := by cases j <;> cases he : e i <;> simp_all
      simp only [assemble, h, ite_false, recover]
      change face z n (i,j) x.val.base / x.val.u (i, !(e i)) = x.val.v (i,j)
      rw [← x.val.prod, he, mul_div_cancel_left₀ _ (x.property i)]
  right_inv p := by
    apply Subtype.ext
    funext i
    have hn : (!(e i)) ≠ e i := by cases e i <;> decide
    refine Prod.ext ?_ (Prod.ext ?_ (Units.ext ?_)) <;> simp [extract, assemble, hn]

/-- Reset on the active chart, leaving the torus coordinates fixed. -/
def setOne (i : Fin n) (p : Coord K n) : Coord K n :=
  fun j => if j = i then (1, products p j, (p j).2.2) else p j

/-- This operation changes no product, hence no base coordinate. -/
theorem setOne_products (i : Fin n) (p : Coord K n) : products (setOne i p) = products p := by
  funext j
  by_cases h : j = i <;> simp [products, setOne, h]

/-- In the active chart the actual reset is exactly the displayed polynomial operation. -/
theorem setOne_reset {e : Fin n → Bool} (i : Fin n) (p : Domain z e) :
    assemble (z := z) (e := e)
      ⟨setOne i p.val, by rw [setOne_products]; exact p.property⟩ =
      reset (i, e i) (assemble p) := by
  apply Space.ext
  · exact Subtype.ext (congrArg (oriented e) (setOne_products i p.val))
  · funext ⟨j,b⟩
    by_cases h : j = i
    · subst j
      by_cases he : b = e i
      · subst b
        simp [setOne, assemble, reset]
      · simp [setOne, assemble, reset, he]
    · simp [setOne, assemble, reset, h]
  · funext ⟨j,b⟩
    simp only [assemble, reset, setOne_products]
    by_cases h : j = i
    · subst j
      by_cases he : b = e i
      · subst b
        simp [setOne, face, oriented, value_value]
      · simp [setOne, he]
    · simp [setOne, h]

/-- On a chart avoiding the opposite faces the boundary consists precisely
of the vanishing products. -/
theorem boundary_products {e : Fin n → Bool} (p : Domain z e)
    (h : ∀ i, products p.val i ≠ 1) : boundary (assemble p) ↔ ∃ i, products p.val i = 0 := by
  constructor
  · rintro ⟨⟨i,j⟩, hi⟩
    change value j (value (e i) (products p.val i)) = 0 at hi
    by_cases he : j = e i
    · subst j
      exact ⟨i, (value_value _ _).symm.trans hi⟩
    · have hb : j = !(e i) := by cases j <;> cases he' : e i <;> simp_all
      rw [hb, value_not, value_value, sub_eq_zero] at hi
      exact (h i hi.symm).elim
  · rintro ⟨i, hi⟩
    exact ⟨(i,e i), (value_value (e i) _).trans hi⟩


end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
