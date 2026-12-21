module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterPolar
import Mathlib.Tactic.Ring

/-! # The marked pullback and pushout for two Tate extensions · v3.0.0

Only the two canonical geometric operations on marked extensions with
the same quotient are needed. We compute both their arithmetic and
their comparison matrices, preserving the common unit. In particular
the geometric rule need not supply the resulting scalar formula.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Baer

variable {K : Type} [Field K]

/-- The two coordinates of one extension. -/
abbrev Plane (K : Type) := K × K

/-- The common-quotient fiber product, with its two unit coordinates. -/
abbrev Fiber (K : Type) := K × K × K

/-- The upper triangular matrix with the marked unit first. -/
def plane (b δ : K) (v : Plane K) : Plane K := (v.1 + b * v.2, δ * v.2)

/-- The first projection from the pullback. -/
def left (v : Fiber K) : Plane K := (v.1, v.2.2)

/-- The second projection from the pullback. -/
def right (v : Fiber K) : Plane K := (v.2.1, v.2.2)

omit [Field K] in
/-- The projections identify precisely pairs with a common quotient. -/
theorem pullback (u v : Plane K) (h : u.2 = v.2) :
    ∃! x : Fiber K, left x = u ∧ right x = v := by
  refine ⟨(u.1, v.1, u.2), ⟨rfl, Prod.ext rfl h⟩, ?_⟩
  intro x hx
  have h1 := congrArg Prod.fst hx.1
  have h2 := congrArg Prod.fst hx.2
  have h3 := congrArg Prod.snd hx.1
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- The joint action in fiber product coordinates. -/
def twin (b c δ : K) (v : Fiber K) : Fiber K :=
  (v.1 + b * v.2.2, v.2.1 + c * v.2.2, δ * v.2.2)

/-- Intertwining the two original marked matrices determines the pullback. -/
def Projects (T : Fiber K → Fiber K) (U V : Plane K → Plane K) : Prop :=
  (∀ v, left (T v) = U (left v)) ∧ (∀ v, right (T v) = V (right v))

/-- Both projections intertwine the indicated pullback matrix. -/
theorem projects (b c δ : K) :
    Projects (twin b c δ) (plane b δ) (plane c δ) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Integral pushout of the unit lines along the functional (1,e). -/
def addUnits (e : ℤ) (v : Fiber K) : Plane K := (v.1 + (e : K)*v.2.1, v.2.2)

/-- Every target vector has a lift in the pullback. -/
theorem onto (e : ℤ) : Function.Surjective (addUnits (K := K) e) := by
  intro u
  exact ⟨(u.1, 0, u.2), by simp [addUnits]⟩

/-- Exactly one copy of the unit is identified by this pushout. -/
theorem kernel (e : ℤ) (v : Fiber K) :
    addUnits e v = 0 ↔ ∃ x : K, v = (-(e : K) * x, x, 0) := by
  constructor
  · intro h
    have h₁ : v.1 + (e : K) * v.2.1 = 0 := congrArg Prod.fst h
    have h₂ : v.2.2 = 0 := congrArg Prod.snd h
    refine ⟨v.2.1, Prod.ext ?_ (Prod.ext rfl h₂)⟩
    change v.1 = -(e : K) * v.2.1
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left h₁
  · rintro ⟨x, rfl⟩
    simp [addUnits]

/-- The descended action through the marked quotient. -/
def Descends (e : ℤ) (T : Fiber K → Fiber K) (U : Plane K → Plane K) : Prop :=
  ∀ v, addUnits e (T v) = U (addUnits e v)

/-- Computing the upper entry in the pushout. -/
theorem descends (e : ℤ) (b c δ : K) :
    Descends e (twin b c δ) (plane (b+(e : K)*c) δ) := by
  intro v
  apply Prod.ext
  · simp only [addUnits, twin, plane]
    ring
  · rfl

variable {H : Subgroup Gamma} {R : RowTheory H ℚ_[2]}

/-- Geometric closure under the two canonical marked subquotients.
The comparison and the arithmetic actions must descend through exactly
the same rational maps in the chosen frames. -/
structure Operations (H : Subgroup Gamma) (R : RowTheory H ℚ_[2]) where
  /-- Geometrically presented marked rank-two objects. -/
  pair : ℕ → (H → Plane ℚ_[2] → Plane ℚ_[2]) → (Plane ℂ → Plane ℂ) → Prop
  /-- Geometrically presented fiber products with two marked units. -/
  triple : ℕ → (H → Fiber ℚ_[2] → Fiber ℚ_[2]) → (Fiber ℂ → Fiber ℂ) → Prop
  /-- Group law of an arithmetic action. -/
  mul : ∀ {w U V}, pair w U V → ∀ g h v, U (g*h) v = U g (U h v)
  /-- The integral functional on the common unit gives a geometric row. -/
  first : ∀ {w U V}, pair w U V →
    R.presented Bool
      (fun g i => if i then (U g (0,1)).1 else (U g (1,0)).1)
      (fun i => if i then (V (0,1)).1 else (V (1,0)).1)
  /-- Admissibility of the fiber product over the common Tate quotient. -/
  pull : ∀ {w U U' V V' T T'}, pair w U U' → pair w V V' →
    (∀ g, Projects (T g) (U g) (V g)) → Projects T' U' V' → triple w T T'
  /-- Admissibility after integral pushout of the marked unit lines. -/
  push : ∀ {w T T' U U'}, triple w T T' → ∀ e,
    (∀ g, Descends e (T g) (U g)) → Descends e T' U' → pair w U U'

/-- The Baer operation on entries is now a computed consequence of
marked pullback and pushout compatibility. -/
def Operations.extensions (D : Operations H R) : Extensions H R where
  realized w b z := D.pair w (fun g => plane (b g) (tate g.val ^ w)) (plane z (tau ^ w))
  comp := by
    intro w b z hb g h
    have he := congrArg Prod.fst (D.mul hb g h (0,1))
    simpa only [plane, mul_one, zero_add] using he
  row := by
    intro w b z hb
    have h := D.first hb
    simp only [plane, mul_one, zero_add, mul_zero, add_zero] at h
    exact h
  baer := by
    intro w b c z t hb hc e
    have ht := D.pull hb hc (fun g => projects (b g) (c g) (tate g.val ^ w))
      (projects z t (tau ^ w))
    exact D.push ht e (fun g => descends e (b g) (c g) (tate g.val ^ w))
      (descends e z t (tau ^ w))

end OddZeta.V3.Character.Baer

#lint+ docBlameThm
