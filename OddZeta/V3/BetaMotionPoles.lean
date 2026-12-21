module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionRotations
public import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Ring

/-! # The rotated-pole bracket and its retained coordinates · v3.0.0

We keep all nontrivial rotations above an ordered pair of different
endpoints and only the first half of the rotations on a diagonal.
The two terms of a commutator have opposite rotations. A single
choice of the cyclic vector and its dual reads each retained coordinate
separately, without a prime or prime-power restriction on the level.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

/-- A retained pole slot `(path, pole, rotation)`. -/
abbrev Pole (q : ℕ) (D : Type) [LinearOrder D] :=
  {p : D × D × Slot q // p.1 < p.2.1 ∨ (p.1 = p.2.1 ∧ 2 * index p.2.2 < q)}

/-- One compact vector per endpoint at each level. -/
abbrev First (K : Type) {I : Type} (q : I → ℕ) (J : I → Type) :=
  ∀ i, J i → Plane K (q i)

/-- The retained pole coordinates at all levels. -/
abbrev Centre (K : Type) {I : Type} (q : I → ℕ) (J : I → Type) [∀ i, LinearOrder (J i)] :=
  ∀ i, Pole (q i) (J i) → K

variable {K D : Type} [Field K] [LinearOrder D] {n : ℕ}

/-- A retained slot and a transposed, oppositely rotated retained slot cannot coincide. -/
theorem opposite_excluded (a b : Pole n D)
    (h : b.val.1 = a.val.2.1) (k : b.val.2.1 = a.val.1) :
    opposite b.val.2.2 ≠ a.val.2.2 := by
  have ha : a.val.1 ≤ a.val.2.1 := a.property.elim le_of_lt (fun h => h.1.le)
  have hb : b.val.1 ≤ b.val.2.1 := b.property.elim le_of_lt (fun h => h.1.le)
  have hba := h ▸ hb
  rw [k] at hba
  have ea := le_antisymm ha hba
  have eb : b.val.1 = b.val.2.1 := by rw [h,k,ea]
  have sa := (a.property.resolve_left (not_lt_of_ge ea.ge)).2
  have sb := (b.property.resolve_left (not_lt_of_ge eb.ge)).2
  intro e
  have he := index_opposite b.val.2.2
  rw [e] at he
  omega

namespace Polarization

variable (P : Polarization K n)

/-- The cross term in the lifted group law of one level. -/
def cross (x y : D → Plane K n) (a : Pole n D) : K :=
  P.ψ (rotate P.ζ (index a.val.2.2) (x a.val.2.1)) (y a.val.1)

/-- Its commutator entry, computed in the order of the two lifts. -/
def shift (x y : D → Plane K n) (a : Pole n D) : K :=
  P.cross x y a - P.cross y x a

/-- Formula (4) in the marked coordinates. -/
theorem shift_formula (x y : D → Plane K n) (a : Pole n D) :
    P.shift x y a =
      P.ψ (rotate P.ζ (index a.val.2.2) (x a.val.2.1)) (y a.val.1) +
      P.ψ (rotate P.ζ (index (opposite a.val.2.2)) (x a.val.1)) (y a.val.2.1) := by
  rw [shift, cross, cross, P.adjoint a.val.2.2 (y a.val.2.1),
    P.skew (y a.val.2.1), sub_neg_eq_add]

/-- A single pair of vectors realizes a multiple of one retained coordinate.
In the diagonal case its second rotation is outside the retained half. -/
theorem single (a : Pole n D) (t : K) :
    ∃ x y : D → Plane K n, ∀ b : Pole n D, P.shift x y b = if b = a then t else 0 := by
  obtain ⟨v,hv⟩ := P.read_surjective (fun r => if r = a.val.2.2 then t else 0)
  have he (r : Slot n) : P.ψ (rotate P.ζ (index r) 1) v =
      if r = a.val.2.2 then t else 0 := congrFun hv r
  let x := fun j : D => if j = a.val.2.1 then (1 : Plane K n) else 0
  let y := fun j : D => if j = a.val.1 then v else 0
  refine ⟨x,y,fun b => ?_⟩
  rw [P.shift_formula]
  have hz : P.ψ (rotate P.ζ (index (opposite b.val.2.2)) (x b.val.1)) (y b.val.2.1) = 0 := by
    by_cases h : b.val.1 = a.val.2.1
    · by_cases k : b.val.2.1 = a.val.1
      · rw [show x b.val.1 = 1 by simp [x,h], show y b.val.2.1 = v by simp [y,k],
          he, ite_eq_right (opposite_excluded a b h k)]
      · simp [y,k]
    · simp [x,h]
  rw [hz, add_zero]
  by_cases h : b.val.2.1 = a.val.2.1
  · by_cases k : b.val.1 = a.val.1
    · rw [show x b.val.2.1 = 1 by simp [x,h], show y b.val.1 = v by simp [y,k], he]
      have hiff : b = a ↔ b.val.2.2 = a.val.2.2 :=
        ⟨fun e => by rw [e], fun e => Subtype.ext (Prod.ext k (Prod.ext h e))⟩
      simp only [hiff]
    · have hn : b ≠ a := fun e => k (by rw [e])
      simp [y,k,hn]
  · have hn : b ≠ a := fun e => h (by rw [e])
    simp [x,h,hn]

end Polarization

end OddZeta.V3.Beta

#lint+ docBlameThm
