module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionLists

/-! # Compact rotation and the consecutive orbit · v3.0.0

The compact split vector has no invariant or middle coordinate.
Consecutive retained powers applied to a single cyclic vector are
independent by the Vandermonde determinant, in either parity.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion


open Beta (Slot index index_bounds)
variable {K : Type} [Field K] {n : ℕ}

/-- The k-fold rotation in split coordinates. -/
def rotate (ζ : K) (k : ℕ) : Module.End K (Plane K n) where
  toFun x a := (ζ ^ index a.val)^k * x a
  map_add' x y := by funext a; exact mul_add _ _ _
  map_smul' b x := by funext a; exact mul_left_comm _ _ _

/-- Composition of powers of the rotation. -/
theorem rotate_add (ζ : K) (m k : ℕ) (x : Plane K n) :
    rotate ζ m (rotate ζ k x) = rotate ζ (m+k) x := by
  funext a
  simp [rotate, pow_add, mul_assoc]

/-- A full turn is the identity. -/
theorem rotate_full {ζ : K} (hζ : IsPrimitiveRoot ζ n) (x : Plane K n) :
    rotate ζ n x = x := by
  funext a
  change (ζ ^ index a.val)^n * x a = x a
  rw [← pow_mul, mul_comm (index a.val), pow_mul, hζ.pow_eq_one, one_pow, one_mul]


/-- The rotation has no nonzero invariant compact vector. -/
theorem no_fixed {ζ : K} (hζ : IsPrimitiveRoot ζ n) {x : Plane K n} (hx : rotate ζ 1 x = x) :
    x = 0 := by
  funext a
  have he := congrFun hx a
  change (ζ ^ index a.val)^1 * x a = x a at he
  rw [pow_one] at he
  change x a = 0
  by_contra hz
  have h1 : ζ ^ index a.val = 1 := mul_right_cancel₀ hz (he.trans (one_mul _).symm)
  exact (index_bounds a.val).1.ne' (hζ.pow_inj (index_bounds a.val).2
    ((index_bounds a.val).1.trans (index_bounds a.val).2) (h1.trans (pow_zero _).symm))

/-- A reindexing used only to apply the square Vandermonde determinant. -/
def enumerate (n : ℕ) : Compact n ≃ Fin (2*genus n) :=
  Fintype.equivFinOfCardEq (card_compact n)

/-- All split eigenvalues are distinct, including at nonprimitive labels. -/
theorem eigen_injective {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    Function.Injective (fun a => ζ ^ index ((enumerate n).symm a).val) :=
  fun _ _ h => (enumerate n).symm.injective (Subtype.ext (Beta.eigen_injective hζ h))

/-- All the retained off-diagonal powers on a single vector are independent. -/
theorem orbit_independent {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    LinearIndependent K (fun i : Fin (2*genus n) =>
      rotate ζ (start n+i.val) (1 : Plane K n)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hz : c = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (eigen_injective hζ)
    intro j
    let r := (enumerate n).symm j
    have hh := congrArg (LinearMap.proj r : Plane K n →ₗ[K] K) hc
    simp only [map_sum,map_smul,map_zero,LinearMap.proj_apply,smul_eq_mul] at hh
    change (∑ i, c i * ((ζ ^ index r.val)^(start n+i.val) * 1)) = 0 at hh
    have hn := (index_bounds r.val).1.trans (index_bounds r.val).2
    apply mul_right_cancel₀
      (pow_ne_zero (start n) (pow_ne_zero (index r.val) (hζ.ne_zero hn.ne')))
    rw [Finset.sum_mul,zero_mul]
    simpa only [Nat.add_comm (start n),pow_add,mul_assoc,mul_one] using hh
  exact fun i => congrFun hz i
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
