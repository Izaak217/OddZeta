module

import Batteries.Tactic.Lint
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

/-! # Rotations on an odd beta curve · v3.0.0

The labels are all nonzero residues, represented by their predecessor
in `Fin (q-1)`. Splitting the compact action into rotation eigenspaces
leaves a single coordinate for every such label, including the
imprimitive ones. The orbit of the all-ones vector under precisely the
nonidentity rotations is a basis by the Vandermonde determinant.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

/-- Label `a` denotes the residue `a.val + 1`. -/
abbrev Slot (q : ℕ) := Fin (q - 1)

/-- Split compact coordinates at one level. -/
abbrev Plane (K : Type) (q : ℕ) := Slot q → K

variable {K : Type} [Field K] {q : ℕ}

/-- The nonzero residue of a label. -/
def index (a : Slot q) : ℕ := a.val + 1

/-- Its range is from 1 through `q-1`. -/
theorem index_bounds (a : Slot q) : 0 < index a ∧ index a < q := by
  unfold index
  omega

/-- Labels for inverse rotations. -/
def opposite (a : Slot q) : Slot q := ⟨q - 2 - a.val, by omega⟩

/-- Opposite labels have exponents summing to the level. -/
theorem index_opposite (a : Slot q) : index (opposite a) + index a = q := by
  unfold opposite index
  simp only
  omega

/-- The k-fold rotation in split coordinates. -/
def rotate (ζ : K) (k : ℕ) : Module.End K (Plane K q) where
  toFun x a := (ζ ^ index a)^k * x a
  map_add' x y := by funext a; exact mul_add _ _ _
  map_smul' b x := by funext a; exact mul_left_comm _ _ _

/-- Composition of powers of the rotation. -/
theorem rotate_add (ζ : K) (m n : ℕ) (x : Plane K q) :
    rotate ζ m (rotate ζ n x) = rotate ζ (m+n) x := by
  funext a
  simp [rotate, pow_add, mul_assoc]

/-- A full turn is the identity. -/
theorem rotate_full {ζ : K} (hζ : IsPrimitiveRoot ζ q) (x : Plane K q) :
    rotate ζ q x = x := by
  funext a
  change (ζ ^ index a)^q * x a = x a
  rw [← pow_mul, mul_comm (index a), pow_mul, hζ.pow_eq_one, one_pow, one_mul]

/-- The nontrivial split eigenvalues are distinct at every level. -/
theorem eigen_injective {ζ : K} (hζ : IsPrimitiveRoot ζ q) :
    Function.Injective (fun a : Slot q => ζ ^ index a) := by
  intro a b h
  have he := hζ.pow_inj (index_bounds a).2 (index_bounds b).2 h
  exact Fin.ext (Nat.add_right_cancel he)

/-- The nonidentity rotations on the all-ones vector are independent. -/
theorem orbit_independent {ζ : K} (hζ : IsPrimitiveRoot ζ q) :
    LinearIndependent K (fun a : Slot q => rotate ζ (index a) (1 : Plane K q)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hz : c = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (eigen_injective hζ)
    intro j
    have hh := congrArg (LinearMap.proj j : Plane K q →ₗ[K] K) hc
    simp only [map_sum, map_smul, map_zero, LinearMap.proj_apply, smul_eq_mul] at hh
    change (∑ i, c i * ((ζ ^ index j)^(i.val+1) * 1)) = 0 at hh
    have hq := (index_bounds j).1.trans (index_bounds j).2
    apply mul_right_cancel₀ (pow_ne_zero (index j) (hζ.ne_zero hq.ne'))
    rw [Finset.sum_mul, zero_mul]
    simpa only [pow_succ, mul_assoc, mul_one] using hh
  exact fun i => congrFun hz i

/-- The nonidentity rotations themselves are linearly independent operators. -/
theorem powers_independent {ζ : K} (hζ : IsPrimitiveRoot ζ q) :
    LinearIndependent K (fun a : Slot q => (rotate ζ (index a) : Module.End K (Plane K q))) := by
  let E : Module.End K (Plane K q) →ₗ[K] Plane K q :=
    { toFun := fun A => A 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp E (orbit_independent hζ)

/-- Marked symplectic data, including invariance under the single rotation. -/
structure Polarization (K : Type) [Field K] (q : ℕ) where
  /-- The marked rotation eigenvalue. -/
  ζ : K
  /-- All nontrivial eigenvalues are present once. -/
  primitive : IsPrimitiveRoot ζ q
  /-- The alternating pairing in eigen-coordinates. -/
  ψ : Plane K q →ₗ[K] Plane K q →ₗ[K] K
  /-- The pairing is skew-symmetric. -/
  skew : ∀ x y, ψ x y = -ψ y x
  /-- The pairing has zero right kernel. -/
  perfect : ∀ y, (∀ x, ψ x y = 0) → y = 0
  /-- The marked rotation is an isometry. -/
  invariant : ∀ x y, ψ (rotate ζ 1 x) (rotate ζ 1 y) = ψ x y

namespace Polarization

variable (P : Polarization K q)

/-- Every rotation power preserves the marked pairing. -/
theorem invariant_pow (k : ℕ) (x y : Plane K q) :
    P.ψ (rotate P.ζ k x) (rotate P.ζ k y) = P.ψ x y := by
  induction k with
  | zero =>
    have he (v : Plane K q) : rotate P.ζ 0 v = v := by funext a; simp [rotate]
    rw [he, he]
  | succ k ih => rw [Nat.add_comm k 1, ← rotate_add, ← rotate_add, P.invariant, ih]

/-- The adjoint of a rotation is its inverse. -/
theorem adjoint (a : Slot q) (x y : Plane K q) :
    P.ψ (rotate P.ζ (index a) x) y = P.ψ x (rotate P.ζ (index (opposite a)) y) := by
  rw [← P.invariant_pow (index (opposite a)) (rotate P.ζ (index a) x) y,
    rotate_add, index_opposite, rotate_full P.primitive]

/-- Pair against all rotations of the chosen cyclic vector. -/
def read : Module.End K (Plane K q) :=
  LinearMap.pi fun a => P.ψ (rotate P.ζ (index a) 1)

/-- These pairings can realize an arbitrary tuple of values on the rotations. -/
theorem read_surjective : Function.Surjective P.read := by
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro y hy
  change y = 0
  apply P.perfect
  intro x
  have hs := (orbit_independent P.primitive).span_eq_top_of_card_eq_finrank'
    (by simp [Plane])
  have hx : x ∈ Submodule.span K (Set.range fun a : Slot q =>
      rotate P.ζ (index a) (1 : Plane K q)) := by rw [hs]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a,rfl⟩ := h
    exact congrFun (LinearMap.mem_ker.mp hy) a
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x z _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]

end Polarization

end OddZeta.V3.Beta

#lint+ docBlameThm
