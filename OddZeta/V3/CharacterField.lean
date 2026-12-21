module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterHalfTurn
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.FieldTheory.Galois.Infinite

/-! # The actual common cyclotomic field · v3.0.0

The finite test is performed on the group fixing the primitive phase at
the common level. The field is totally complex and contains the first
weight arguments and every higher-weight phase.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open IntermediateField Kummer

variable {s : Finset Index} {p : Finset Nat.Primes}

/-- The common field with its distinguished embedding in the algebraic closure. -/
def cyclotomic (s : Finset Index) : IntermediateField ℚ AlgNumbers :=
  IntermediateField.adjoin ℚ {phase (1 : ZMod (level s))}

/-- Its designated generator is a primitive root. -/
instance (s : Finset Index) : IsCyclotomicExtension {level s} ℚ (cyclotomic s) :=
  IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension ℚ phase_primitive

/-- The common field is a number field. -/
instance (s : Finset Index) : NumberField (cyclotomic s) :=
  IsCyclotomicExtension.numberField {level s} ℚ (cyclotomic s)

/-- The factor four in the common level excludes any real place. -/
theorem totally_complex (s : Finset Index) : NumberField.IsTotallyComplex (cyclotomic s) := by
  have h : 4 ≤ level s := Nat.le_of_dvd (level_pos s) (dvd_mul_right 4 _)
  exact IsCyclotomicExtension.Rat.isTotallyComplex (cyclotomic s)
    (n := level s) (by omega)

/-- The subgroup of the absolute Galois group fixing the comparison field. -/
def group (s : Finset Index) : Subgroup Gamma := (cyclotomic s).fixingSubgroup

/-- Its fixed field is exactly the chosen number field. -/
theorem fixed_group (s : Finset Index) : fixedField (group s) = cyclotomic s :=
  InfiniteGalois.fixedField_fixingSubgroup _

/-- The arithmetic group has finite index, as required for the Tate parameter. -/
theorem group_finite (s : Finset Index) : (group s).index ≠ 0 := by
  rw [group, ← finrank_eq_fixingSubgroup_index]
  exact Module.finrank_pos.ne'

/-- Every root of unity of order dividing the comparison level is fixed. -/
theorem fixes_phase {f : ℕ} [NeZero f] (h : f ∣ level s) (a : ZMod f) (g : group s) :
    g.val (phase a) = phase a := by
  let z := phase (1 : ZMod (level s))
  have hg : g.val z = z := (mem_fixingSubgroup_iff (cyclotomic s) _).mp g.property z
    (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hpow : phase a ^ level s = 1 := by
    obtain ⟨m, hm⟩ := h
    rw [hm, pow_mul, phase_order, one_pow]
  obtain ⟨k, _, hk⟩ := (phase_primitive (N := level s)).eq_pow_of_pow_eq_one hpow
  rw [← hk, map_pow, hg]

/-- The actual nontrivial phase chosen for each higher weight belongs to
the same common field. -/
theorem fixes_point {w : ℕ} (i : Grade p s w) (g : group s) :
    g.val (phase (Cube.point i).a) = phase (Cube.point i).a :=
  fixes_phase (Cube.point i).dvd _ g

/-- All the logarithmic arguments are fixed, too. -/
theorem fixes_arguments (p : Finset Nat.Primes) (s : Finset Index) :
    Fixes p s (group s) := by
  rintro ⟨q | ⟨i, a⟩, _⟩ g
  · simp only [argument, map_inv₀, map_pow, map_natCast]
  · change g.val (modulus a.val) = modulus a.val
    rw [modulus_eq, map_sub, map_sub, map_ofNat, fixes_phase (divides i),
      fixes_phase (divides i)]

/-- The elementary package at the explicit field, with only the
geometric presentation rules as input. -/
theorem elementary {R : RowTheory (group s) ℚ_[2]}
    (t : R.presented Bool (fun g => pairRow (tate g.val)) (pairRow tau))
    (path : PathRule R) (scale : ScaleRule R) : Elementary p s (group s) R where
  finite := group_finite s
  fixes := fixes_arguments p s
  tateRow := t
  path := path
  scale := scale

end OddZeta.V3.Character

#lint+ docBlameThm

