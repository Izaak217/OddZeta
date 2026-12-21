module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterEmbeddings
public import OddZeta.V3.CharacterSaturation
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Positivity

/-! # The first-weight source constructed in the fixed number field · v3.0.0

For every finite-index group fixing the marked arguments, use their
saturation inside the multiplicative group of its fixed field. The
finite index controls the degree without a normality assumption.
The resulting source supplies all the integral comparison data.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Kummer

open IntermediateField

variable {H : Subgroup Gamma} {I : Type}

/-- The fixed field of any finite-index subgroup is a number field. -/
theorem fixed_number_field (hf : H.index ≠ 0) : NumberField (fixedField H) := by
  have : H.FiniteIndex := ⟨hf⟩
  have hle : H ≤ (fixedField H).fixingSubgroup :=
    (le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl
  have hn : (fixedField H).fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_le hle
  have hdim : FiniteDimensional ℚ (fixedField H) := by
    apply Module.finite_of_finrank_pos
    rw [finrank_eq_fixingSubgroup_index]
    exact hn.index_ne_zero.bot_lt
  exact NumberField.of_module_finite ℚ (fixedField H)

/-- Units in the fixed field, written additively. -/
abbrev FixedUnits (H : Subgroup Gamma) := Additive (fixedField H)ˣ

/-- The underlying algebraic number. -/
def fixedVal (x : FixedUnits H) : AlgNumbers := x.toMul.val.val

/-- Every fixed unit comes from a nonzero element. -/
theorem fixedVal_ne (x : FixedUnits H) : fixedVal x ≠ 0 :=
  fun h => x.toMul.ne_zero (Subtype.ext h)

/-- Equality in the chosen embedding is faithful. -/
theorem fixedVal_injective : Function.Injective (fixedVal (H := H)) :=
  fun _ _ h => Additive.toMul.injective (Units.ext (Subtype.ext h))

/-- Passing to the underlying element intertwines powers. -/
theorem fixedVal_multiple (x : FixedUnits H) (n : ℕ) :
    fixedVal (n • x) = fixedVal x ^ n := by
  rw [fixedVal, toMul_nsmul, Units.val_pow_eq_pow_val]
  rfl

/-- Regard any fixed nonzero element as a unit of the fixed field. -/
def fixedUnit (x : AlgNumbers) (hx : x ≠ 0) (hf : ∀ g : H, g.val x = x) : FixedUnits H :=
  let y : fixedField H := ⟨x, (mem_fixedField_iff H x).mpr (fun g hg => hf ⟨g, hg⟩)⟩
  Additive.ofMul (Units.mk0 y (fun e => hx (congrArg Subtype.val e)))

/-- The saturation inside the correct fixed field gives the dyadic root condition. -/
def fixedSource (v : I → FixedUnits H) : Source H (saturation v) where
  val x := fixedVal x.val
  zero := rfl
  add _ _ := rfl
  inj := fun _ _ h => Subtype.ext (fixedVal_injective h)
  fixed x g := (mem_fixedField_iff H _).mp x.val.toMul.val.property g.val g.property
  closed := by
    intro a _ x r hr hg
    have hn : r ≠ 0 := by
      intro h
      rw [h, zero_pow (by positivity : 2 ^ a ≠ 0)] at hr
      exact fixedVal_ne x.val hr.symm
    let y : FixedUnits H := fixedUnit r hn hg
    have he : (2 ^ a : ℕ) • y = x.val := by
      apply fixedVal_injective
      rw [fixedVal_multiple]
      exact hr
    exact ⟨⟨y, saturated (by positivity : 0 < 2 ^ a) (he.symm ▸ x.property)⟩, rfl⟩

variable {p : Finset Nat.Primes} {s : Finset Index}

/-- The field of definition contains the finitely many marked arguments. -/
def Fixes (p : Finset Nat.Primes) (s : Finset Index) (H : Subgroup Gamma) : Prop :=
  ∀ (i : Grade p s 1) (g : H), g.val (argument i) = argument i

/-- A finite field of definition always exists for the first weight. -/
theorem exists_fixes (p : Finset Nat.Primes) (s : Finset Index) :
    ∃ H : Subgroup Gamma, H.index ≠ 0 ∧ Fixes p s H := by
  let A := Set.range (argument (p := p) (s := s))
  let K := IntermediateField.adjoin ℚ A
  have hK : FiniteDimensional ℚ K :=
    finiteDimensional_adjoin (S := A) (fun z _ => Algebra.IsIntegral.isIntegral z)
  refine ⟨K.fixingSubgroup, ?_, fun i g => ?_⟩
  · rw [← finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  · exact (mem_fixingSubgroup_iff K _).mp g.property (argument i)
      (IntermediateField.subset_adjoin ℚ A (Set.mem_range_self i))

/-- The list in the multiplicative group of the fixed field. -/
def generators (h : Fixes p s H) (i : Grade p s 1) : FixedUnits H :=
  fixedUnit (argument i) (argument_ne i) (h i)

/-- The given logarithmic column inside the saturated source. -/
def marked (h : Fixes p s H) (i : Grade p s 1) : saturation (generators h) :=
  ⟨generators h i, generator_mem _ i⟩

/-- The actual cohomological entry from the canonical radical path. -/
def canonical (h : Fixes p s H) (i : Grade p s 1) : H → ℚ_[2] :=
  (fixedSource (generators h)).entry (marked h i)

/-- These entries satisfy the correct group law on H. -/
theorem canonical_mem (h : Fixes p s H) (i : Grade p s 1) : canonical h i ∈ entries H 1 :=
  (fixedSource (generators h)).entry_mem (marked h i)

/-- The weight-one comparison is automatic for these entries. No
hypothesis on the rank or on finite cohomology is required. -/
def first (hf : H.index ≠ 0) (h : Fixes p s H) :
    IntegralSource H 1 (canonical h) (fun i => regulator p s i.val) :=
  letI : NumberField (fixedField H) := fixed_number_field hf
  letI : Module.Finite ℤ (saturation (generators h)) := finite_saturation _
  markedSource (fixedSource (generators h)) (marked h) (fun _ => rfl)

/-- The canonical entries literally restrict when the field is enlarged.
Both saturated source groups and their torsion are allowed to change. -/
theorem canonical_restrict {J : Subgroup Gamma} (le : J ≤ H)
    (h : Fixes p s H) (k : Fixes p s J) (i : Grade p s 1) (g : J) :
    canonical h i (Subgroup.inclusion le g) = canonical k i g := by
  have he : (fixedSource (generators h)).val (marked h i) =
      (fixedSource (generators k)).val (marked k i) := rfl
  rw [canonical, canonical, Source.entry, Source.entry,
    Source.kappa_restrict _ le _ he, Subgroup.coe_inclusion]

end OddZeta.V3.Character.Kummer

#lint+ docBlameThm

