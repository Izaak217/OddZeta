module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianAlgebraic
public import OddZeta.V3.CharacterEmbeddings
public import OddZeta.V3.LerchPrimitiveChanges
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common cyclotomic fields for the two endpoints · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open Ordinary

variable {m N : ℕ} [NeZero m] [NeZero N]

/-- The actual cyclotomic field inside the algebraic numbers. -/
def cyclo (N : ℕ) [NeZero N] : IntermediateField ℚ AlgNumbers :=
  IntermediateField.adjoin ℚ {ph (1 : ZMod N)}

/-- The chosen primitive root generates this extension. -/
instance cyclotomic (N : ℕ) [NeZero N] : IsCyclotomicExtension {N} ℚ (cyclo N) :=
  (Character.Kummer.phase_primitive (N := N)).intermediateField_adjoin_isCyclotomicExtension ℚ

/-- Every level is a number field. -/
instance numberField (N : ℕ) [NeZero N] : NumberField (cyclo N) :=
  IsCyclotomicExtension.numberField {N} ℚ (cyclo N)

/-- The global unit rank needed at the common level. -/
theorem cyclo_rank (hn : 2 < N) :
    NumberField.Units.rank (cyclo N) = N.totient / 2 - 1 := by
  rw [NumberField.Units.rank,NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (cyclo N) hn, zero_add,
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two N (cyclo N)]

omit [NeZero m] in
/-- All roots whose orders divide the level belong to the field. -/
theorem root_mem (h : m ∣ N) {x : AlgNumbers} (hx : x ^ m = 1) : x ∈ cyclo N := by
  have he : x ^ N = 1 := by
    obtain ⟨k,hk⟩ := h
    rw [hk,pow_mul,hx,one_pow]
  have hp : IsPrimitiveRoot (ph (1 : ZMod N)) N := Character.Kummer.phase_primitive
  obtain ⟨k,-,hk⟩ := hp.eq_pow_of_pow_eq_one he
  rw [← hk]
  exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) k

/-- Divisibility of levels yields actual inclusion of fields. -/
theorem cyclo_le (h : m ∣ N) : cyclo m ≤ cyclo N := by
  apply IntermediateField.adjoin_le_iff.mpr
  exact Set.singleton_subset_iff.mpr (root_mem h (ph_pow _))

/-- The real algebraic arguments of the logarithmic Fourier transform
lie in the common cyclotomic field. -/
theorem modulus_mem (h : m ∣ N) (a : ZMod m) : Character.Kummer.modulus a ∈ cyclo N := by
  rw [Character.Kummer.modulus_eq]
  exact sub_mem (sub_mem (by norm_num) (root_mem h (ph_pow a))) (root_mem h (ph_pow (-a)))

/-- The odd quadratic Gauss sum lies in a cyclotomic field of level
divisible by its prime. -/
theorem gauss_mem {p : ℕ} [Fact p.Prime] (hp : p ∣ N) : oddGauss p ∈ cyclo N := by
  refine sum_mem fun a _ ↦ mul_mem ?_ (root_mem hp (ph_pow a))
  exact intCast_mem (cyclo N) (quadraticChar (ZMod p) a)

/-- The square root can be chosen inside the same field, including the
imaginary correction for primes congruent to three modulo four. -/
theorem radical_exists {p : ℕ} (hp : p.Prime) (hd : p ∣ N) (h8 : 8 ∣ N) :
    ∃ y : AlgNumbers, y ∈ cyclo N ∧ y ^ 2 = p := by
  by_cases h : p = 2
  · subst p
    exact ⟨y₂,add_mem (root_mem h8 (ph_pow _)) (root_mem h8 (ph_pow _)), by simpa using sq_two⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases he : p % 4 = 3
  · have hi : imaginary ∈ cyclo N := root_mem (dvd_trans (by decide : 4 ∣ 8) h8) (ph_pow _)
    exact ⟨imaginary * oddGauss p,mul_mem hi (gauss_mem hd), by
      rw [mul_pow,imaginary_sq,gauss_square h,ite_eq_left he,neg_mul_neg,one_mul]⟩
  · exact ⟨oddGauss p,gauss_mem hd,by rw [gauss_square h,ite_eq_right he]⟩

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
