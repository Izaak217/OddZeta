module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterTower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Common embeddings and the exact logarithmic markings · v3.0.0

The same automorphism realizes any given unit at all dividing conductors.
The arguments are inverse prime squares and the complementary root-of-unity
squared moduli. The latter belong to a real subfield, whereas their ambient
field and the Galois group acting on all radicals can be complex.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Kummer

open Polynomial

variable {f N : ℕ} [NeZero f] [NeZero N]

/-- The complex phase viewed in the algebraic closure of the rationals. -/
def phase (a : ZMod f) : AlgNumbers := ⟨ZMod.stdAddChar a, phase_mem a⟩

/-- Multiplication of an angle by an integer is exponentiation of its phase. -/
theorem phase_pow (a : ZMod f) (n : ℕ) : phase a ^ n = phase (a * (n : ZMod f)) := by
  apply Subtype.ext
  change ZMod.stdAddChar a ^ n = ZMod.stdAddChar (a * (n : ZMod f))
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]

/-- All phases at conductor f are f-th roots of unity. -/
theorem phase_order (a : ZMod f) : phase a ^ f = 1 := by
  rw [phase_pow, ZMod.natCast_self, mul_zero]
  exact Subtype.ext (AddChar.map_zero_eq_one _)

/-- The phase of 1 is primitive. -/
theorem phase_primitive : IsPrimitiveRoot (phase (1 : ZMod N)) N := by
  refine ⟨phase_order _, fun n hn => ?_⟩
  rw [phase_pow, one_mul] at hn
  apply (ZMod.natCast_eq_zero_iff n N).mp
  by_contra h
  exact phase_ne h (congrArg Subtype.val hn)

/-- A common cyclotomic automorphism realizing a given residue class. -/
theorem exists_embedding (b : (ZMod N)ˣ) :
    ∃ g : Gamma, ∀ z : AlgNumbers, z ^ N = 1 → g z = z ^ b.val.val := by
  let : IsAlgClosed AlgNumbers := IsAlgClosure.isAlgClosed ℚ
  let z := phase (1 : ZMod N)
  have hz : IsPrimitiveRoot z N := phase_primitive
  have hc : b.val.val.Coprime N := (ZMod.isUnit_iff_coprime _ _).mp
    (by rw [ZMod.natCast_zmod_val]; exact b.isUnit)
  have he : IsConjRoot ℚ z (z ^ b.val.val) := by
    have hi := cyclotomic.irreducible_rat (NeZero.pos N)
    exact (hz.minpoly_eq_cyclotomic_of_irreducible hi).symm.trans
      ((hz.pow_of_coprime _ hc).minpoly_eq_cyclotomic_of_irreducible hi)
  obtain ⟨g, hg⟩ := he.symm.exists_algEquiv
  refine ⟨g, fun t ht => ?_⟩
  obtain ⟨k, _, hk⟩ := hz.eq_pow_of_pow_eq_one ht
  rw [← hk, map_pow, hg, ← pow_mul, mul_comm, pow_mul]

/-- A simultaneous choice for the embedding rows. -/
def embedding (b : (ZMod N)ˣ) : Gamma := Classical.choose (exists_embedding b)

/-- At each dividing conductor it acts by the correct reduction of the unit. -/
theorem embedding_phase (h : f ∣ N) (b : (ZMod N)ˣ) (a : ZMod f) :
    embedding b (phase a) = phase (a * (ZMod.unitsMap h b).val) := by
  have hr : phase a ^ N = 1 := by
    obtain ⟨k, hk⟩ := h
    rw [hk, pow_mul, phase_order, one_pow]
  have hval : (ZMod.unitsMap h b).val = (b.val.val : ZMod f) := by
    change ZMod.castHom h (ZMod f) b.val = _
    rw [← map_natCast (ZMod.castHom h (ZMod f)), ZMod.natCast_zmod_val]
  rw [embedding, Classical.choose_spec (exists_embedding b) _ hr, hval, phase_pow]

/-- Algebraic squared modulus of the complementary argument. -/
def modulus (a : ZMod f) : AlgNumbers := ⟨(square a : ℂ), square_mem a⟩

/-- Cyclotomic description with no complex conjugation of the embedding. -/
theorem modulus_eq (a : ZMod f) : modulus a = 2 - phase a - phase (-a) := by
  apply (algebraMap AlgNumbers ℂ).injective
  rw [map_sub, map_sub, map_ofNat]
  exact square_eq a

/-- The squared-modulus marking is transported exactly. -/
theorem embedding_modulus (h : f ∣ N) (b : (ZMod N)ˣ) (a : ZMod f) :
    embedding b (modulus a) = modulus (a * (ZMod.unitsMap h b).val) := by
  rw [modulus_eq, map_sub, map_sub, map_ofNat, embedding_phase h, embedding_phase h,
    neg_mul, ← modulus_eq]

variable {p : Finset Nat.Primes} {s : Finset Index}

/-- The single convention for all logarithmic columns. -/
def argument (c : Grade p s 1) : AlgNumbers :=
  match c.val with
  | .inl q => ((q.val.val : AlgNumbers) ^ 2)⁻¹
  | .inr ⟨_, a⟩ => modulus a.val

/-- No pole occurs in the chosen arguments. -/
theorem argument_ne (c : Grade p s 1) : argument c ≠ 0 := by
  rcases c with ⟨q | ⟨i, a⟩, hc⟩
  · exact inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr q.val.property.ne_zero))
  · have : Nontrivial (ZMod i.val.f) := ZMod.nontrivial_iff.mpr (i.val.level_ne_one hc)
    intro h
    exact Complex.ofReal_ne_zero.mpr (square_pos a.isUnit.ne_zero).ne' (congrArg Subtype.val h)

/-- Every embedding recovers twice the normalized logarithmic reading,
for primes and for all nonzero angles at weight one. -/
theorem argument_marking (c : Grade p s 1) (b : (ZMod (level s))ˣ) :
    -(Real.log ‖(embedding b (argument c) : ℂ)‖ : ℂ) = 2 * regulator p s c.val b := by
  rcases c with ⟨q | ⟨i, a⟩, hc⟩
  · change -(Real.log ‖algebraMap AlgNumbers ℂ (embedding b ((q.val.val : AlgNumbers) ^ 2)⁻¹)‖ : ℂ) =
      2 * (Real.log q.val.val : ℂ)
    rw [map_inv₀, map_pow, map_natCast, map_inv₀, map_pow, map_natCast, norm_inv,
      norm_pow, Complex.norm_natCast, Real.log_inv, Real.log_pow]
    push_cast
    ring
  · have hj : i.val.j = 1 := hc
    have : Nontrivial (ZMod i.val.f) := ZMod.nontrivial_iff.mpr (i.val.level_ne_one hj)
    let u := a.val * (ZMod.unitsMap (divides i) b).val
    have hu : 0 < square u := square_pos (a.isUnit.mul (ZMod.unitsMap (divides i) b).isUnit).ne_zero
    change -(Real.log ‖(embedding b (modulus a.val) : ℂ)‖ : ℂ) = 2 * detector i.val u
    rw [embedding_modulus (divides i), detector, ite_eq_left hj]
    change -(Real.log ‖(square u : ℂ)‖ : ℂ) = _
    rw [Complex.norm_of_nonneg hu.le]
    ring

/-- The geometric source only has to contain the marked arguments. The
whole first-weight comparison then follows from the Kummer tower. -/
def markedSource {H : Subgroup Gamma} {B : Type} [AddCommGroup B] [Module.Finite ℤ B]
    (S : Source H B) (x : Grade p s 1 → B) (hx : ∀ i, S.val (x i) = argument i) :
    IntegralSource H 1 (fun i => S.entry (x i)) (fun i => regulator p s i.val) :=
  S.integral x embedding (by
    intro i b
    change -(Real.log ‖(embedding b (S.val (x i)) : ℂ)‖ : ℂ) = _
    rw [hx]
    exact argument_marking i b)

end OddZeta.V3.Character.Kummer

#lint+ docBlameThm

