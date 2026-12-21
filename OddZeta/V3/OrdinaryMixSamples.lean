module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixCharacterField
public import OddZeta.V3.OrdinaryMixSlopes
public import OddZeta.V3.LerchCanonicalDirect
public import OddZeta.V3.CharacterConstants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixSamples · v3.0.0

The actual character, Lerch and logarithm entries used by the sample lists.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Examples

/-- The binary grid for s = 7. -/
def two : Coordinate := .inl (⟨2,Nat.prime_two⟩,⟨4,by decide⟩)

/-- The ternary grid for s = 7. -/
def three : Coordinate := .inl (⟨3,Nat.prime_three⟩,⟨4,by decide⟩)

/-- Exact leading coefficient of the binary grid. -/
theorem alpha_two : (alpha two:ℂ) = 128/225 * (Real.log 2:ℂ)^4 := by
  rw [two]
  erw [alpha_grid]
  norm_num [Nat.factorial]
  ring

/-- Exact leading coefficient of the ternary grid. -/
theorem alpha_three :
    (alpha three:ℂ) = 72/65 * ((Real.log 3:ℂ) - Real.log 2)^4 := by
  rw [three]
  erw [alpha_grid]
  norm_num [Nat.factorial]
  rw [Real.log_div (by norm_num) (by norm_num)]
  norm_num
  ring

/-- The indexing set of the primitive comparison. -/
abbrev Old := Option (Nat.Primes ⊕ Character.Index)

/-- The old coordinate at log 2. -/
def logTwo : Old := some (.inl ⟨2,Nat.prime_two⟩)

/-- The old coordinate at log 3. -/
def logThree : Old := some (.inl ⟨3,Nat.prime_three⟩)

/-- The old coordinate at odd zeta of weight seven. -/
def zetaSeven : Old := some (.inr (Character.zetaIndex 2))

/-- The old coordinate at the even beta value of weight two. -/
def betaTwo : Old := some (.inr (Character.betaIndex 0))

/-- Evaluation at log 2. -/
theorem logTwo_value : Character.values logTwo = (Real.log 2:ℂ) := by
  simp [logTwo,Character.values,Character.primeLog]

/-- Evaluation at log 3. -/
theorem logThree_value : Character.values logThree = (Real.log 3:ℂ) := by
  simp [logThree,Character.values,Character.primeLog]

/-- Evaluation of the zeta coordinate. -/
theorem seven_value : Character.values zetaSeven = (zetaReal 7:ℂ) := by
  rw [zetaSeven,Character.values,Character.zetaIndex_value,zetaReal_eq (by decide)]

/-- Evaluation of the Catalan coordinate. -/
theorem beta_value : Character.values betaTwo = (Character.catalan:ℂ) :=
  Character.betaIndex_value 0

/-- Every old coordinate is a curve period. -/
theorem old_mem (i : Old) : Character.values i ∈ curvePeriodField := by
  rcases i with _|(p|j)
  · exact PeriodField.pi_mem
  · exact log_mem p.property.pos
  · exact PeriodField.character_mem j

/-- All ordinary Lerch series at real arguments are real. -/
theorem phi_real (t a : ℝ) (k : ℕ) :
    ((Lerch.phi t k a).re:ℂ) = Lerch.phi t k a := by
  have he : starRingEnd ℂ (Lerch.phi t k a) = Lerch.phi t k a := by
    simp only [Lerch.phi,Complex.conj_tsum,map_div₀,map_pow,map_add,map_natCast,
      Complex.conj_ofReal]
  have h := Complex.add_conj (Lerch.phi t k a)
  rw [he,Complex.ofReal_mul,Complex.ofReal_ofNat] at h
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [← h,two_mul]

/-- The full real slope at the shift one third. -/
def phiSeven : ℝ := (Lerch.phi (1/2) 7 (1/3)).re

/-- The full real polylogarithm slope. -/
def liThree : ℝ := (Lerch.li (1/3) 3).re

/-- The shift one third meets the ordinary retained rule. -/
def phiSlot : Lerch.Kept :=
  ⟨⟨⟨2,7,1/3,1,1,Nat.prime_two,by decide,by norm_num,by norm_num,
    by decide,DirichletCharacter.isPrimitive_one_level_one⟩,rfl⟩,Or.inl (by norm_num)⟩

/-- The endpoint at p = 3 and weight three is retained as well. -/
def liSlot : Lerch.Kept :=
  ⟨⟨⟨3,3,1,1,1,Nat.prime_three,by decide,by norm_num,by norm_num,
    by decide,DirichletCharacter.isPrimitive_one_level_one⟩,rfl⟩,
    Or.inr (Or.inr ⟨rfl,Or.inl (by decide)⟩)⟩

/-- The retained interior coordinate is exactly the real slope. -/
theorem phi_value : (phiSeven:ℂ) = Lerch.keptValue phiSlot := by
  change _ = Lerch.dirichlet (1 : DirichletCharacter ℂ 1) 2 7 ((1/3:ℚ):ℝ)
  rw [Lerch.dirichlet_one,phiSeven]
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Nat.cast_ofNat,one_div,
    Complex.ofReal_inv,Rat.cast_inv]
    using phi_real (1/2) (1/3) 7

/-- The polylogarithm differs from the conductor-one coordinate by 1/3. -/
theorem li_value : (liThree:ℂ) = 1/3 * Lerch.keptValue liSlot := by
  change _ = 1/3 * Lerch.dirichlet (1 : DirichletCharacter ℂ 1) 3 3 ((1:ℚ):ℝ)
  rw [Lerch.dirichlet_one,liThree,Lerch.li_eq_mul_phi]
  have h := phi_real (1/3) 1 3
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at h
  conv_lhs => rw [← h]
  rw [← Complex.ofReal_ofNat (n := 3),← Complex.ofReal_one,← Complex.ofReal_div,
    ← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_mul]
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,h]
  norm_num [one_div]

end Examples

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
