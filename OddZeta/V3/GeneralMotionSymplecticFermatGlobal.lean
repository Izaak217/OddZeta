module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatExtend

/-! # The field of complete periods at all levels · v3.0.0

Rational nonpoles and positive rational beta pairs occur at some
level. Finitely many coefficients in the global field have a common
level, including any beta pair whose arguments use different levels.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Fermat

open GammaWeight (Num gamma Nonpole)
open scoped Classical

variable {B : IntermediateField ℚ ℂ} {N M : ℕ} {z : ℂ}

/-- All complete Gamma and Euler beta values at arbitrary rational
arguments allowed by the separate convergence conditions. -/
def allPeriods (B : IntermediateField ℚ ℂ) : IntermediateField B ℂ :=
  IntermediateField.adjoin B {z | ∃ N : ℕ, 2 ≤ N ∧ z ∈ values N}

/-- Inclusion of a level in the field with all denominators. -/
theorem le_global (B : IntermediateField ℚ ℂ) (hn : 2 ≤ N) :
    full B N ≤ allPeriods B := by
  apply IntermediateField.adjoin_le_iff.mpr
  exact fun z hz => IntermediateField.subset_adjoin B _ (show ∃ m : ℕ, 2 ≤ m ∧ z ∈ values m
    from ⟨N,hn,hz⟩)

/-- All algebraic factors are in the global coefficient field. -/
theorem global_alg (B : IntermediateField ℚ ℂ) (hz : z ∈ AlgNumbers) : z ∈ allPeriods B :=
  le_global B (show 2 ≤ 2 from le_rfl)
    (IntermediateField.subset_adjoin B _ (show z ∈ values 2 from .inl hz))

/-- Every rational Gamma nonpole is among the generators. -/
theorem global_gamma (B : IntermediateField ℚ ℂ) {x : ℚ} (hx : Nonpole x) :
    Complex.Gamma (x : ℂ) ∈ allPeriods B := by
  have hn : 2 ≤ 2*x.den := Nat.le_mul_of_pos_right _ x.den_pos
  exact le_global B hn (IntermediateField.subset_adjoin B _
    (show Complex.Gamma (x : ℂ) ∈ values (2*x.den) from
      .inr (.inr (.inl ⟨x,hx,dvd_mul_left _ _,rfl⟩))))

/-- Every complete beta value at positive rational parameters is a generator. -/
theorem global_beta (B : IntermediateField ℚ ℂ) {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    Complex.betaIntegral (x : ℂ) (y : ℂ) ∈ allPeriods B := by
  have hn : 2 ≤ 2*(x.den*y.den) := Nat.le_mul_of_pos_right _ (Nat.mul_pos x.den_pos y.den_pos)
  exact le_global B hn (IntermediateField.subset_adjoin B _
    (show Complex.betaIntegral (x : ℂ) (y : ℂ) ∈ values (2*(x.den*y.den)) from
      .inr (.inr (.inr ⟨x,y,hx,hy,(dvd_mul_right _ _).trans (dvd_mul_left _ _),
        (dvd_mul_left _ _).trans (dvd_mul_left _ _),rfl⟩))))

/-- Divisibility of levels induces inclusion, including the explicit
numerator generators whose labels change under inflation. -/
theorem full_mono (B : IntermediateField ℚ ℂ) (hn : 2 ≤ N) (hm : 2 ≤ M) (h : N ∣ M) :
    full B N ≤ full B M := by
  let : NeZero N := ⟨by omega⟩
  let : NeZero M := ⟨by omega⟩
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  apply IntermediateField.subset_adjoin
  rcases hz with a | ⟨i,rfl⟩ | ⟨x,hx,hd,rfl⟩ | ⟨x,y,hx,hy,hd,he,rfl⟩
  · exact .inl a
  · exact .inr (.inl ⟨GammaWeight.inflate h i,(GammaWeight.inflate_gamma h i).symm⟩)
  · exact .inr (.inr (.inl ⟨x,hx,hd.trans h,rfl⟩))
  · exact .inr (.inr (.inr ⟨x,y,hx,hy,hd.trans h,he.trans h,rfl⟩))

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
