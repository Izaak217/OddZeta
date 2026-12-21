module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsPrimes
public import OddZeta.V3.BetaEndsUnramified
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsValuation · v3.0.0

An odd valuation of the final factor, unchanged in the cyclotomic
coefficient field, excludes every nonempty square-class relation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


open WithZero Finset

/-- Rational radicand of the positive endpoint at 1/l, interpreted in
the coefficient field appropriate to the chosen divisor. -/
def rad (K : Type*) [Field K] (q l : ℕ) : K := ((l:K)^q - 1)/(l:K)^q

variable {K : Type*} [Field K] {Q D : A → ℕ}

/-- Every level in a spaced list is positive. -/
theorem Spaced.pos (H : Spaced Q D) (i : A) : 0 < Q i := by
  obtain ⟨k,hk⟩ := H.odd i
  omega

/-- The fresh denominator produces an odd valuation. We use multiplicative
valuation notation, so exponent q corresponds to additive order −q. -/
theorem val_fresh (v : Valuation K ℤᵐ⁰) (hp : v p = exp (-1:ℤ)) (hq : 0 < q) :
    v (rad K q p) = exp (q:ℤ) := by
  have hv : v ((p:K)^q) = exp (-(q:ℤ)) := by
    rw [map_pow,hp,← exp_nsmul,Int.nsmul_eq_mul,mul_neg_one]
  have hlt : v ((p:K)^q) < v 1 := by
    rw [hv,map_one,← exp_zero,exp_lt_exp]
    omega
  rw [rad,map_div₀,v.map_sub_eq_of_lt_right hlt,map_one,hv,one_div,← exp_neg,neg_neg]

/-- Both numerator and denominator of any preceding term are units. -/
theorem val_earlier (v : Valuation K ℤᵐ⁰) (hp : ∀ n : ℕ, ¬p ∣ n → v n = 1)
    (hl : 1 < l) (hq : 0 < q) (hg : l^q < p) : v (rad K q l) = 1 := by
  have hn : 1 < l^q := one_lt_pow₀ hl hq.ne'
  have h₁ := hp (l^q-1) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have h₂ := hp (l^q) (Nat.not_dvd_of_pos_of_lt (by omega) hg)
  rw [Nat.cast_sub hn.le,Nat.cast_one,Nat.cast_pow] at h₁
  rw [Nat.cast_pow] at h₂
  rw [rad,map_div₀,h₁,h₂,div_one]

/-- The displayed odd exponent cannot be the valuation of a square. -/
theorem nonsquare_of_val (v : Valuation K ℤᵐ⁰) (ho : Odd q) {x : K}
    (hx : v x = exp (q:ℤ)) : ¬ IsSquare x := by
  rintro ⟨y,rfl⟩
  have h := congrArg WithZero.log hx
  rw [← sq,map_pow,WithZero.log_pow,WithZero.log_exp,Int.nsmul_eq_mul] at h
  obtain ⟨k,hk⟩ := ho
  omega

/-- Independence of the rational square classes after adjoining precisely
the roots of unity needed for the operators at level d. -/
theorem Spaced.nonsquare (H : Spaced Q D) (K : Type*) [Field K] [NumberField K]
    [NeZero d] [IsCyclotomicExtension {d} ℚ K] (hd : ∀ i, d ∣ Q i)
    {S : Finset A} (hs : S.Nonempty) :
    ¬ IsSquare (∏ i ∈ S, rad K (Q i) (D i)) := by
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image D hs
  have hdp := Nat.le_of_dvd (H.pos i) (hd i)
  have hl := H.large i
  obtain ⟨v,hv,hu⟩ := unramified K (H.prime i)
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos d) (by omega))
  apply nonsquare_of_val v (H.odd i)
  rw [map_prod,prod_eq_single_of_mem i hi]
  · exact val_fresh v hv (H.pos i)
  intro j hj hn
  exact val_earlier v hu (H.prime j).one_lt (H.pos j)
    (H.gap j i (lt_of_le_of_ne (hmax j hj) (H.inj.ne hn)))


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
