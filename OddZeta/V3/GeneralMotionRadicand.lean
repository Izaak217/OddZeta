module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionUnramified
public import OddZeta.V3.GeneralMotionProgression
public import OddZeta.V3.BetaEndsValuation

/-! # Nonsquare radicands over a prescribed number field · v3.0.0

The new ordinate is ramified at a prime of the current ground
field above r. In particular the sign can be changed when q is even,
independently of all the data already defined over that field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Selection


open Beta.Ends (rad)
open WithZero

variable {K : Type} [Field K] {q r l : ℕ}

/-- The rational radicand has additive valuation one with the given normalization. -/
theorem rad_valuation (v : Valuation K ℤᵐ⁰) (hv : v r = exp (-1 : ℤ))
    (unit : ∀ n : ℕ, ¬r ∣ n → v n = 1) (hr : r.Prime) (hq : ¬ r ∣ q)
    {d : ℕ} (hl : l = 1+r+r^2*d) :
    v (rad K q l) = exp (-1 : ℤ) := by
  obtain ⟨hu,w,hw,hn⟩ := exact_factor hr hl hq
  have he : (l : K)^q - 1 = (r : K) * (w : K) := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    rw [← Nat.cast_pow,hw,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  rw [rad,map_div₀,he,map_mul,hv,unit w hn,map_pow,unit l hu,one_pow,mul_one,div_one]

/-- The value minus one in the multiplicative convention is not twice an integer. -/
theorem nonsquare (v : Valuation K ℤᵐ⁰) {x : K} (hx : v x = exp (-1 : ℤ)) :
    ¬ IsSquare x := by
  rintro ⟨y,rfl⟩
  have h := congrArg WithZero.log hx
  rw [← sq,map_pow,WithZero.log_pow,WithZero.log_exp,Int.nsmul_eq_mul] at h
  omega

/-- The nonsquare condition holds for arbitrarily large prime denominators. -/
theorem prime_nonsquare (K : Type) [Field K] [NumberField K] (hq : 0 < q) (N : ℕ) :
    ∃ l > N, l.Prime ∧ ¬ IsSquare (rad K q l) := by
  obtain ⟨r,hr,_,hqr,hd⟩ := choose_prime K hq
  obtain ⟨v,hv,hu⟩ := unramified K hr hd
  obtain ⟨l,hl,hp,d,he⟩ := progression hr N
  exact ⟨l,hl,hp,nonsquare v (rad_valuation v hv hu hr hqr he)⟩

end Selection
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
