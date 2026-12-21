module

import Batteries.Tactic.Lint
public import OddZeta.V3.CMFlag



/-! # Signed powers and cancellation of Tate factors · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM


variable {K : Type} [Field K]

/-- Each pair of CM eigenlines contributes its two pure powers. -/
def line (x y : Kˣ) : ℤ → Kˣ
  | .ofNat n => x^n
  | .negSucc n => y^(n+1)

/-- Complex conjugation reads the signed, rather than the absolute, exponent. -/
theorem conjugate (c : Kˣ →* Kˣ) (x y : Kˣ) (hx : c x = y) (hy : c y = x) (i : ℤ) :
    line x y i / c (line x y i) = (x/y)^i := by
  cases i with
  | ofNat n => simp [line,hx,div_pow]
  | negSucc n =>
    simp only [line,map_pow,hy,zpow_negSucc,div_pow,inv_div]

/-- Twisting by a Tate line and by two conjugate pairs. -/
def twist (x y u v t : Kˣ) (a b j : ℤ) : Kˣ :=
  line x y a * line u v b * t^j

/-- The quotient by the conjugate kills the Tate weight at every good prime. -/
theorem ratio_twist (c : Kˣ →* Kˣ) (x y u v t : Kˣ)
    (hx : c x = y) (hy : c y = x) (hu : c u = v) (hv : c v = u) (ht : c t = t)
    (a b j : ℤ) :
    twist x y u v t a b j / c (twist x y u v t a b j) = (x/y)^a * (u/v)^b := by
  simp only [twist,map_mul,map_zpow,ht,mul_div_mul_right_eq_div,
    mul_div_mul_comm,conjugate c x y hx hy,conjugate c u v hu hv]

end OddZeta.V3.CM

#lint+ docBlameThm
