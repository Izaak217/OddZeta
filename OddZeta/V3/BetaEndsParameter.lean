module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsParameter · v3.0.0

The nonzero chart parameter at infinity and its exact order.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


open WithZero

variable {K : Type*} [Field K]

/-- The parameter on the odd-degree chart at infinity after projection
from level q to level d. -/
def parameter (d q p : ℕ) (y : K) : K :=
  (((p:K)⁻¹)^(q/d))^((d-1)/2) / y

/-- The ordinate in the normalized quadratic extension has additive
valuation minus q. -/
theorem val_y (v : Valuation K ℤᵐ⁰) (hp : v p = exp (-2:ℤ)) (hq : 0 < q)
    {y : K} (hy : y^2 = rad K q p) : v y = exp (q:ℤ) := by
  have hv : v ((p:K)^q) = exp ((q:ℤ)*(-2)) := by
    rw [map_pow,hp,← exp_nsmul,Int.nsmul_eq_mul]
  have hlt : v ((p:K)^q) < v 1 := by
    rw [hv,map_one,← exp_zero,exp_lt_exp]
    omega
  have he : (v y)^2 = exp (q:ℤ)^2 := by
    rw [← map_pow,hy,rad,map_div₀,v.map_sub_eq_of_lt_right hlt,map_one,hv,one_div,
      ← exp_neg,← exp_nsmul,Int.nsmul_eq_mul,exp_inj]
    omega
  have hn : v y ≠ 0 := fun h => by
    rw [h] at he
    simp at he
    exact exp_ne_zero he.symm
  have hc := congrArg WithZero.log he
  rw [log_pow,log_pow,log_exp,Int.nsmul_eq_mul,Int.nsmul_eq_mul] at hc
  rw [← exp_log hn,exp_inj]
  omega

/-- The relevant differential is a primitive eigenvector at every odd
divisor, including composite divisors. -/
theorem primitive_index (ho : Odd d) : Nat.Coprime ((d-1)/2) d := by
  have he : d = 1+2*((d-1)/2) := by obtain ⟨r,hr⟩ := ho; omega
  generalize hk : (d-1)/2 = k at *
  rw [he,Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right _

/-- Exact order of the parameter after projection. -/
theorem val_parameter (v : Valuation K ℤᵐ⁰) (hp : v p = exp (-2:ℤ))
    (hq : Odd q) (hd : d ∣ q) {y : K} (hy : y^2 = rad K q p) :
    v (parameter d q p y) = exp (-((q/d:ℕ):ℤ)) := by
  have hpos : 0 < q := by obtain ⟨r,hr⟩ := hq; omega
  have he : ((d-1)/2)*2+1 = d := by
    obtain ⟨r,hr⟩ := hq.of_dvd_nat hd
    omega
  have hm : ((((d-1)/2:ℕ):ℤ)*2+1)*((q/d:ℕ):ℤ) = q := by
    exact_mod_cast (show (((d-1)/2)*2+1)*(q/d) = q by rw [he,Nat.mul_div_cancel' hd])
  rw [parameter,map_div₀,map_pow,map_pow,map_inv₀,hp,val_y v hp hpos hy,
    ← exp_neg,← exp_nsmul,← exp_nsmul,Int.nsmul_eq_mul,Int.nsmul_eq_mul,
    ← exp_sub,exp_inj]
  linarith


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
