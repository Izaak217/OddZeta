module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveEvenTail
public import OddZeta.V3.LerchPrimitiveConstant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the even constant and the high residual coefficients · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {M e Q : ℕ} [NeZero (2 * M)] [NeZero e] [NeZero Q] {q : Nat.Primes}
    {z : ℂ} {Y : ℝ}

namespace Chart.Solution

variable {C : Chart e (2 * M) Q} (S : C.Solution q)

/-- At the residue two the alternating term is absent. The constant
therefore obeys the smaller odd-pair bound by positivity. -/
theorem bound_constant (hs : EvenData M e) (R : Reduced M S.V z)
    (hY : 0 ≤ Y) (hm : ∀ v : ZMod (2*M), 2 ∣ v.val → ‖S.V v - z‖ ≤ Y) :
    ‖z‖ ≤ Y * (28/100) := by
  have hM : 2 ∣ M := dvd_trans (by decide : 2 ∣ 4) hs.2.2.1
  have he := Nat.odd_iff.mpr hs.1.2.1
  have hm₀ := hs.2.2.2.1
  have he₀ := hs.2.2.2.2.1
  let v : ZMod (2*M) := (2 : ℕ)
  have hv : v.val = 2 := (val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
  have hg : v.val.gcd (2*M) = 2 := by rw [hv,Nat.gcd_eq_left (dvd_mul_right _ _)]
  obtain ⟨u,t,hg₀,hu,ht,hl⟩ := S.progression v hg (by omega)
  have hd := hl.double (dvd_mul_right 2 M) he (dvd_refl 2) (by omega) R.odd
  have hr := double_ratio q ht
  have hr' := reflected (NeZero.pos (2 * e)) (by decide : 0 < 5)
    (by omega : 5 * 2 ≤ 1 * (2 * e)) hr (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 660/1000) (by norm_num)
  have htp : t ^ (2 * e) = (((q.val : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv,Complex.ofReal_natCast,ht]
  have he' : (5/1 : ℝ) * (↑(2 : ℕ) : ℝ) ≤ ↑(2 * e : ℕ) := by
    have hx : (5 : ℝ) ≤ e := by exact_mod_cast he₀
    push_cast
    linarith
  refine constant_bound (by norm_num : (2 : ℝ) ≤ 5/1) hg₀ (by omega) he' hr hr'
    htp (by positivity) (root_norm q e t ht).2.2
    (fun k => S.V (u.val * k)) (fun k => S.V ((-u).val * k)) ?_ hY
    (fun _ hj => R.low_cap hM he (by omega) hm u hj (Or.inl rfl))
    (fun _ hj => R.low_cap hM he (by omega) hm (-u) hj (Or.inr rfl))
    evenLow_majorant hd
  rw [← hu]
  exact R.low _ (by rw [hv])

/-- Every nonzero multiple of four is small once the constant term has
been bounded, even for the largest possible leading divisor. -/
theorem bound_high (hs : EvenData M e) (R : Reduced M S.V z)
    (hY : 0 ≤ Y) (hm : ∀ v : ZMod (2*M), 2 ∣ v.val → ‖S.V v - z‖ ≤ Y)
    (hz : ‖z‖ ≤ Y * (28/100)) (v : ZMod (2*M)) (hv : v ≠ 0) (hv' : 4 ∣ v.val) :
    ‖S.V v‖ ≤ Y * (60/100) := by
  have hM : 2 ∣ M := dvd_trans (by decide : 2 ∣ 4) hs.2.2.1
  have he := Nat.odd_iff.mpr hs.1.2.1
  have he₀ := hs.2.2.2.2.1
  have hf := hs.2.2.2.2.2.1
  let g := v.val.gcd (2*M)
  have hg₁ : 4 ∣ g := Nat.dvd_gcd hv' hs.1.1
  have hg₂ : g ≤ M := (hs.2.2.2.2.2.2 v).1 hv
  have hge : g < e := by omega
  obtain ⟨u,t,hg₀,hu,ht,hl⟩ := S.progression (g := g) v rfl hge
  have hd := hl.double (dvd_mul_right 2 M) he (by omega) hge R.odd
  have hr := double_ratio q ht
  have hr' := reflected (NeZero.pos (2 * e)) (by decide : 0 < 13)
    (by omega : 13 * g ≤ 6 * (2 * e)) hr (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 950/1000) (by norm_num)
  have he' : (13/6 : ℝ) * g ≤ ↑(2 * e : ℕ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
    exact_mod_cast (show 13 * g ≤ 2 * e * 6 by omega)
  rw [hu]
  exact lead_bound (by norm_num : (2 : ℝ) ≤ 13/6) hg₀ he' hr hr'
    (root_norm q e t ht).2.2 (fun k => S.V (u.val * k)) (fun k => S.V ((-u).val * k)) hY
    (fun _ hj => R.high_cap hM he hg₁ hge hm hz u hj (Or.inl rfl))
    (fun _ hj => R.high_cap hM he hg₁ hge hm hz (-u) hj (Or.inr rfl))
    evenHigh_majorant hd

end Chart.Solution

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
