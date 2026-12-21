module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Ring

/-! # Prime choices with a prescribed first-order term · v3.0.0

A prime congruent to one plus r modulo the square of r gives
the coefficient q after taking the q-th power. This calculation
does not require odd q.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Selection


variable {r q l : ℕ}

/-- The prescribed reduced progression has arbitrarily large primes. -/
theorem progression (hr : r.Prime) (N : ℕ) :
    ∃ l > N, l.Prime ∧ ∃ d : ℕ, l = 1 + r + r^2*d := by
  have hc : (1+r).Coprime (r^2) :=
    (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)).pow_right _
  obtain ⟨l,hl,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq (N+r)
    (pow_ne_zero 2 hr.ne_zero) hc
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' (by omega : 1+r ≤ l)).mp he.symm
  exact ⟨l,by omega,hp,d,by omega⟩

/-- The complete first-order expansion, with the error factored in the naturals. -/
theorem first_order {d : ℕ} (hl : l = 1+r+r^2*d) (q : ℕ) :
    ∃ w, l^q = 1+r*(q+r*w) := by
  induction q with
  | zero => exact ⟨0,by simp⟩
  | succ q ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w + d + (q+r*w)*(1+r*d),?_⟩
    rw [pow_succ,hw,hl]
    ring

/-- Only one factor of r occurs in the numerator and none in the denominator. -/
theorem exact_factor {d : ℕ} (hr : r.Prime) (hl : l = 1+r+r^2*d) (hq : ¬r ∣ q) :
    ¬r ∣ l ∧ ∃ w, l^q = 1+r*w ∧ ¬ r ∣ w := by
  constructor
  · rw [hl,sq]
    intro h
    have hc : r ∣ 1+r := (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right r r) d)).mp h
    exact hr.not_dvd_one ((Nat.dvd_add_left (dvd_refl r)).mp hc)
  · obtain ⟨w,hw⟩ := first_order hl q
    exact ⟨q+r*w,hw,fun h => hq ((Nat.dvd_add_left (dvd_mul_right r w)).mp h)⟩

end Selection
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
