module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowNumerator
/-! # OddZeta.SingleRowSharpShort · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- Keeping two of the four shifted start factors offsets the
quadratic growth in the numerator, uniformly in the delay. -/
theorem base_linear {n u y : ℕ} (h : u≤y) :
    base n u * y^2 ≤ base n y * u^2 := by
  have h₁ := Nat.pow_le_pow_left h 2
  have h₂ := Nat.pow_le_pow_left (choose_pair_mono (le_refl n) h) 4
  calc
    _ = ((n+n).choose n * (u^2*y^2)) * (u^2 * (n+u).choose n ^4) := by
      unfold base
      ring
    _ ≤ ((n+n).choose n * (u^2*y^2)) * (y^2 * (n+y).choose n ^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
    _ = _ := by unfold base; ring

/-- The first column of the alternating sum obeys a linear bound
even when the delay is unrestricted. -/
theorem first_piece_linear {A n : ℕ} (hA : 0<A) (hn : 0<n) (e t : ℕ) :
    piece A n e n t ≤ ((52*A^2*n : ℕ):ℚ) := by
  let y := A*n+e+t
  have h₀ := Nat.le_mul_of_pos_left n hA
  have hy : A*n ≤ y := by unfold y; omega
  have hy' : 0<y := by omega
  have h₁ := coefficient_bound (by omega : n+1≤2*y) (by omega : y≤2*y) A t
  have h₂ := base_linear (n:=n) hy
  have h₃ : base n (A*n) * coefficient A t n y ≤
      (52*A^2*n) * (base n y * (4*n+2)) :=
    calc
      _ ≤ base n (A*n) * (13*(2*y)^2) := Nat.mul_le_mul_left _ h₁
      _ = 52 * (base n (A*n)*y^2) := by ring
      _ ≤ 52 * (base n y * (A*n)^2) := Nat.mul_le_mul_left _ h₂
      _ = (52*A^2*n) * (base n y * n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hb := base_pos n hy'
  have hd : (0:ℚ)<((base n y * (4*n+2):ℕ):ℚ) := by positivity
  apply (div_le_iff₀ hd).mpr
  exact_mod_cast h₃

/-- The paper's O_B(X) estimate with explicit constant. The bound is
linear in n and uniform in both h and e, even off the dyadic range. -/
theorem short_linear {A n h : ℕ} (hA : 0<A) (hn : 2≤n) (hh : 0<h) (e : ℕ) :
    0 < short A n h e ∧ short A n h e ≤ ((52*(A+1)*A^2*n : ℕ):ℚ) := by
  obtain ⟨hl,hu⟩ := short_bounds hA hn hh e
  refine ⟨hl,hu.trans ?_⟩
  calc
    _ ≤ ∑ _t ∈ range (A+1), ((52*A^2*n : ℕ):ℚ) :=
      sum_le_sum fun t _ => first_piece_linear hA (by omega) e t
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

end OddZeta.SingleRow

#lint+ docBlameThm

