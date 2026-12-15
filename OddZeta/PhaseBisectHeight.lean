module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectBits
public import OddZeta.PhaseBisectPolynomial
public import OddZeta.PhaseBisectConvergents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectHeight · v0.3.1

Uniform dyadic heights for all Horner evaluations and all iterated differences.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

namespace Signal

/-- One common dyadic height bound on all five rational coefficients. -/
structure Bounded (f : Signal) (k : ℕ) : Prop where
  /-- Linear coefficient. -/
  linear : Short k f.α
  /-- Intercept. -/
  intercept : Short k f.β
  /-- Reciprocal coefficient. -/
  first : Short k f.γ
  /-- Inverse-square coefficient. -/
  second : Short k f.d
  /-- Inverse-cube coefficient. -/
  third : Short k f.e

/-- One input exponent sufficient for each term in the cleared polynomial. -/
def scale (k : ℕ) : ℕ := k+k+4

variable {f : Signal} {k X q t : ℕ} {a j : ℤ}

/-- The magnitude of the rational slope numerator is small
for any admissible approximant. -/
theorem Bounded.slope_size (h : f.Bounded k) (hx : X ≤ 2^k)
    (hq : 0 < q) (hu : q ≤ X) (ha : |q*f.α-a| ≤ 1/(X:ℚ)) :
    |(a:ℚ)| ≤ 2^scale k := by
  have ha' := ha.trans (div_le_self (by norm_num : (0:ℚ) ≤ 1)
    (show (1:ℚ) ≤ X by exact_mod_cast hq.trans_le hu))
  have ht := mul_le_mul (show (q:ℚ) ≤ 2^k by exact_mod_cast hu.trans hx)
    h.linear.size (abs_nonneg _) (by positivity)
  have hpos : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hs := abs_sub_le (a:ℚ) (q*f.α) 0
  rw [sub_zero,sub_zero,abs_sub_comm,abs_mul,abs_of_nonneg (Nat.cast_nonneg q : (0:ℚ) ≤ q)] at hs
  rw [scale,pow_add,pow_add]
  nlinarith only [hs,ht,ha',hpos]

/-- Every enumerated label has controlled magnitude, independently of its sign. -/
theorem Bounded.label_size (h : f.Bounded k) (hx : X ≤ 2^k)
    (hu : q ≤ X) (hj : j ∈ f.labels q) : |(j:ℚ)| ≤ 2^scale k := by
  have hj' := mem_labels.mp hj
  unfold width at hj'
  have ht := mul_le_mul (show (q:ℚ) ≤ 2^k by exact_mod_cast hu.trans hx)
    h.intercept.size (abs_nonneg _) (by positivity)
  have hpos : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hs := abs_sub_le (j:ℚ) (q*f.β) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg q : (0:ℚ) ≤ q)] at hs
  rw [scale,pow_add,pow_add]
  nlinarith only [hs,ht,hj',hpos,h.first.size,h.second.size,h.third.size]

/-- The extra ten positions cover forward differences of order at most nine,
even at the right endpoint of the search interval. -/
theorem index_size (a j : ℤ) (hx : X ≤ 2^k) (hq : 0 < q) (hu : q ≤ X)
    (ht : t ≤ 2*X+10) : index q a j t ≤ 2^scale k := by
  have hr := residue_lt hq a j
  have hq' := hu.trans hx
  have hpos : 1 ≤ 2^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have ht' : t ≤ 2*(2^k)+10 := by omega
  have hm := Nat.mul_le_mul hq' ht'
  rw [index,scale,pow_add,pow_add]
  nlinarith only [hr,hq',hm,hpos]

end Signal


namespace Signal

variable {f : Signal} {k X q t : ℕ} {a j : ℤ}

/-- Explicit height for a Horner evaluation and its square. -/
theorem Bounded.score_size (h : f.Bounded k) (hx : X ≤ 2^k)
    (hq : 0 < q) (hu : q ≤ X) (ha : |q*f.α-a| ≤ 1/(X:ℚ))
    (hj : j ∈ f.labels q) (ht : t ≤ 2*X+10) :
    Short (23*scale k+13) (f.score q a j t) := by
  have hk : k ≤ scale k := by unfold scale;omega
  have hq' := (hu.trans hx).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have ha' := Short.ratio (h.slope_size hx hq hu ha) hq hq'
  have hj' := Short.ratio (h.label_size hx hu hj) hq hq'
  have hn := Short.nat (index_size a j hx hq hu ht)
  have h₁ := ((h.linear.mono hk).sub ha').mul hn
  have h₂ := (h₁.add ((h.intercept.mono hk).sub hj')).mul hn
  have h₃ := (h₂.add (h.first.mono hk)).mul hn
  have h₄ := (h₃.add (h.second.mono hk)).mul hn
  have h₅ := h₄.add (h.third.mono hk)
  have hone : Short 0 1 := by simpa using Short.nat (k:=0) (n:=1) le_rfl
  rw [score,cleared,pow_two]
  exact ((hn.mul (h₅.mul h₅)).sub hone).mono (by omega)

/-- All finite differences needed by a degree-nine bisection, including
all intermediate shifted evaluations, obey a common dyadic exponent. -/
theorem Bounded.difference_size (h : f.Bounded k) (hx : X ≤ 2^k)
    (hq : 0 < q) (hu : q ≤ X) (ha : |q*f.α-a| ≤ 1/(X:ℚ))
    (hj : j ∈ f.labels q) (d : ℕ) (ht : t+d ≤ 2*X+10) :
    Short (2^d*(23*scale k+14)-1) (delta^[d] (f.score q a j) t) := by
  induction d generalizing t with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact (h.score_size hx hq hu ha hj (by omega)).mono (by simp only [pow_zero,one_mul];omega)
  | succ d ih =>
    rw [Function.iterate_succ_apply',delta]
    have hp : 0 < 2^d*(23*scale k+14) := by positivity
    exact ((ih (t:=t+1) (by omega)).sub (ih (t:=t) (by omega))).mono (by
      rw [pow_succ',mul_assoc]
      omega)

/-- Denominators and absolute numerators of all tested finite differences
are bounded by powers of two with exponents linear in the input height. -/
theorem Bounded.search_bits (h : f.Bounded k) (hx : X ≤ 2^k) (hX : 0 < X) :
    let qa := approximate X f.α
    ∀ j ∈ f.labels qa.1, ∀ d : ℕ, d ≤ 9 → ∀ t : ℕ, t ≤ 2*X+1 →
      let v := (delta^[d] (f.score qa.1 qa.2 j)) t
      v.den ≤ 2^(512*(23*scale k+14)) ∧ v.num.natAbs ≤ 2^(1024*(23*scale k+14)) := by
  obtain ⟨hq,hu,_,ha⟩ := approximate_spec hX f.α
  intro qa j hj d hd t ht v
  have hp : 2^d ≤ 512 := Nat.pow_le_pow_right (by decide) hd
  have hw : Short (512*(23*scale k+14)) v :=
    (h.difference_size hx hq hu ha hj d (t:=t) (by omega)).mono
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hp))
  exact ⟨hw.den,hw.num.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

end Signal

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
