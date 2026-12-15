module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectSignalBits
public import OddZeta.PhaseBisectReach
public import OddZeta.PhaseBisectExpand
public import OddZeta.PhaseBisectLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectActual · v0.3.1

A common dyadic height exponent for the actual block algorithm, including its outputs.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- The numerator before the exact division recovering m is short on the
whole block. This includes negative slopes and negative labels. -/
theorem Signal.Bounded.quotient_size {f : Signal} {k X q n : ℕ} {a j : ℤ}
    (h : f.Bounded k) (hx : X ≤ 2^k) (hq : 0 < q) (hu : q ≤ X)
    (ha : |q*f.α-a| ≤ 1/(X:ℚ)) (hj : j ∈ f.labels q) (hn : n ≤ 2*X) :
    |(a:ℚ)*n+j| ≤ 2^(Signal.scale k+k+2) := by
  have ha' := h.slope_size hx hq hu ha
  have hj' := h.label_size hx hu hj
  have hn' : (n:ℚ) ≤ 2*2^k := by exact_mod_cast hn.trans (Nat.mul_le_mul_left 2 hx)
  have hm := mul_le_mul ha' hn' (Nat.cast_nonneg _) (by positivity)
  have he := abs_add_le ((a:ℚ)*n) j
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℚ) ≤ n)] at he
  have hz : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have ht := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℚ) ≤ 2^Signal.scale k)
  rw [pow_add,pow_add (2:ℚ) (Signal.scale k) k]
  nlinarith only [he,hm,hj',ht,abs_nonneg (j:ℚ)]

/-- The decoded integer, including its sign, has a linear dyadic height exponent. -/
theorem Signal.Bounded.output_bits {f : Signal} {k X n : ℕ} {m : ℤ}
    (h : f.Bounded k) (hx : X ≤ 2^k) (hX : 0 < X)
    (hp : (n,m) ∈ f.enumerate X) : m.natAbs ≤ 2^(Signal.scale k+k+2) := by
  obtain ⟨hl,hr,hh⟩ := (f.enumerate_spec hX n m).mp hp
  obtain ⟨hq,hu,_,ha⟩ := approximate_spec hX f.α
  have hj := Signal.in_labels hq hu ha hl hr hh
  have ht := h.quotient_size hx hq hu ha hj hr
  let q := (approximate X f.α).1
  let a := (approximate X f.α).2
  have he : (a:ℚ)*n + (((q:ℤ)*m-a*n:ℤ):ℚ) = q*(m:ℚ) := by push_cast;ring
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg q : (0:ℚ) ≤ q)] at ht
  have hm := (le_mul_of_one_le_left (abs_nonneg (m:ℚ))
    (show (1:ℚ) ≤ q by exact_mod_cast hq)).trans ht
  rw [← Nat.cast_le (α:=ℤ),Int.natCast_natAbs]
  exact_mod_cast hm

/-- Sizes certified for one concrete run, expressed by a single common
dyadic exponent. The domain of the score includes the extra shifted reads. -/
structure ArithmeticBounds (f : Signal) (X L : ℕ) : Prop where
  /-- Input order. -/
  order : X ≤ 2^L
  /-- All five rational coefficients. -/
  input : f.Bounded L
  /-- Every reachable pair of convergents and both exact residuals. -/
  convergents : ∀ w, Reachable X f.α w → w.q ≤ 2^L ∧ w.p ≤ 2^L ∧
    |(w.a:ℚ)| ≤ 2^L ∧ |(w.b:ℚ)| ≤ 2^L ∧ Short L w.r ∧ Short L w.s
  /-- Every chosen label, including both signs. -/
  labels : ∀ j ∈ f.labels (approximate X f.α).1, |(j:ℚ)| ≤ 2^L
  /-- Primitive Horner values and all iterated differences within the read window. -/
  differences : ∀ j ∈ f.labels (approximate X f.α).1,
    ∀ d : ℕ, d ≤ 9 → ∀ t : ℕ, t+d ≤ 2*X+10 →
      let qa := approximate X f.α
      let v := delta^[d] (f.score qa.1 qa.2 j) t
      v.den ≤ 2^L ∧ v.num.natAbs ≤ 2^L
  /-- Exact numerator when decoding an order on a retained line. -/
  decoding : ∀ j ∈ f.labels (approximate X f.α).1, ∀ n : ℕ, n ≤ 2*X →
    |((approximate X f.α).2:ℚ)*n+j| ≤ 2^L
  /-- Every output integer. -/
  output : ∀ n m, (n,m) ∈ f.enumerate X → m.natAbs ≤ 2^L

/-- A larger common exponent simultaneously bounds all input coefficients. -/
theorem Signal.Bounded.mono {f : Signal} {k L : ℕ} (h : f.Bounded k) (hk : k ≤ L) :
    f.Bounded L :=
  ⟨h.linear.mono hk,h.intercept.mono hk,h.first.mono hk,h.second.mono hk,h.third.mono hk⟩

/-- One common bit-length bound for the arithmetic values in the search. -/
theorem Signal.Bounded.arithmetic {f : Signal} {k X L : ℕ}
    (h : f.Bounded k) (hx : X ≤ 2^k) (hX : 0 < X)
    (hL : 1024*(23*Signal.scale k+14) ≤ L) : ArithmeticBounds f X L := by
  obtain ⟨hq,hu,_,ha⟩ := approximate_spec hX f.α
  unfold Signal.scale at hL
  have hk : k ≤ L := by omega
  have hk' : k+k+1 ≤ L := by omega
  have hw : 2^k ≤ 2^L := Nat.pow_le_pow_right (by decide) hk
  have hw' : (2:ℚ)^(k+k+1) ≤ 2^L := pow_le_pow_right₀ (by norm_num) hk'
  refine ⟨hx.trans hw,h.mono hk,?_,?_,?_,?_,?_⟩
  · intro w hw₀
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_,_⟩ := hw₀.bits hX hx h.linear
    exact ⟨h₁.trans hw,h₂.trans hw,h₃.trans hw',h₄.trans hw',h₅.mono hk,h₆.mono hk⟩
  · intro j hj
    exact (h.label_size hx hu hj).trans
      (pow_le_pow_right₀ (by norm_num) (by unfold Signal.scale;omega))
  · intro j hj d hd t ht qa v
    have hp : 2^d ≤ 512 := Nat.pow_le_pow_right (by decide) hd
    have hv : Short (512*(23*Signal.scale k+14)) v :=
      (h.difference_size hx hq hu ha hj d ht).mono
        ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hp))
    have h₂ : 512*(23*Signal.scale k+14) + 512*(23*Signal.scale k+14) ≤ L := by
      rw [← add_mul]
      exact hL
    have h₁ : 512*(23*Signal.scale k+14) ≤ L := (Nat.le_add_right _ _).trans h₂
    exact ⟨hv.den.trans (Nat.pow_le_pow_right (by decide) h₁),
      hv.num.trans (Nat.pow_le_pow_right (by decide) h₂)⟩
  · intro j hj n hn
    exact (h.quotient_size hx hq hu ha hj hn).trans
      (pow_le_pow_right₀ (by norm_num) (by unfold Signal.scale;omega))
  · intro n m hp
    exact (h.output_bits hx hX hp).trans
      (Nat.pow_le_pow_right (by decide) (by unfold Signal.scale;omega))

/-- The exact search for every offset through E has uniform linear bit lengths,
without an external premise on the five coefficients. -/
theorem signal_algorithm_bits :
    ∃ C : ℕ, ∀ E e X : ℕ, e ≤ E → 0 < X → X ≤ 2^E →
      ArithmeticBounds (signal E e) X (C*(E+1)) := by
  obtain ⟨c,hc⟩ := signal_bits
  refine ⟨1024*(46*(c+1)+106),?_⟩
  intro E e X he hX hx
  have hk : c*(E+1) ≤ (c+1)*(E+1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have he' : E ≤ (c+1)*(E+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  apply ((hc E e he).mono hk).arithmetic
    (hx.trans (Nat.pow_le_pow_right (by decide) he')) hX
  unfold Signal.scale
  nlinarith only [Nat.zero_le E]

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
