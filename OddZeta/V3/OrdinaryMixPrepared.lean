module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixPrepared · v3.0.0

Curve-period columns and polynomial grids in the same affine
matrix, without any single-coordinate transcendence assumption on
the ordinary columns.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open FreeStarts

variable {v : Ultrafilter ℕ} {S : Finset Nat.Primes}

/-- The inputs for one column of the simultaneous affine argument.
The actual cost already includes its finite-place factor. -/
structure Prepared (v : Ultrafilter ℕ) (S : Finset Nat.Primes) (x : ℝ)
    (u : ℕ → ℝ) where
  /-- Rationally rescaled correction. -/
  m : ℕ → ℚ
  /-- Effective delay. -/
  d : ℕ → ℕ
  /-- Offset coefficients. -/
  b : Fin 3 → ℝ
  /-- A subpolynomial multiplicative loss. -/
  p : ℕ → ℝ
  /-- Controlled denominators and growth. -/
  allowed : Admissible v S m
  /-- The limiting slope is the one used in the initial independence test. -/
  limit : Tendsto (fun n : ℕ => (m n:ℝ)/n) (v:Filter ℕ) (𝓝 x)
  /-- Delays contribute only a subpolynomial factor. -/
  delay : Slow v (fun n => (d n:ℝ))
  /-- The offset coefficients are in the curve-period field. -/
  coeff : ∀ j, (b j:ℂ) ∈ curvePeriodField
  /-- The multiplicative loss is subpolynomial. -/
  slow : Slow v p
  /-- Comparison of the rational affine form and the actual cost. -/
  bound : ∀ᶠ n in (v:Filter ℕ),
    |(m n:ℝ) - (x*n + offset b (d n))| * localWeight S (m n) ≤ u n * |p n|

/-- Exact ordinary coordinates need neither a quadratic exclusion nor
a hypothesis of transcendence. Their limiting slope may be negative. -/
theorem ordinary_prepared (hu : (v:Filter ℕ) ≤ atTop) {x : ℝ} (hx : x ≠ 0)
    {a : ℕ → ℤ} (ha : ∀ᶠ n in (v:Filter ℕ), a n ≠ 0)
    (h : Tendsto (fun n : ℕ => (n:ℝ)*x/a n) (v:Filter ℕ) (𝓝 1)) :
    Nonempty (Prepared v S x (fun n => cost S ((n:ℝ)*x) (a n))) := by
  have hl : Tendsto (fun n : ℕ => (a n:ℝ)/n) (v:Filter ℕ) (𝓝 x) := by
    have ht := (tendsto_const_nhds (x := x)).div h one_ne_zero
    rw [div_one] at ht
    refine ht.congr' ?_
    filter_upwards [ha,index_ge hu] with n hn hn'
    have hnz : (n:ℝ) ≠ 0 := by linarith
    have haz : (a n:ℝ) ≠ 0 := by exact_mod_cast hn
    rw [Pi.div_apply]
    field_simp
  have hm : Admissible v S (fun n => (a n:ℚ)) := by
    apply Admissible.integer (k := 2) hu
    filter_upwards [slow_of_limit hu hl 1 one_pos,index_ge hu] with n he hn
    have hp : 0 < (n:ℝ) := by linarith
    rw [Real.rpow_one,abs_div,abs_of_pos hp,div_le_iff₀ hp,← sq] at he
    exact he
  refine ⟨⟨fun n => a n,fun _ => 0,fun _ => 0,fun _ => 1,hm,?_,?_,
    fun _ => by simp,Slow.const hu 1,?_⟩⟩
  · simpa only [Rat.cast_intCast] using hl
  · simpa only [Nat.cast_zero] using Slow.const hu 0
  filter_upwards with n
  simp only [offset,zero_mul,add_zero,Rat.cast_intCast,cost,abs_one,mul_one]
  rw [mul_comm x,abs_sub_comm]

/-- On a genuine polynomial grid the established one-column estimate
absorbs the second-order remainder, uniformly in the delay. -/
theorem grid_prepared (C : CoordinateSubspace) (hu : (v:Filter ℕ) ≤ atTop)
    {y : ℕ → ℕ → ℝ} (R : FreeStarts.Ray y)
    (hp : sPart S R.p = R.p) (hq : sPart S R.q = R.q)
    {e : ℕ → ℕ} {a : ℕ → ℤ} (ha : ∀ᶠ n in (v:Filter ℕ), a n ≠ 0)
    (h : Tendsto (fun n => y n (e n) / a n) (v:Filter ℕ) (𝓝 1)) :
    Nonempty (Prepared v S R.jet.a (fun n => cost S (y n (e n)) (a n))) := by
  obtain ⟨he,hr,hl,hm⟩ := R.prepare hu hq ha h
  obtain ⟨p,hp',hb⟩ := R.jet.charge C hu hm
    (.of_forall fun n => R.joint_le hp hq n _ _) hl he hr
  refine ⟨⟨_,_,R.jet.b,p,hm,hl,he,R.jet.hb,hp',?_⟩⟩
  filter_upwards [hb] with n hn
  apply (mul_le_mul_of_nonneg_right hn (weight_nonneg S _)).trans
  rw [mul_assoc,R.unscale hp hq,cost,mul_comm]

/-- Finite support used only to allow rational grid rescalings. -/
def support : Coordinate → Finset Nat.Primes
  | .inl (p,k) =>
    let R := Asym.Ray.actual (Asym.Ray.prev_pos p) k.property
    places R.p ∪ places R.q
  | .inr _ => ∅

/-- Both kinds of coordinates meet the same projected affine estimate. -/
theorem prepare (C : CoordinateSubspace) (hu : (v:Filter ℕ) ≤ atTop)
    (c : Coordinate) (hx : alpha c ≠ 0) (hs : support c ⊆ S)
    {e : ℕ → ℕ} {a : ℕ → ℤ} (ha : ∀ᶠ n in (v:Filter ℕ), a n ≠ 0)
    (h : Tendsto (fun n => phase c n (e n) / a n) (v:Filter ℕ) (𝓝 1)) :
    Nonempty (Prepared v S (alpha c) (fun n => cost S (phase c n (e n)) (a n))) := by
  rcases c with ⟨p,k⟩|x
  · let R := Asym.Ray.actual (Asym.Ray.prev_pos p) k.property
    have hp := supported_of_places (R.hq.trans_le R.hp)
      (subset_trans subset_union_left hs)
    have hq := supported_of_places R.hq (subset_trans subset_union_right hs)
    exact grid_prepared C hu R hp hq ha (e := e) h
  exact ordinary_prepared hu hx ha h

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
