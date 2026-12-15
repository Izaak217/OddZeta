module

import Batteries.Tactic.Lint
public import OddZeta.FreeStartsAffine
public import OddZeta.Prescribed
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.FreeStartsRay · v0.3.1

Local scaling and logarithmic delay windows on an individual ray.
-/

@[expose] public section

noncomputable section
namespace OddZeta.FreeStarts

open Filter Finset Curve Topology


variable {u : Filter ℕ}

/-- A logarithmic delay is of subpolynomial size along arbitrary unbounded rows. -/
theorem slow_of_log (hu : u ≤ atTop) {d : ℕ → ℕ} {K : ℝ}
    (hd : ∀ᶠ n : ℕ in u, (d n:ℝ) ≤ K * Real.log n) :
    Slow u (fun n => (d n:ℝ)) := by
  have hl : Slow u (fun n => Real.log n) := by
    intro δ hδ
    have h := (isLittleO_log_rpow_atTop hδ).bound one_pos
    filter_upwards [(tendsto_natCast_atTop_atTop.mono_left hu).eventually h] with n hn
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^δ)] using hn
  apply ((Slow.const hu K).mul hl hu).mono
  filter_upwards [hd] with n hn
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact hn.trans (le_abs_self _)

/-- A fixed exponential of a logarithmic delay is bounded by an integral
power of the index. -/
theorem polynomial_power (hu : u ≤ atTop) {d : ℕ → ℕ} {K : ℝ}
    (hd : ∀ᶠ n : ℕ in u, (d n:ℝ) ≤ K * Real.log n) {b : ℕ} (hb : 0 < b) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in u, (b:ℝ) ^ d n ≤ (n:ℝ)^k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (K * Real.log b)
  refine ⟨k,?_⟩
  filter_upwards [hd,index_ge hu] with n h hn
  have hb' : (1:ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hn' : 0 < (n:ℝ) := by linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow]
  exact (mul_le_mul_of_nonneg_right h (Real.log_nonneg hb')).trans
    ((mul_right_comm _ _ _).le.trans (mul_le_mul_of_nonneg_right hk.le (Real.log_nonneg hn)))

/-- The ray data needed in Section 6. The expansion and delay bound are
only required where the original phase has absolute value at least one half.
Ordinary coordinates may send all delays to zero. -/
structure Ray (y : ℕ → ℕ → ℝ) where
  /-- The limiting slope and the two lower-order coefficients. -/
  jet : Jet
  /-- Numerator of the fixed rescaling ratio. -/
  p : ℕ
  /-- Denominator of the fixed rescaling ratio. -/
  q : ℕ
  /-- Positive denominator. -/
  hq : 0 < q
  /-- Rescaling is never contractive. -/
  hp : q ≤ p
  /-- Effective delay. It is the identity on polynomial coordinates. -/
  delay : ℕ → ℕ
  /-- The non-negligible part of the tail is confined to a logarithmic window. -/
  window : ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ e, 1/2 ≤ |y n e| →
    (delay e:ℝ) ≤ K * Real.log n
  /-- The three-term expansion after multiplication by the index. -/
  expansion : ∃ (K : ℝ) (b : ℕ), ∀ᶠ n : ℕ in atTop, ∀ e, 1/2 ≤ |y n e| →
    |jet.remainder n (delay e) (((p:ℝ)/q)^(delay e) * y n e)| ≤
      K * (1 + (delay e:ℝ))^b / n

namespace Ray

variable {y : ℕ → ℕ → ℝ} (R : Ray y) {S : Finset Nat.Primes}

/-- The rational multiplier at a given delay. -/
def scale (e : ℕ) : ℚ := ((R.p:ℚ)/R.q)^(R.delay e)

/-- The rational multiplier is at least one. -/
theorem scale_ge (e : ℕ) : (1:ℝ) ≤ R.scale e := by
  have hq := R.hq
  simp only [scale, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast]
  apply one_le_pow₀
  exact (one_le_div (by positivity)).mpr (by exact_mod_cast R.hp)

/-- Closure under powers of a supported multiplier. -/
theorem supported_power {a : ℕ} (ha : sPart S a = a) (e : ℕ) : sPart S (a^e) = a^e := by
  have hp := sPart_pos S a
  rw [ha] at hp
  induction e with
  | zero => rw [pow_zero]; exact Nat.eq_one_of_dvd_one (sPart_dvd S 1)
  | succ e ih => rw [pow_succ, sPart_mul S (by positivity) hp.ne', ih, ha]

/-- The finite factors of the rational multiplier exactly cancel its
archimedean value once the fixed prime support has been included. -/
theorem scale_weight (hp : sPart S R.p = R.p) (hq : sPart S R.q = R.q) (e : ℕ) :
    (R.scale e:ℝ) * localWeight S (R.scale e) = 1 := by
  let a := R.p ^ R.delay e
  let b := R.q ^ R.delay e
  have h1 : (b:ℚ) * R.scale e = a := by
    unfold scale a b
    have hq' := R.hq
    rw [div_pow,Nat.cast_pow,Nat.cast_pow,mul_div_cancel₀ _ (by positivity)]
  have h2 := weight_supported (supported_power hp (R.delay e))
  have h3 := weight_supported (supported_power hq (R.delay e))
  change (a:ℝ) * localWeight S a = 1 at h2
  change (b:ℝ) * localWeight S b = 1 at h3
  have h4 : (b:ℝ) * (R.scale e:ℝ) = a := by exact_mod_cast h1
  rw [← h4, ← h1, weight_mul,mul_mul_mul_comm,h3,one_mul] at h2
  exact h2

/-- The paired finite factor is at most one even for rational corrections. -/
theorem joint_le (hp : sPart S R.p = R.p) (hq : sPart S R.q = R.q)
    (n e : ℕ) (a : ℤ) : jointWeight S n (R.scale e * a) ≤ 1 := by
  have hw : localWeight S (R.scale e) ≤ 1 :=
    (le_mul_of_one_le_left (weight_nonneg _ _) (R.scale_ge e)).trans_eq (R.scale_weight hp hq e)
  rw [jointWeight,weight_mul]
  exact (mul_le_of_le_one_right (weight_nonneg _ _)
    ((mul_le_of_le_one_right (weight_nonneg _ _) (weight_int_le _ _)).trans hw)).trans
    (weight_nat_le _ _)

/-- Return to the finite and real factors at the original signed correction. -/
theorem unscale (hp : sPart S R.p = R.p) (hq : sPart S R.q = R.q)
    (e : ℕ) (a : ℤ) (t : ℝ) :
    |((R.scale e * a:ℚ):ℝ) - (R.scale e:ℝ)*t| * localWeight S (R.scale e * a) =
      |t - a| * localWeight S a := by
  have hs : 0 ≤ (R.scale e:ℝ) := zero_le_one.trans (R.scale_ge e)
  rw [Rat.cast_mul,Rat.cast_intCast,← mul_sub,abs_mul,abs_of_nonneg hs,weight_mul,
    mul_mul_mul_comm,R.scale_weight hp hq,one_mul,abs_sub_comm]

/-- The index-normalized scaled phase tends to the jet slope. -/
theorem scaled_limit (hu : u ≤ atTop) {e : ℕ → ℕ}
    (he : Slow u (fun n => (R.delay (e n):ℝ)))
    (hr : Saving u (fun n => R.jet.remainder n (R.delay (e n))
      ((R.scale (e n):ℝ)* y n (e n)))) :
    Tendsto (fun n : ℕ => ((R.scale (e n):ℝ)* y n (e n)) / n) u (𝓝 R.jet.a) := by
  have h := (((hr.slow hu).add (R.jet.corr_slow hu he) hu).over_index hu).slow hu
  have ht := ((h.add (R.jet.offset_slow hu he) hu).over_index hu).limit hu
  have H := ht.add_const R.jet.a
  rw [zero_add] at H
  refine H.congr' ?_
  filter_upwards [index_ge hu] with n hn
  have hp : (n:ℝ) ≠ 0 := by linarith
  unfold Jet.remainder
  field_simp
  ring

/-- Small relative error forces the original phase away from zero. -/
theorem active {e : ℕ → ℕ} {a : ℕ → ℤ} (ha : ∀ᶠ n in u, a n ≠ 0)
    (h : Tendsto (fun n => y n (e n) / a n) u (𝓝 1)) :
    ∀ᶠ n in u, 1/2 ≤ |y n (e n)| := by
  filter_upwards [ha,h.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n hn ht
  have hp := one_le_abs_cast hn
  have h1 : 1/2 ≤ |y n (e n) / (a n:ℝ)| := ht.le.trans (le_abs_self _)
  rw [abs_div] at h1
  exact (le_mul_of_one_le_right (by norm_num) hp).trans
    ((le_div_iff₀ (by linarith : 0 < |(a n:ℝ)|)).mp h1)

/-- All analytic and height inputs to the multi-coordinate estimate are
derived from the active-window expansion and relative convergence to one. -/
theorem prepare (hu : u ≤ atTop) (hq : sPart S R.q = R.q)
    {e : ℕ → ℕ} {a : ℕ → ℤ} (ha : ∀ᶠ n in u, a n ≠ 0)
    (h : Tendsto (fun n => y n (e n) / a n) u (𝓝 1)) :
    Slow u (fun n => (R.delay (e n):ℝ)) ∧
    Saving u (fun n => R.jet.remainder n (R.delay (e n)) ((R.scale (e n):ℝ)*y n (e n))) ∧
    Tendsto (fun n : ℕ => ((R.scale (e n) * a n:ℚ):ℝ)/n) u (𝓝 R.jet.a) ∧
    Admissible u S (fun n => R.scale (e n) * a n) := by
  obtain ⟨A,hA⟩ := R.window
  obtain ⟨K,b,hb⟩ := R.expansion
  have hy := active ha h
  have hd : ∀ᶠ n : ℕ in u, (R.delay (e n):ℝ) ≤ A * Real.log n := by
    filter_upwards [hy,hA.filter_mono hu] with n hn hh
    exact hh _ hn
  have hs := slow_of_log hu hd
  have hr : Saving u (fun n => R.jet.remainder n (R.delay (e n))
      ((R.scale (e n):ℝ)*y n (e n))) := by
    apply (((Slow.const hu K).mul (((Slow.const hu 1).add hs hu).pow hu b) hu).over_index hu).mono
    filter_upwards [hy,hb.filter_mono hu] with n hn hh
    apply le_trans _ (le_abs_self _)
    simpa only [scale,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast] using hh _ hn
  let m := fun n => R.scale (e n) * a n
  have hl : Tendsto (fun n : ℕ => (m n:ℝ)/n) u (𝓝 R.jet.a) := by
    have ht := (R.scaled_limit hu hs hr).div h one_ne_zero
    rw [div_one] at ht
    refine ht.congr' ?_
    filter_upwards [ha,hy,index_ge hu] with n hn he hh
    have hp : 0 < (n:ℝ) := by linarith
    have h1 : y n (e n) ≠ 0 := abs_pos.mp (by linarith)
    have h2 : (a n:ℝ) ≠ 0 := by exact_mod_cast hn
    unfold m
    rw [Pi.div_apply,Rat.cast_mul, Rat.cast_intCast]
    field_simp
  refine ⟨hs,hr,hl,?_⟩
  obtain ⟨k,hk⟩ := polynomial_power hu hd R.hq
  refine ⟨k+2,?_⟩
  filter_upwards [hk,index_ge hu,slow_of_limit hu hl 1 one_pos] with n hpow hn hm
  have hp : 0 < (n:ℝ) := by linarith
  rw [Real.rpow_one, abs_div,abs_of_pos hp,div_le_iff₀ hp,← sq] at hm
  refine ⟨hm.trans (pow_le_pow_right₀ hn (by omega)), R.q ^ R.delay (e n),
    supported_power hq _,?_, (R.p ^ R.delay (e n):ℕ) * (a n:ℤ),?_⟩
  · rw [Nat.cast_pow]
    exact hpow.trans (pow_le_pow_right₀ hn (by omega))
  · have hq' := R.hq
    rw [scale, Int.cast_mul, Int.cast_natCast,Nat.cast_pow,Nat.cast_pow,div_pow]
    field_simp

end Ray

end OddZeta.FreeStarts
end

#lint+ docBlameThm
