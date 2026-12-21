module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveObstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime-to-level isolation below a maximal conductor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {e m ℓ Q M n : ℕ} [NeZero e] [NeZero Q] {V : Type} [AddCommGroup V] [Module ℂ V]
    {J : Finset Index} {v : ℂ → V}

/-- A local prime avoiding the doubled order also avoids the whole
level when the remaining cofactor divides four. Thus all signs can be
separated without any maximality assumption on the tested order. -/
theorem suborder_test (hQ : Q = e * (2 * M)) (v : ℂ → V) (q : Nat.Primes)
    (w : ZMod Q → ℂ) (hm : 0 < m) (hM : M ∣ 4 * m)
    (b : ZMod Q) (hw : w b ≠ 0) (ho : labelOrder (2 * e) b = m)
    (h : AtSign v q e m ℓ b) :
    PrimitiveTest e (2 * M) ((q.val ^ m - 1).factorization ℓ) (e.factorization ℓ)
      w (fun i => v (1 - radial q.val (2 * e) * stdAddChar i)) ⊥ := by
  obtain ⟨A, L, hq, hℓ, hred, hL⟩ := h
  let t := radial q.val (2 * e)
  have ht : Radical t := radial_radical _ _
  have hu : A.v t = 0 := radial_unit q _ A hq
  have hn : (t * stdAddChar b) ^ e ≠ 1 := by
    rw [mul_pow]
    exact (ht.pow (NeZero.pos e)).mul_ne (NeZero.pos Q)
      (by rw [← pow_mul, Nat.mul_comm, pow_mul, phase_pow_period, one_pow])
  have hc : A.v (1 - (t * stdAddChar b) ^ e) = (q.val ^ m - 1).factorization ℓ := by
    rw [mul_pow]
    exact sign_depth q A hu hm hℓ b ho hred
  refine ⟨b, L, A.values (mul_ne_zero ht.1 (phase_nonzero b)) (A.phase_unit ht.1 hu b)
    hn hc, hw, ?_, ?_, ?_⟩
  · intro y hy
    rw [show y = 0 from hy, map_zero]
  · intro j
    rw [hL, orbit_phase hQ, ← mul_assoc]
    rfl
  · intro i _ hne
    rw [hL, Complex.ofReal_eq_zero]
    by_contra hv
    have hi0 := mul_ne_zero ht.1 (phase_nonzero i)
    have hiu := A.phase_unit ht.1 hu i
    have hclose := A.close_pow hi0 hiu (A.close_of_nonzero hi0 hiu hv) e
    rw [mul_pow, ← label] at hclose
    have hl : ¬ℓ ∣ 2 * M := by
      intro hd
      have he : ℓ ∣ 2 * (2 * (2 * m)) := by
        rw [show 2 * (2 * (2 * m)) = 2 * (4 * m) by ring]
        exact hd.trans (Nat.mul_dvd_mul_left 2 hM)
      rcases A.prime.dvd_mul.mp he with h | h
      · exact hℓ (dvd_mul_of_dvd_left h _)
      rcases A.prime.dvd_mul.mp h with h | h
      · exact hℓ (dvd_mul_of_dvd_left h _)
      · exact hℓ h
    have hp : 0 < 2 * M := Nat.pos_of_ne_zero fun h =>
      NeZero.ne Q (by rw [hQ,h,mul_zero])
    have hd (a : ZMod Q) : label e a ^ (2 * M) = 1 := by
      rw [label, ← pow_mul, ← hQ, phase_pow_period]
    apply hne
    exact (same_label hQ b i).mp (A.unique_close (pow_ne_zero e ht.1)
      (by rw [A.pow ht.1, hu, mul_zero]) hp hl (hd i) (hd b) hclose hred)



namespace Failure

variable (R : Failure J v)

/-- Every local exponent at such a suborder is bounded by the
corresponding period exponent. -/
theorem suborder_exponent (hm : 0 < m) (hM : R.M ∣ 4 * m)
    (b : ZMod R.Q) (hw : R.B.w b ≠ 0) (ho : labelOrder (2 * R.e) b = m)
    (h : Available v R.q R.e m ℓ b) :
    (R.q.val ^ m - 1).factorization ℓ ≤ R.e.factorization ℓ := by
  obtain ⟨χ, hi, hc⟩ := R.B.eigen
  apply local_exponent R.B.full' χ hi R.B.w hc (R.B.point v) ⊥ (show _ = 0 from R.relation)
  rcases h with h | ⟨a, d, hn, ha, hd, hua, hud⟩
  · exact suborder_test R.B.full' v R.q R.B.w hm hM b hw ho h
  · rcases R.B.surviving b a d hw ha hd hn with ha' | hd'
    · exact suborder_test R.B.full' v R.q R.B.w hm hM a ha' (ha.1.trans ho) hua
    · exact suborder_test R.B.full' v R.q R.B.w hm hM d hd' (hd.1.trans ho) hud

/-- The full chosen primitive divisor divides the rotation period. -/
theorem suborder_divides (hm : 0 < m) (hM : R.M ∣ 4 * m)
    (b : ZMod R.Q) (hw : R.B.w b ≠ 0) (ho : labelOrder (2 * R.e) b = m)
    (hn : Divisor R.q m n) (h : ∀ ℓ ∈ n.primeFactors, Available v R.q R.e m ℓ b) : n ∣ R.e := by
  have hn' := (lt_trans zero_lt_one hn.nontrivial).ne'
  have hp := Nat.sub_pos_of_lt (one_lt_pow₀ R.q.property.one_lt hm.ne')
  apply (Nat.factorization_le_iff_dvd hn' (NeZero.ne R.e)).mp
  intro ℓ
  by_cases hℓ : ℓ ∈ n.primeFactors
  · exact ((Nat.factorization_le_iff_dvd hn' hp.ne').mpr hn.divides ℓ).trans
      (R.suborder_exponent hm hM b hw ho (h ℓ hℓ))
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hℓ
    rw [hℓ]
    exact Nat.zero_le _

/-- A nontrivial primitive conductor dividing the level with cofactor
dividing four must contribute a common prime divisor of the period
and the corresponding cyclotomic numerator. -/
theorem shared_factor (A : Supply J v) (i : R.I) (hm : 3 ≤ (R.x i).f)
    (hM : R.M ∣ 4 * (R.x i).f) : ¬(R.q.val ^ (R.x i).f - 1).Coprime R.e := by
  let m := (R.x i).f
  have he : (R.x i).period = R.e :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (R.B.level i)
  have hn : ¬(R.x i).Endpoint := fun h =>
    R.B.period.ne (by rw [← he, (R.x i).period_one.mpr h])
  have hs : m ∈ orders (2 * R.e) R.B.w := by rw [R.B.orders_eq]; exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨b,hb,ho⟩ := mem_orders.mp hs
  have ht := A (R.x i) (R.B.source i) hn hm R.Q b
  rw [he, R.B.prime i] at ht
  obtain ⟨n,hd,_,hu⟩ := ht ho
  have hd' := R.suborder_divides (by omega : 0 < (R.x i).f) hM b hb ho hd hu
  intro hc
  have h1 : n ∣ 1 := by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd hd.divides hd'
  exact hd.nontrivial.ne (Nat.eq_one_of_dvd_one h1).symm

end Failure

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
