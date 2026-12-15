module

import Batteries.Tactic.Lint
public import OddZeta.UnitRestricted
public import OddZeta.GraphSieveScale
public import OddZeta.PrimitiveUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.UnitLoss · v0.3.1

Explicit controls for a varying squarefree base. The product over excluded
primes is bounded below uniformly in the choice of the excluded primes.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve.Units

open Finset Filter
open scoped Topology

open Curve Asym

/-- The squarefree base has exactly two divisor choices per prime. -/
theorem choices_base (S : Finset Nat.Primes) : (primeBase S).divisors.card = 2^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [primeBase]
  | @insert p S hp ih =>
    have hc := (Curve.Plane.prime_coprime S p).mpr hp
    have he : primeBase (insert p S) = p.val * primeBase S := prod_insert hp
    rw [he,hc.card_divisors_mul,p.2.divisors,card_insert_of_notMem hp,ih,pow_succ']
    simp [Ne.symm p.2.ne_one]

/-- The reciprocal local density is bounded by the divisor count. -/
theorem inverse_le (S : Finset Nat.Primes) :
    1 ≤ ((primeBase S).divisors.card:ℝ) * partDensity S := by
  classical
  rw [choices_base,Nat.cast_pow,Nat.cast_ofNat,partDensity,← prod_const
    (s := S),← prod_mul_distrib]
  have he : (∏ _p ∈ S, (1:ℝ)) ≤ ∏ p ∈ S, 2 * (1-(p.val:ℝ)⁻¹) := by
    refine prod_le_prod₀ (fun _ _ => zero_le_one) fun p _ => ?_
    have h2 : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    have h3 : (p.val:ℝ)⁻¹ ≤ 1/2 := by rw [← one_div]; exact one_div_le_one_div_of_le two_pos h2
    linarith
  simpa using he

/-- A finite number of small primes accounts for the entire constant. -/
theorem divisor_bound {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ S : Finset Nat.Primes,
      ((primeBase S).divisors.card:ℝ) ≤ K * (primeBase S:ℝ)^η := by
  classical
  have hlim : Tendsto (fun p : ℕ => (p:ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop 2))
  refine ⟨(2:ℝ)^N,by positivity,fun S => ?_⟩
  let small := fun S : Finset Nat.Primes => S.filter (fun p => p.val < N)
  have hs (T : Finset Nat.Primes) :
      (2:ℝ)^T.card ≤ 2^(small T).card * (primeBase T:ℝ)^η := by
    induction T using Finset.induction_on with
    | empty => simp [small,primeBase]
    | @insert p T hp ih =>
      have he : primeBase (insert p T) = p.val * primeBase T := prod_insert hp
      have ht := Nat.cast_pos (α := ℝ) |>.mpr (primeBase_pos T)
      have hv := Nat.cast_pos (α := ℝ) |>.mpr p.2.pos
      rw [he,Nat.cast_mul, Real.mul_rpow hv.le ht.le,card_insert_of_notMem hp,pow_succ']
      by_cases hk : p.val < N
      · have hm : small (insert p T) = insert p (small T) := by simp [small,filter_insert,hk]
        have hnot : p ∉ small T := fun h => hp (mem_filter.mp h).1
        rw [hm,card_insert_of_notMem hnot,pow_succ']
        have h1 := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ p.val from p.2.pos) :
          (1:ℝ) ≤ p.val) hη.le
        exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans (by
          nlinarith only [mul_le_mul_of_nonneg_right h1
            (show 0 ≤ (2:ℝ)*2^(small T).card*(primeBase T:ℝ)^η by positivity)])
      · have hm : small (insert p T) = small T := by simp [small,filter_insert,hk]
        rw [hm,mul_left_comm ((2:ℝ)^(small T).card)]
        exact mul_le_mul (hN p.val (le_of_not_gt hk)) ih (by positivity) (by positivity)
  have hs' : (small S).card ≤ N := by
    rw [← card_range N]
    exact card_le_card_of_injOn Subtype.val (fun _ h => mem_range.mpr (mem_filter.mp h).2)
      Subtype.val_injective.injOn
  rw [choices_base,Nat.cast_pow,Nat.cast_ofNat]
  exact (hs S).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two hs') (Real.rpow_nonneg (Nat.cast_nonneg _) _))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Finset (ι × ι)}

/-- Removing more local factors only increases the positive Euler product. -/
theorem uniform_graph (hG : ∀ e ∈ G, e.1 ≠ e.2) (S : Finset Nat.Primes) :
    graphFactor G ∅ ≤ graphFactor G S := by
  classical
  have hfin (P : Finset Nat.Primes) : graphFactor G ∅ ≤ good G P := by
    apply le_of_tendsto (good_tendsto hG ∅)
    let f := fun p : Nat.Primes => (⟨p,by simp⟩ : {r : Nat.Primes // r ∉ (∅:Finset Nat.Primes)})
    filter_upwards [eventually_ge_atTop (P.image f)] with T ht
    have hp : P ⊆ T.image Subtype.val := by
      intro p h
      exact mem_image.mpr ⟨f p, ht (mem_image.mpr ⟨p,h,rfl⟩),rfl⟩
    have hb : good G (T.image Subtype.val \ P) * good G P = good G (T.image Subtype.val) :=
      prod_sdiff hp
    rw [← hb]
    exact mul_le_of_le_one_left (prod_nonneg fun p _ => (sub_pos.mpr (delta_lt_one G p)).le)
      (good_le _ _)
  exact ge_of_tendsto (good_tendsto hG S) (Eventually.of_forall fun _ => hfin _)

end OddZeta.GraphSieve.Units
end

#lint+ docBlameThm
