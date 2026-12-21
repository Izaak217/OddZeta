module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBoundaryRational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the two untwisted signs by quadratic conjugation · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset


namespace Boundary

variable {V P : Type} [AddCommGroup V] [Module ℂ V] (D : Places V P)

/-- The real part of the logarithm is unaltered by the rational Tate correction. -/
theorem real_log {x : ℂ} (hx : EndpointArgument x) :
    (D.log (D.v (1 - x))).re = Real.log ‖1 - x‖ := by
  obtain ⟨c, hc⟩ := D.lift hx
  have hr := congrArg Complex.re hc
  have hz : (c * tau : ℂ).re = 0 := by
    rw [tau, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_ratCast,
      ← mul_assoc, ← Complex.ofReal_mul]
    simp
  rw [Complex.log_re, Complex.add_re, hz, add_zero] at hr
  exact hr.symm

/-- Relate the quadratic factors to the two marked logarithms of the disk arguments. -/
theorem factor (q : Nat.Primes) (u : ℂ) (hu : u ^ 2 = 1) :
    D.v ((Real.sqrt q.val : ℂ) - u) =
      D.v (Real.sqrt q.val : ℂ) + D.v (1 - radial q.val 2 * u) := by
  obtain ⟨s, hs, _⟩ := phaseRoot_unique (0 : ZMod 1)
    (hu.trans (AddChar.map_zero_eq_one _).symm)
  rw [← hs]
  exact (IsBracket.endpoint D.bracket q.property.one_lt _ _).2

/-- The anti-invariant class cannot vanish. The two real logarithms have strictly
different values, independently of all complex branch choices. -/
theorem difference_ne (q : Nat.Primes) : difference D q ≠ 0 := by
  intro he
  have ha (u : ℂ) (hu : u ^ 2 = 1) : EndpointArgument (radial q.val 2 * u) :=
    ⟨q.val, q.property, u, ⟨2, by decide, hu⟩, rfl⟩
  rw [difference, sub_eq_zero, ← sub_neg_eq_add,
    factor D q 1 (one_pow 2), factor D q (-1) (by norm_num)] at he
  have ht := congrArg (fun v => (D.log v).re) (add_left_cancel he)
  change (D.log (D.v (1 - radial q.val 2 * 1))).re =
    (D.log (D.v (1 - radial q.val 2 * -1))).re at ht
  have hp : (1 : ℝ) < q.val := by exact_mod_cast q.property.one_lt
  have hr : 1 < Real.sqrt q.val := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hp
  have hr0 : 0 < Real.sqrt q.val := zero_lt_one.trans hr
  have h1 : 0 < 1 - (Real.sqrt q.val)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  have h2 : 0 < 1 + (Real.sqrt q.val)⁻¹ := by positivity
  rw [real_log D (ha 1 (one_pow 2)), real_log D (ha (-1) (by norm_num)), radial_two,
    mul_one, mul_neg_one, sub_neg_eq_add, ← Complex.ofReal_inv, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg h1.le, Real.norm_of_nonneg h2.le] at ht
  exact (Real.log_lt_log h1 (by have := inv_pos.mpr hr0; linarith :
    1 - (Real.sqrt q.val)⁻¹ < 1 + (Real.sqrt q.val)⁻¹)).ne ht

/-- The action needed from the nonidentity embedding of the real quadratic field.
It acts on elements inside the brackets, before scalar extension. -/
def Conjugates (q : Nat.Primes) : Prop :=
  ∃ S : V →ₗ[ℂ] V, S (D.v (q.val : ℂ)) = D.v (q.val : ℂ) ∧
    S (D.v ((Real.sqrt q.val : ℂ) - 1)) = D.v ((Real.sqrt q.val : ℂ) + 1) ∧
    S (D.v ((Real.sqrt q.val : ℂ) + 1)) = D.v ((Real.sqrt q.val : ℂ) - 1)

/-- At 2 a dummy vector stands in the position of the discarded zero vector.
Only the independent pair is used, and the dummy coordinate is never selected. -/
def pair (q : Nat.Primes) : Fin 2 → V :=
  ![D.removePrime q (difference D q),
    if q.val = 2 then D.v (q.val : ℂ) else D.removePrime q (total D q)]

/-- Quadratic conjugation separates the half shift from every invariant line. -/
theorem pair_independent (q : Nat.Primes) (hc : Conjugates D q) :
    LinearIndependent ℂ (pair D q) := by
  obtain ⟨S, hp, hu, hv⟩ := hc
  have hs : S (pair D q 1) = pair D q 1 := by
    change S (if q.val = 2 then D.v (q.val : ℂ) else D.removePrime q (total D q)) =
      (if q.val = 2 then D.v (q.val : ℂ) else D.removePrime q (total D q))
    split
    · exact hp
    · rw [Places.removePrime, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_sub, map_smul, hp]
      have ht : S (total D q) = total D q := by rw [total, map_add, hu, hv, add_comm]
      rw [ht]
  have hd : S (pair D q 0) ≠ pair D q 0 := by
    intro he
    change S (D.removePrime q (difference D q)) = D.removePrime q (difference D q) at he
    rw [Places.removePrime, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, map_sub, map_smul, hp] at he
    have ht : S (difference D q) = -(difference D q) := by
      rw [difference, map_sub, hu, hv, neg_sub]
    rw [ht, sub_left_inj] at he
    exact smul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (difference_ne D q) (by
      rw [two_smul, ← neg_eq_iff_add_eq_zero]
      exact he)
  rw [linearIndependent_fin2]
  constructor
  · change (if q.val = 2 then D.v (q.val : ℂ) else D.removePrime q (total D q)) ≠ 0
    split
    · intro he
      have ht := D.gauge_prime q q
      rw [he, map_zero, ite_eq_left rfl] at ht
      exact zero_ne_one ht
    · rw [total_eq]
      exact rational_ne D q (by assumption)
  · intro a ha
    apply hd
    rw [← ha, map_smul, hs]

end Boundary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
