module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchOrdinaryRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Archimedean evaluations on the ordinary radical classes · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset
open scoped Classical


namespace Ordinary

variable {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}
    {N e : ℕ} [NeZero N]

/-- For each complex embedding, the logarithm of the absolute value evaluated
on algebraic units extends linearly on the bracket space. -/
def Archimedean (D : Places V P) : Prop :=
  ∀ g : Gamma, ∃ L : Module.Dual ℂ V,
    ∀ x : AlgNumbers, x ≠ 0 → L (D.v (x : ℂ)) = (Real.log ‖(g x : ℂ)‖ : ℂ)

/-- Untwisted complementary class on the whole radical circle. -/
def circle (v : ℂ → V) (p N : ℕ) [NeZero N] (h : ℕ) : V :=
  ∑ j : ZMod N, (ZMod.stdAddChar j ^ h)⁻¹ •
    v (1 - radial p N * ZMod.stdAddChar j)

omit [Module ℂ V] in
/-- Changing the initial lift of the unique trivial phase does not change a sum. -/
theorem trivial_sum (j : ZMod 1) (f : ℂ → V) :
    (∑ r : ZMod N, f (phaseRoot j r)) = ∑ r : ZMod N, f (ZMod.stdAddChar r) := by
  have hh (r : ZMod N) : phaseRoot j r ^ N = 1 := by
    rw [phaseRoot_pow, Subsingleton.elim j 0, AddChar.map_zero_eq_one]
  choose u hu using fun r => (phase_unique (hh r)).exists
  have hi : Function.Injective u := by
    intro r s he
    have h : phaseRoot j r = phaseRoot j s := by rw [← hu, ← hu, he]
    exact (phaseRoot_unique j (phaseRoot_pow j s)).unique h rfl
  let b := Equiv.ofBijective u ((Fintype.bijective_iff_injective_and_card u).mpr ⟨hi, rfl⟩)
  conv_rhs => rw [← Equiv.sum_comp b]
  exact sum_congr rfl fun r _ => congrArg f (hu r).symm

/-- Actual analytic indexing agrees with the untwisted class on the full circle. -/
theorem base_circle (v : ℂ → V) (i : Index) (hf : i.f = 1) :
    i.baseClass v = circle v i.p i.level i.h := by
  rcases i with ⟨p, k, a, m, χ, hp, hk, ha, ha', hm, hχ⟩
  change m = 1 at hf
  subst m
  rw [Index.baseClass, Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [Boundary.coefficient_trivial, one_mul, Index.radical]
  exact trivial_sum _ (fun z => (z ^ (2 * a).num.toNat)⁻¹ • v (1 - radial p (2 * (2 * a).den) * z))

/-- The negative of an ordinary logarithmic absolute value agrees on each factor
with the single-argument function entering the Fourier calculation. -/
theorem Archimedean.test (H : Archimedean D) (q : Nat.Primes) (N : ℕ) [NeZero N]
    (g : Gamma) : ∃ L : Module.Dual ℂ V, ∀ j : ZMod N,
      L (D.v (1 - radial q.val N * ZMod.stdAddChar j)) =
        logValue (g (rad q.val N * ph j)) := by
  obtain ⟨L, hL⟩ := H g
  refine ⟨-L, fun j => ?_⟩
  have hz : 1 - rad q.val N * ph j ≠ 0 := by
    intro he
    have hs : 1 - radial q.val N * ZMod.stdAddChar j = 0 := congrArg Subtype.val he
    have ht : ‖radial q.val N * ZMod.stdAddChar j‖ < 1 := by
      rw [norm_mul, phase_norm, mul_one]
      exact radial_norm_lt_one q.property.one_lt _
    rw [← sub_eq_zero.mp hs, norm_one] at ht
    exact (lt_irrefl _ ht)
  have ht := hL _ hz
  rw [map_sub, map_one] at ht
  exact congrArg Neg.neg ht

/-- The scalar resulting from the inverse action on the Fourier character. -/
theorem inverse_weight (u : ZMod N ≃ ZMod N) (d h : ℕ) (δ : AlgNumbers)
    (hz : (δ : ℂ) ≠ 0) (hu : ∀ j, ph (u j) ^ d = δ * ph j) (j : ZMod N) :
    (ZMod.stdAddChar j ^ h)⁻¹ =
      (δ : ℂ) ^ h * (ZMod.stdAddChar (u j) ^ (d * h))⁻¹ := by
  have he : ZMod.stdAddChar (u j) ^ d = (δ : ℂ) * ZMod.stdAddChar j :=
    congrArg Subtype.val (hu j)
  rw [pow_mul, he, mul_pow, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ hz)]

/-- At one prime and even level two archimedean evaluations have opposite signs
between the paired frequencies. Their absolute coefficients are the actual positive
logarithmic Fourier sums. -/
theorem Archimedean.pair (H : Archimedean D) (q : Nat.Primes) (hN : N = 2 * e) :
    ∃ (L R : Module.Dual ℂ V) (d : ℕ) (δ : ℂ), δ ≠ 0 ∧ δ ^ e = -1 ∧
      ∀ h : ℕ, L (circle D.v q.val N h) = logSum q.val N h ∧
        R (circle D.v q.val N h) = δ ^ h * logSum q.val N (d * h) := by
  obtain ⟨g, u, d, δ, hδ, hg, hu⟩ := shifted_circle q hN
  obtain ⟨L, hL⟩ := H.test q N 1
  obtain ⟨R, hR⟩ := H.test q N g
  have he : (δ : ℂ) ^ e = -1 := congrArg Subtype.val hδ
  have hz : (δ : ℂ) ≠ 0 := by
    intro h0
    have hn := NeZero.pos N
    rw [h0, zero_pow (by omega : e ≠ 0)] at he
    exact (neg_ne_zero.mpr one_ne_zero) he.symm
  refine ⟨L, R, d, δ, hz, he, fun h => ⟨?_, ?_⟩⟩
  · simp only [circle, logSum, map_sum, map_smul, hL, smul_eq_mul]
    rfl
  · rw [circle, map_sum, logSum, mul_sum]
    conv_rhs => rw [← Equiv.sum_comp u]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, hR, hg, inverse_weight u d h δ hz hu, mul_assoc]
    rfl

end Ordinary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
