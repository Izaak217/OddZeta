module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchConcrete
import Mathlib.Tactic.Ring

/-! # Removing the analytic scales from the residual arithmetic inputs · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped Classical
open Symbols

variable {I V P U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

namespace Index

variable (i : Index)

/-- The nonzero common coefficient multiplying the basic complementary class. -/
def scale : ℂ := -((i.level : ℂ) ^ (i.k - 1) * (radial i.p i.level ^ i.h)⁻¹)

/-- The scale never changes a rank. -/
theorem scale_ne_zero : i.scale ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (NeZero.ne _))
    (inv_ne_zero (pow_ne_zero _ (radial_ne_zero i.hp.one_lt _))))

/-- The complementary class in the rotation calculation. The order of the series
does not appear in this formula. -/
def baseClass (v : ℂ → V) : V :=
  ∑ b : i.Phases, (coefficients i.f i.χ b.1 * (phaseRoot b.1 b.2 ^ i.h)⁻¹) •
    v (1 - i.radical b)

/-- Off the exceptional tower the first class has the exact common coefficient. -/
theorem firstClass_eq (v : ℂ → V) (hi : ¬i.Special) :
    i.firstClass v = i.scale • i.baseClass v := by
  rw [firstClass, sample, ite_eq_right hi, baseClass, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [scale, scalar, neg_smul, smul_neg, mul_smul]

/-- Endpoint comparison at all orders outside the marked exceptional tower. -/
theorem firstClass_endpoint (v : ℂ → V) (hi : ¬i.Special) (he : i.Endpoint) :
    i.firstClass v = i.scale •
      ∑ j : ZMod i.f, ∑ r : ZMod 2, (coefficients i.f i.χ j * (phaseRoot j r ^ i.h)⁻¹) •
        v (1 - radial i.p 2 * phaseRoot j r) := by
  let row (Q : ℕ) [NeZero Q] :=
    ∑ j : ZMod i.f, ∑ r : ZMod Q, (coefficients i.f i.χ j * (phaseRoot j r ^ i.h)⁻¹) •
      v (1 - radial i.p Q * phaseRoot j r)
  have ht (Q : ℕ) [NeZero Q] (hQ : Q = 2) : row Q = row 2 := by subst Q; rfl
  rw [i.firstClass_eq v hi, baseClass, Fintype.sum_prod_type]
  exact congrArg (fun x => i.scale • x) (ht _ (i.endpoint_data he).1)

/-- The class for a nonendpoint commutes with any linear projection. -/
theorem map_firstClass (v : ℂ → V) (L : V →ₗ[ℂ] U) :
    L (i.firstClass v) = i.firstClass (L ∘ v) := by
  rw [firstClass, firstClass, map_sample]
  simp only [Function.comp_def, map_neg]

end Index

/-- Nonzero scalings of the selected entries preserve their independence. -/
theorem scale_independent {f : I → V} (hf : LinearIndependent ℂ f)
    (a : I → ℂ) (ha : ∀ i, a i ≠ 0) :
    LinearIndependent ℂ (fun i => a i • f i) :=
  hf.units_smul (fun i => Units.mk0 (a i) (ha i))

namespace Places

variable (D : Places V P)

/-- Remove the prime direction before comparing endpoint classes. -/
def removePrime (q : Nat.Primes) : V →ₗ[ℂ] V :=
  LinearMap.id - (D.gauge q).smulRight (D.v (q.val : ℂ))

/-- The designated prime class is killed by this projection. -/
theorem removePrime_prime (q : Nat.Primes) :
    D.removePrime q (D.v (q.val : ℂ)) = 0 := by
  rw [removePrime, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    D.gauge_prime, ite_eq_left rfl, one_smul, sub_self]

/-- Half of the prime class is killed as well. -/
theorem removePrime_sqrt (q : Nat.Primes) :
    D.removePrime q (D.v (Real.sqrt q.val : ℂ)) = 0 := by
  have he := D.removePrime_prime q
  rw [IsBracket.sqrt D.bracket q.property.one_lt, map_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

/-- The elementary endpoint class used by the sign and conductor calculation. -/
def endpointBase (i : Index) : V :=
  D.removePrime i.prime (endpointClass D.v i.p i.h i.χ)

/-- Modulo the rational prime, the logarithmic and endpoint presentations coincide,
at every weight where the ordinary symbol is used. -/
theorem complementary_endpoint (i : Index) (hi : ¬i.Special) (he : i.Endpoint) :
    D.complementary i = i.scale • D.endpointBase i := by
  change D.removePrime i.prime (i.firstClass D.v) = _
  rw [i.firstClass_endpoint D.v hi he, map_smul, endpointBase, endpointClass]
  simp only [map_sum, map_smul]
  have hh (j : ZMod i.f) (r : ZMod 2) :
      D.removePrime i.prime (D.v ((Real.sqrt i.p : ℂ) - phaseRoot j r)) =
        D.removePrime i.prime (D.v (1 - radial i.p 2 * phaseRoot j r)) := by
    rw [(IsBracket.endpoint D.bracket i.hp.one_lt j r).2, map_add]
    exact (congrArg (fun y => y + _) (D.removePrime_sqrt i.prime)).trans (zero_add _)
  simp only [hh]

/-- In the quotient by the abelian subspace every rational prime vanishes. -/
theorem projected_prime {L : V →ₗ[ℂ] U} (hL : ∀ z ∈ D.space, L z = 0) (i : Index) :
    L (D.v (i.p : ℂ)) = 0 := hL _ (D.primes i.prime)

/-- Either square root of a phase gives zero positive step in the same quotient. -/
theorem projected_argument {L : V →ₗ[ℂ] U} (hL : ∀ z ∈ D.space, L z = 0)
    {x : ℂ} (hx : EndpointArgument x) : L (D.v x) = 0 := by
  obtain ⟨p, hp, η, ⟨n, hn, hη⟩, rfl⟩ := hx
  have : NeZero n := ⟨hn.ne'⟩
  have h : η ^ (2 * n) = 1 := by rw [Nat.mul_comm, pow_mul, hη, one_pow]
  obtain ⟨b, hb, _⟩ := (phaseRoot_complete (N := n) (Q := 2)).mp h
  have he := IsBracket.endpoint D.bracket hp.one_lt b.1 b.2
  have hs : L (D.v (p : ℂ)) = 0 := hL _ (D.primes ⟨p, hp⟩)
  rw [IsBracket.sqrt D.bracket hp.one_lt, map_smul] at hs
  rw [← hb, he.1, map_neg, (smul_eq_zero.mp hs).resolve_left (by norm_num), neg_zero]

/-- The projection modulo a prime changes nothing after the abelian quotient. -/
theorem projected_complement {L : V →ₗ[ℂ] U} (hL : ∀ z ∈ D.space, L z = 0) (i : Index) :
    L (D.complementary i) = L (i.firstClass D.v) := by
  rw [complementary, map_sub, map_smul, D.projected_prime hL i, smul_zero, sub_zero]

/-- Complementary classes from the two endpoints vanish in the nonabelian quotient. -/
theorem projected_endpoint {L : V →ₗ[ℂ] U} (hL : ∀ z ∈ D.space, L z = 0)
    (i : Index) (hi : ¬i.Special) (he : i.Endpoint) : L (D.complementary i) = 0 := by
  rw [D.projected_complement hL, i.firstClass_endpoint D.v hi he, map_smul]
  have h (j : ZMod i.f) (r : ZMod 2) :
      L (D.v (1 - radial i.p 2 * phaseRoot j r)) = 0 :=
    hL _ (D.arguments (i.argument_mem (j, r)))
  simp only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]

end Places

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
