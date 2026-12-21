module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingRowRank
public import OddZeta.V3.LerchRotationRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common phase level for primitive characters of varying conductors · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {m N M Q : ℕ} [NeZero m] [NeZero N] [NeZero Q] {I V : Type} [Fintype I]
    [AddCommGroup V] [Module ℂ V]

/-- The Fourier coefficient at a complex phase, extended by zero away
from the character's own conductor. -/
def packet (i : Index) (z : ℂ) : ℂ :=
  ∑ j : ZMod i.f, if z = stdAddChar j then coefficients i.f i.χ j else 0

/-- The phase of a unit residue has the exact displayed order. -/
theorem order_phase (j : ZMod m) (hj : IsUnit j) : orderOf (stdAddChar j) = m := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (phase_pow_period j))
  rw [← ZMod.natCast_eq_zero_iff]
  apply hj.mul_left_inj.mp
  rw [zero_mul]
  apply ZMod.injective_stdAddChar
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, pow_orderOf_eq_one, AddChar.map_zero_eq_one]

/-- A primitive character can contribute only at phases of its exact conductor. -/
theorem packet_support (i : Index) (z : ℂ) (hz : orderOf z ≠ i.f) : packet i z = 0 := by
  apply sum_eq_zero
  intro j _
  split
  · rename_i h
    exact Boundary.primitive_support i.prim j
      (fun hu => hz (h ▸ order_phase j hu))
  · rfl

/-- On the exact conductor the packet is the ordinary normalized DFT. -/
theorem packet_phase (i : Index) (hi : i.f = m) (j : ZMod m) :
    packet i (stdAddChar j) = coefficients m (i.atLevel hi) j := by
  subst m
  rw [packet, sum_eq_single j]
  · rw [ite_eq_left rfl]
    rfl
  · intro u _ hu
    rw [ite_eq_right (fun h => hu (injective_stdAddChar h.symm))]
  · simp

/-- An individual weight at the common level. The sign of the lift remains
visible in the last factor. -/
def weight (N : ℕ) (i : Index) (b : ZMod Q) : ℂ :=
  packet i (label N b) * (stdAddChar b ^ i.h)⁻¹

/-- The total weight in an arbitrary finite relation of primitive twists. -/
def total (N : ℕ) (x : I → Index) (c : I → ℂ) (b : ZMod Q) : ℂ :=
  ∑ i, c i * weight N (x i) b

/-- Each weight is the linear combination of the full phase-fiber weights. -/
theorem weight_sum (N : ℕ) (i : Index) (b : ZMod Q) :
    weight N i b = ∑ j : ZMod i.f,
      coefficients i.f i.χ j * phaseWeight N i.h (stdAddChar j) b := by
  rw [weight, packet, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [phaseWeight]
  split <;> simp

/-- Elementary conversion of one actual first class to a sum over the full
circle. No coefficient from a different lift or shift is introduced. -/
theorem class_sum (hQ : Q = N * M) (v : ℂ → V) (i : Index) (p : ℕ)
    (hp : i.p = p) (hl : i.level = N) (hf : i.f ∣ M) :
    i.baseClass v = ∑ b : ZMod Q, weight N i b • v (1 - radial p N * stdAddChar b) := by
  subst p N
  simp_rw [weight_sum, sum_smul, mul_smul]
  rw [Index.baseClass, Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hj : stdAddChar j ^ M = 1 := by
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (phase_pow_period j)).trans hf)
  rw [← Finset.smul_sum, show (∑ b : ZMod Q, phaseWeight i.level i.h (stdAddChar j) b •
    v (1 - radial i.p i.level * stdAddChar b)) =
      row i.level i.h (liftPhase i.level j) (radial i.p i.level) v from
        phaseRow_eq hQ i.h hj (liftPhase_pow i.level j) _ v]
  simp only [row, phaseRoot, Index.radical, Finset.smul_sum, mul_smul]

/-- Exact expansion of the relation in individual complementary classes. -/
theorem total_sum (hQ : Q = N * M) (v : ℂ → V) (x : I → Index) (c : I → ℂ)
    (p : ℕ) (hp : ∀ i, (x i).p = p) (hl : ∀ i, (x i).level = N)
    (hf : ∀ i, (x i).f ∣ M) :
    (∑ b : ZMod Q, total N x c b • v (1 - radial p N * stdAddChar b)) =
      ∑ i, c i • (x i).baseClass v := by
  simp_rw [fun i => class_sum hQ v (x i) p (hp i) (hl i) (hf i),
    total, sum_smul, mul_smul, Finset.smul_sum]
  rw [sum_comm]


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
