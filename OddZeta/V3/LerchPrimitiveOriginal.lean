module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering the phase symmetry of the original coefficients · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {e L Q d : ℕ} [NeZero e] [NeZero Q] [NeZero L] {q : Nat.Primes}

/-- A positive-sign transformation fixed at every possible maximum. -/
def Fixed (p e L d : ℕ) : Prop :=
  Transport p e L d false ∧ (d : ZMod (2 * e)) = 1 ∧
  ∀ r : ZMod L, 8 * e < 25 * r.val.gcd L →
    (3 ≤ p → 3 * e < 8 * r.val.gcd L) → r * (d : ZMod L) = r

/-- Every test of a fixed positive-sign transformation is finite. -/
instance (p e L d : ℕ) [NeZero L] : Decidable (Fixed p e L d) := by
  unfold Fixed Transport
  infer_instance

namespace Chart.Solution

variable {C : Chart e L Q} (S : C.Solution q)

/-- A short-table symmetry of the Fourier array also acts on the
coefficient array before Fourier transformation. -/
theorem original (h : Fixed q.val e L d) (b : ZMod Q) :
    S.w (b * (d : ZMod Q)) = S.w b := by
  obtain ⟨u, _, hu, _, _⟩ := h.1.signed C.full
  have he := h.1.2.2.2.2.1
  have hw : S.w - moved S.w u 0 = 0 := by
    apply W_inj
    intro v
    rw [W_sub, W_moved, AddChar.map_zero_eq_one, one_pow, one_mul, hu]
    have ht : C.first ((d : ZMod Q) * v) = C.first v := by
      rw [map_mul, map_natCast, he, one_mul]
    by_cases hf : C.first v = C.s
    · rw [S.value hf, S.value (ht.trans hf), map_mul, map_natCast, mul_comm]
      have ha := S.symmetry h.1 (fun r h₁ h₂ => ⟨one_pow _, h.2.2 r h₁ h₂⟩) (C.last v)
      rw [show scalar false = 1 from rfl, one_pow, one_mul] at ha
      exact sub_eq_zero.mpr ha
    · have hn : W S.w v = 0 := Classical.byContradiction fun hn => hf (S.active hn)
      have hn' : W S.w ((d : ZMod Q) * v) = 0 :=
        Classical.byContradiction fun hn => hf (ht.symm.trans (S.active hn))
      rw [hn,hn',sub_zero]
  have ht := congrFun (sub_eq_zero.mp hw) (affine u 0 b)
  rw [moved, Function.comp_apply, Equiv.symm_apply_apply] at ht
  change S.w (b * u.val + 0) = _ at ht
  rwa [add_zero, hu] at ht

end Chart.Solution

variable {N M : ℕ} [NeZero N]

/-- A scalar acting trivially modulo the rotation order fixes each
individual rotation. -/
theorem rotation_fixed (hQ : Q = N * M) (hd : (d : ZMod N) = 1) :
    (M : ZMod Q) * (d : ZMod Q) = M := by
  have ht := congrArg (fun i : ZMod N => stdAddChar i) hd
  apply injective_stdAddChar
  rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, rotation_generator hQ,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  exact ht

/-- A phase symmetry fixing rotations preserves every projected array. -/
theorem component_fixed (hQ : Q = N * M) (w : ZMod Q → ℂ)
    (hw : ∀ b, w (b * (d : ZMod Q)) = w b)
    (hd : (d : ZMod N) = 1) (s : ZMod N) (b : ZMod Q) :
    component M w s (b * (d : ZMod Q)) = component M w s b := by
  have ht (j : ZMod N) : orbitPoint M (b * (d : ZMod Q)) j =
      orbitPoint M b j * (d : ZMod Q) := by
    rw [orbitPoint, orbitPoint, add_mul, mul_right_comm (M : ZMod Q), rotation_fixed hQ hd]
  simp only [component, ht, hw]

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
