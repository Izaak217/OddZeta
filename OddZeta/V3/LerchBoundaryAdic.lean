module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Endpoint readings from the primitive finite place · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Boundary

open Finset
open scoped Classical

open ZMod Ordinary Primitive Damping


variable {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}
    {q : Nat.Primes} {ℓ m f Q : ℕ} [NeZero m] [NeZero f] [NeZero Q]
    {z : ℂ} {b : ZMod Q}

/-- A single local linear functional selects exactly the specified algebraic
sign among the signs at all conductors up to m. -/
structure Reading (D : Places V P) (q : Nat.Primes) (m : ℕ) (z : ℂ) where
  /-- The complex-linear reading on brackets. -/
  L : Module.Dual ℂ V
  /-- The removed prime direction is annihilated. -/
  away : L (D.v (q.val : ℂ)) = 0
  /-- On these factors a nonzero reading singles out precisely the indicated sign. -/
  selective : ∀ {f : ℕ} [NeZero f], f ≤ m → ∀ j : ZMod f, ∀ s : ZMod 2,
    L (D.v ((Real.sqrt q.val : ℂ) - phaseRoot j s)) ≠ 0 ↔ phaseRoot j s = z

/-- Unequal phases remain distinct at a primitive prime, also across
all lower conductors. -/
theorem isolate (A : Adic ℓ) (hℓ : m < ℓ) (hq : ¬ℓ ∣ q.val)
    (hz : z ^ (2*m) = 1) (hc : A.Close (radial q.val 2 * z))
    (hf : f ≤ m) (j : ZMod f) (s : ZMod 2) :
    A.v (1 - radial q.val 2 * phaseRoot j s) ≠ 0 ↔ phaseRoot j s = z := by
  have ht := radial_ne_zero q.property.one_lt 2
  have hu := radial_unit q 2 A hq
  have hy : phaseRoot j s ^ (2 * f) = 1 := by rw [pow_mul,phaseRoot_pow,phase_pow_period]
  have hp := NeZero.pos f
  have hm := NeZero.pos m
  have ha := Boundary.phase_nonzero j s
  constructor
  · intro hv
    have hr := A.close_of_nonzero (mul_ne_zero ht ha)
      (by rw [A.mul ht ha,hu,A.root (NeZero.pos (2*f)) hy,zero_add]) hv
    refine A.unique_close ht hu (NeZero.pos (2*m*f)) ?_ ?_ ?_ hr hc
    · intro hd
      rcases A.prime.dvd_mul.mp hd with hd|hd
      · rcases A.prime.dvd_mul.mp hd with hd|hd
        · have := Nat.le_of_dvd (by decide : 0 < 2) hd
          have := A.prime.two_le
          have := Nat.odd_iff.mp A.odd
          omega
        · exact hℓ.not_ge (Nat.le_of_dvd hm hd)
      · exact hℓ.not_ge ((Nat.le_of_dvd hp hd).trans hf)
    · rw [show 2 * m * f = 2 * f * m by ring,pow_mul,hy,one_pow]
    · rw [pow_mul,hz,one_pow]
  · rintro rfl
    exact (hc.resolve_left ((radial_radical q 2).mul_ne (NeZero.pos (2*f)) hy)).ne'

/-- Construction of a functional at a chosen sign from the normalized
valuation and its extension to the bracket space. -/
theorem reading (F : FiniteReadings D.v) (A : Adic ℓ) (hℓ : m < ℓ)
    (hq : ¬ℓ ∣ q.val) (hz : z ^ (2*m) = 1) (hc : A.Close (radial q.val 2 * z)) :
    Nonempty (Reading D q m z) := by
  obtain ⟨L,hL⟩ := F A
  have hq' : L (D.v (q.val : ℂ)) = 0 := by
    have he := hL (q.val : AlgNumbers) (Nat.cast_ne_zero.mpr q.property.ne_zero)
    change L (D.v (q.val : ℂ)) = (A.v q.val : ℂ) at he
    rw [he,A.natural _ q.property.pos,Nat.factorization_eq_zero_of_not_dvd hq]
    norm_num
  have hs : L (D.v (Real.sqrt q.val : ℂ)) = 0 := by
    rw [IsBracket.sqrt D.bracket q.property.one_lt,_root_.map_smul] at hq'
    exact (smul_eq_zero.mp hq').resolve_left two_ne_zero
  refine ⟨⟨L,hq',?_⟩⟩
  intro f _ hf j s
  have hx : 1 - radial q.val 2 * phaseRoot j s ≠ 0 :=
    sub_ne_zero.mpr ((radial_radical q 2).mul_ne (NeZero.pos (2*f))
      (by rw [pow_mul,phaseRoot_pow,phase_pow_period])).symm
  have ha := sub_mem (one_mem AlgNumbers) (mul_mem (radial_mem q.val 2) (phaseRoot_mem j s))
  have he := hL ⟨_,ha⟩ (fun h ↦ hx (congrArg Subtype.val h))
  change L (D.v (1 - radial q.val 2 * phaseRoot j s)) =
    (A.v (1 - radial q.val 2 * phaseRoot j s) : ℂ) at he
  rw [(IsBracket.endpoint D.bracket q.property.one_lt j s).2,map_add,hs,zero_add,he,
    Ne,Complex.ofReal_eq_zero]
  exact isolate A hℓ hq hz hc hf j s

end OddZeta.V3.Lerch.Boundary
end

#lint+ docBlameThm
