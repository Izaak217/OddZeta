module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusShift
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Tactic.NormNum

/-! # Weights and parity of generalized eigenvalues · v3.0.0

Only multiplicativity of the squared absolute value is needed.
A fixed complex embedding gives this function in the application
of the Weil bounds. Its value determines an integral weight uniquely
when the residue cardinality is greater than one.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Frobenius

/-- Squared absolute values and the common residue cardinality. -/
structure Scale (K : Type) [Field K] where
  /-- Multiplicative squared size, for example a complex absolute value squared. -/
  size : K →* ℝ
  /-- Size of the residue field in this finite test. -/
  N : ℝ
  /-- The residue cardinality exceeds one. -/
  large : 1 < N

variable {K : Type} [Field K] (W : Scale K)

/-- Eigenvalues of a prescribed sign, measured by an integral weight. -/
def band (s : K) : Set K :=
  {a | ∃ k : ℤ, W.size a = W.N ^ k ∧ (-1 : K)^k = s}

namespace Scale

variable {W}

/-- Odd and even weights cannot give the same eigenvalue. -/
theorem unique {a s t : K} (hs : a ∈ band W s) (ht : a ∈ band W t) : s = t := by
  obtain ⟨m,hm,rfl⟩ := hs
  obtain ⟨n,hn,rfl⟩ := ht
  have he : m = n := (zpow_right_strictMono₀ W.large).injective (hm.symm.trans hn)
  rw [he]

/-- The signs multiply under tensor products. -/
theorem mul {a b s t : K} (ha : a ∈ band W s) (hb : b ∈ band W t) :
    a*b ∈ band W (s*t) := by
  obtain ⟨m,hm,rfl⟩ := ha
  obtain ⟨n,hn,rfl⟩ := hb
  exact ⟨m+n,by rw [map_mul,hm,hn,zpow_add₀ (zero_lt_one.trans W.large).ne'],
    by rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]⟩

variable (W)

/-- The constant eigenvalue has positive sign. -/
theorem unit : (1 : K) ∈ band W 1 := ⟨0,by simp,by simp⟩

/-- A weight-one eigenvalue has negative sign. -/
theorem pure {a : K} (ha : W.size a = W.N) : a ∈ band W (-1) :=
  ⟨1,by simpa using ha,by simp⟩

/-- Every integral Tate weight has positive sign. -/
theorem tate {a : K} (k : ℤ) (ha : W.size a = W.N ^ (2*k)) : a ∈ band W 1 :=
  ⟨2*k,ha,(even_two_mul k).neg_one_zpow⟩

/-- Every sign read from an integral weight is one or minus one. -/
theorem dichotomy {a s : K} (ha : a ∈ band W s) : s = 1 ∨ s = -1 := by
  obtain ⟨k,_,rfl⟩ := ha
  rw [neg_one_zpow_eq_ite]
  split <;> simp

/-- All generalized eigenvectors of the shift of the indicated sign. -/
def part (s : K) : Submodule K (ℕ → K) := ⨆ a ∈ band W s, waves a

/-- Each generalized wave belongs to its designated part. -/
theorem contains {a s : K} (ha : a ∈ band W s) : waves a ≤ W.part s :=
  le_iSup₂_of_le a ha le_rfl

/-- No nonzero sequence can belong simultaneously to both signs.
This uses independence of generalized eigenspaces on all sequences. -/
theorem disjoint [CharZero K] : Disjoint (W.part 1) (W.part (-1)) := by
  have h : Disjoint (band W 1) (band W (-1)) := by
    refine Set.disjoint_left.mpr fun _ h₁ h₂ => ?_
    have he := unique h₁ h₂
    norm_num at he
  exact (shift K).independent_maxGenEigenspace.disjoint_biSup_biSup h

end Scale

end Frobenius
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
