module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientKernel
public import OddZeta.V3.QuotientResolve
public import OddZeta.V3.WindowField
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientModulo · v3.0.0

Rational elimination recovers all circle entries modulo polynomials in π
of degree at most s−2. Only the final two critical coordinates are needed
to remove that ambiguity.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology EulerWindow

variable {s : ℕ} {E : Subfield ℂ} {x : ℕ → ℚ}

/-- The scalar action of ℚ on ℂ is the ordinary rational cast. -/
theorem scalar_rat (q : ℚ) : algebraMap ℚ ℂ q = (q : ℂ) := rfl

/-- Recovery up to a polynomial in π of degree at most s−2. -/
def Modulo (E : Subfield ℂ) (s : ℕ) (x : ℕ → ℚ) : Prop :=
  ∃ (p : ℚ[X]) (z : ℂ), p.natDegree ≤ s-2 ∧ z ∈ E ∧
    Tendsto (fun i => (x i : ℂ)) atTop (𝓝 (z + aeval (Real.pi : ℂ) p))

/-- A visible row has zero polynomial ambiguity. -/
theorem modulo_visible (s : ℕ) (h : Visible E x) : Modulo E s x := by
  obtain ⟨z,hz,ht⟩ := h
  exact ⟨0,z, by simp,hz,by simpa only [map_zero, add_zero] using ht⟩

/-- Every fixed rational row preserves the degree bound. -/
theorem Modulo.row {I : Type*} [Fintype I] (L : (I → ℚ) →ₗ[ℚ] ℚ)
    {y : ℕ → I → ℚ} (hy : ∀ i, Modulo E s (fun m => y m i)) :
    Modulo E s fun m => L (y m) := by
  classical
  unfold Modulo at hy
  choose p z hp hz ht using hy
  let f (i : I) := L (Pi.single i 1)
  let P := ∑ i, C (f i) * p i
  refine ⟨P, liftRow L z, ?_, liftRow_mem L hz, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_C_mul_le _ _).trans (hp i)
  have he : liftRow L (fun i => z i + aeval (Real.pi : ℂ) (p i)) =
      liftRow L z + aeval (Real.pi : ℂ) P := by
    simp only [liftRow, P, f, map_sum, map_mul, aeval_C, mul_add, sum_add_distrib,
      scalar_rat]
  rw [← he]
  exact liftRow_tendsto L (x := y) ht

/-- The known lower critical entries are indeed of degree at most s−2. -/
theorem modulo_low (E : Subfield ℂ) (s : ℕ) (i : Coord s) :
    Modulo E s fun M => low s (slots s M) i := by
  obtain ⟨t,j⟩ := i
  by_cases ht : 2 ≤ j.val ∧ (s-1-j.val)%2 = t.val
  · have he : t = peak (s-j.val) := by
      apply Fin.ext
      unfold peak
      split
      · rename_i hn
        rw [Nat.even_iff] at hn
        rw [Fin.val_one]
        omega
      · rename_i hn
        rw [Nat.even_iff] at hn
        rw [Fin.val_zero]
        omega
    refine ⟨C (factor (s-j.val)) * X^(s-j.val), 0, ?_, E.zero_mem, ?_⟩
    · apply (natDegree_C_mul_X_pow_le _ _).trans
      omega
    have hh := slots_tendsto s (t,j)
    rw [show circleLimit s (t,j) = _ from (congrArg
      (fun k => circleLimit s (k,j)) he).trans (peak_eq s j)] at hh
    simpa only [low, LinearMap.pi_apply, ht, and_self, ite_true, project, LinearMap.proj_apply,
      zero_add, map_mul, aeval_C, map_pow, aeval_X, scalar_rat] using hh
  apply modulo_visible
  refine ⟨0, E.zero_mem, ?_⟩
  simp only [low, LinearMap.pi_apply, ht, ite_false, LinearMap.zero_apply, Rat.cast_zero]
  exact tendsto_const_nhds

/-- The two top critical slots provide polynomial channels of the exact
requested degrees, without any lower-order obstruction. -/
theorem peak_channel (h : ∀ i, Modulo E s (fun M => slots s M i)) (j : Fin s)
    (hj : s-2 < s-j.val) :
    ∃ p : ℚ[X], p.natDegree = s-j.val ∧ aeval (Real.pi : ℂ) p ∈ E := by
  let k := s-j.val
  let i := (peak k,j)
  obtain ⟨P,z,hP,hz,ht⟩ := h i
  have he := tendsto_nhds_unique (slots_tendsto s i) ht
  change circleLimit s (peak (s-j.val),j) = _ at he
  rw [peak_eq] at he
  let Q : ℚ[X] := C (factor k) * X^k
  have hd : Q.natDegree = k := by
    exact natDegree_C_mul_X_pow _ _ (factor_ne_zero (by unfold k; omega))
  refine ⟨Q-P, (natDegree_sub_eq_left_of_natDegree_lt (by rw [hd]; exact hP.trans_lt hj)).trans hd,
    ?_⟩
  have hh : aeval (Real.pi : ℂ) Q = z + aeval (Real.pi : ℂ) P := by
    simpa only [Q, k, map_mul, aeval_C, map_pow, aeval_X, scalar_rat] using he
  rw [map_sub, hh, add_sub_cancel_right]
  exact hz


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
