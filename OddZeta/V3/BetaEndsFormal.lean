module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsDominance
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsFormal · v3.0.0

Iteration on the kernel of reduction in ramification index two.
The universal geometric input is stated as a local chart with power
series and the differential identity.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


open WithZero PowerSeries Finset

variable {K G : Type*} [Field K] [AddCommGroup G] {v : Valuation K ℤᵐ⁰} {N : ℕ}

/-- Local chart data for a reduction kernel. On a ray normalized by
a nonzero coordinate of minimal order, the differential of multiplication
by n is n times an integral series with unit constant coefficient.
No condition on torsion or on the projected points occurs in these data. -/
structure FormalKernel (v : Valuation K ℤᵐ⁰) (G : Type*) [AddCommGroup G] (N : ℕ) where
  /-- Formal coordinates inside the maximal ideal. -/
  z : G → Fin N → K
  /-- The identity goes to zero. -/
  zero : ∀ i, z 0 i = 0
  /-- The image lies in the open unit polydisc. -/
  small : ∀ P i, v (z P i) < 1
  /-- Multiplication by every positive integer on each normalized
  integral ray, with the invariant differential identity. -/
  series : ∀ (P : G) (i : Fin N), 0 < v (z P i) →
    (∀ j, v (z P j) ≤ v (z P i)) → ∀ n : ℕ, 0 < n →
      ∃ f g : PowerSeries K, coeff 0 f = 0 ∧ derivative f = C (n:K) * g ∧
        coeff 0 g = 1 ∧ (∀ k, v (coeff k g) ≤ 1) ∧ Evaluates v f (z P i) (z (n • P) i)

namespace FormalKernel

variable (T : FormalKernel v G N) {P : G}

/-- A nonzero local coordinate survives a single multiplication whose
scalar has additive valuation at most two. -/
theorem step (hP : ∃ i, 0 < v (T.z P i)) (h2 : v (2:K) = 1) (h3 : v (3:K) = 1)
    {n : ℕ} (hn : 0 < n) (hv : exp (-2:ℤ) ≤ v n) :
    ∃ i, 0 < v (T.z (n • P) i) := by
  obtain ⟨j,hj⟩ := hP
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => v (T.z P i)) ⟨j,mem_univ j⟩
  have hp := hj.trans_le (hi j (mem_univ j))
  obtain ⟨f,g,hf,hd,hg,hb,he⟩ := T.series P i hp (fun k => hi k (mem_univ k)) n hn
  refine ⟨i,?_⟩
  rw [multiplication_order hp (T.small P i) hv h2 h3 hf hd hg hb he]
  exact mul_pos (exp_pos.trans_le hv) hp

/-- All positive multiples have a nonzero coordinate. We can choose
a fresh minimal coordinate after each multiplication by p. -/
theorem multiples (hP : ∃ i, 0 < v (T.z P i)) (hp : 3 < p)
    (hv : v p = exp (-2:ℤ)) (hu : ∀ n : ℕ, ¬p ∣ n → v n = 1)
    {n : ℕ} (hn : 0 < n) : ∃ i, 0 < v (T.z (n • P) i) := by
  have h2 : v (2:K) = 1 := by
    simpa using hu 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : v (3:K) = 1 := by
    simpa using hu 3 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨k,rfl⟩ := hd
      have hk : 0 < k := by
        by_contra! hk
        rw [Nat.eq_zero_of_le_zero hk,mul_zero] at hn
        exact lt_irrefl _ hn
      have hlt : k < p*k := by
        exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hk)
      rw [mul_smul]
      exact T.step (ih k hlt hk) h2 h3 (by omega) hv.ge
    apply T.step hP h2 h3 hn
    rw [hu n hd,← exp_zero,exp_le_exp]
    decide

/-- Formal nontorsion criterion in the quadratic normalization. -/
theorem nontorsion (hP : ∃ i, 0 < v (T.z P i)) (hp : 3 < p)
    (hv : v p = exp (-2:ℤ)) (hu : ∀ n : ℕ, ¬p ∣ n → v n = 1)
    {n : ℕ} (hn : 0 < n) : n • P ≠ 0 := by
  obtain ⟨i,hi⟩ := T.multiples hP hp hv hu hn
  intro h
  rw [h,T.zero,map_zero] at hi
  exact lt_irrefl _ hi

end FormalKernel


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
