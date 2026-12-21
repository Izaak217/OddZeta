module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodHarmonic

import Mathlib.Tactic.Ring

/-! # Regularity and specialization to the rank-one limit · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period

open Elliptic Polynomial Finset

variable {K : Type} [Field K]

variable {I : Type} {c : (I → Mat K) → K × K}
  {P : (I → Mat K) → K[X]}

/-- Regularity of all coefficients after multiplication by one linear factor. -/
theorem regular_factor (hx : Regular (fun M => (c M).1))
    (hz : Regular (fun M => (c M).2))
    (h : ∀ b, Regular (fun M => (P M).coeff b)) (b : ℕ) :
    Regular (fun M => (pencil (c M) * P M).coeff b) := by
  cases b with
  | zero => simp_rw [pencil_zero]; exact hx.mul (h 0)
  | succ b => simp_rw [pencil_succ]; exact (hx.mul (h (b+1))).add (hz.mul (h b))

/-- Every entry is a polynomial function on simultaneous matrices. -/
theorem component_regular (i : I) (r s k : ℕ) :
    Regular (fun M : I → Mat K => component r s k (M i)) := by
  unfold component
  induction r generalizing k with
  | zero =>
    simp only [pow_zero, one_mul]
    induction s generalizing k with
    | zero =>
      simp only [pow_zero]
      exact Regular.const _
    | succ s =>
      simp only [pow_succ']
      exact regular_factor (c := fun M => (M i).2) (Regular.Y i) (Regular.W i) ‹_› k
  | succ r ih =>
    simp only [pow_succ', mul_assoc]
    exact regular_factor (c := fun M => (M i).1) (Regular.X i) (Regular.Z i) ih k

/-- A polynomial representation along the degenerating path. -/
theorem arc_regular {f : (Unit → Mat K) → K} (hf : Regular f) (u v : K) :
    ∃ p : K[X], ∀ t : K, p.eval t = f (fun _ => arc u v t) := by
  induction hf with
  | const a => exact ⟨C a, fun t => eval_C⟩
  | X i => exact ⟨C u, fun t => eval_C⟩
  | Y i =>
    refine ⟨C (u*v) - X^2, fun t => ?_⟩
    simp [arc]
  | Z i => exact ⟨C 1, fun t => eval_C⟩
  | W i => exact ⟨C v, fun t => eval_C⟩
  | add _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨p+q, fun t => by rw [eval_add, hp, hq]⟩
  | mul _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨p*q, fun t => by rw [eval_mul, hp, hq]⟩

/-- Every cited harmonic coefficient admits polynomial substitution on the arc. -/
theorem harmonic_path (n b j : ℕ) (u v : K) :
    ∃ p : K[X], ∀ t, p.eval t = harmonic n b j (arc u v t) :=
  arc_regular (component_regular () (n-j) j (n-b)) u v

/-- A missing point in a polynomial identity is removable. -/
theorem fill_origin [Infinite K] (p : K[X]) (h : ∀ t : K, t ≠ 0 → p.eval t = 0) :
    p.eval 0 = 0 := by
  have hp : p = 0 := p.eq_zero_of_infinite_isRoot <|
    (Set.finite_singleton (0 : K)).infinite_compl.mono (fun t ht => h t ht)
  simp [hp]

end OddZeta.V3.Period

#lint+ docBlameThm
