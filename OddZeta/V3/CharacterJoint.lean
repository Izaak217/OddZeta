module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterComparison
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The simultaneous primitive Dirichlet family · v3.0.0

For any finite selection the geometric comparison data and the fixed-line
test give one joint independence theorem. We take the finite-character
transform in the primitive conductor, then use the common field only for
the embedding rows. This also handles weight one and the nonreal pairs.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Finset

/-- Joint family of the Tate period, all prime logarithms and the selected
noncritical primitive L-values. -/
def tateValues : Option (Nat.Primes ⊕ Index) → ℂ
  | none => tau
  | some (.inl u) => primeLog u
  | some (.inr i) => i.value

/-- The same list with π in place of its normalized Tate period. -/
def values : Option (Nat.Primes ⊕ Index) → ℂ
  | none => Real.pi
  | some (.inl u) => primeLog u
  | some (.inr i) => i.value

/-- One finite test, with repeated weights allowed and no limit on the
number of characters or prime logarithms. -/
theorem finite_joint {p : Finset Nat.Primes} {s : Finset Index}
    {H : Subgroup Gamma} {R : RowTheory H ℚ_[2]} (D : Comparison p s H R)
    (test : R.FixedLine) :
    AlgebraicIndependent AlgNumbers (fun i : Option (p ⊕ s) =>
      tateValues (Option.map (Sum.map Subtype.val Subtype.val) i)) := by
  obtain ⟨ι, hι, e, q, hi, hq⟩ := basis_exists p s
  convert change_basis p s e q hq (D.selected e hi test) using 1
  funext i
  rcases i with (_ | (u | i)) <;> rfl

/-- The field, geometric row theory and comparison maps may vary from one
finite test to another. There is no compatibility condition between the tests. -/
structure Systems where
  /-- Group over the finite field of definition of the given pool. -/
  group : Finset Nat.Primes → Finset Index → Subgroup Gamma
  /-- Fixed-line presentation framework for this group. -/
  rows : ∀ p s, RowTheory (group p s) ℚ_[2]
  /-- Comparison data for the periods in this pool. -/
  comparison : ∀ p s, Comparison p s (group p s) (rows p s)

/-- Passage from arbitrary finite subfamilies to the simultaneous indexed list. -/
theorem joint_tate (D : Systems) (test : ∀ p s, (D.rows p s).FixedLine) :
    AlgebraicIndependent AlgNumbers tateValues := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let u := ht.toFinset.eraseNone
  let f := Sum.map (fun i : u.toLeft => i.val) (fun j : u.toRight => j.val)
  have cover (i : t) : ∃ a, Option.map f a = i.val := by
    rcases i with ⟨_ | (q | n), hi⟩
    · exact ⟨none, rfl⟩
    · have hm : q ∈ u.toLeft := mem_toLeft.mpr (mem_eraseNone.mpr (ht.mem_toFinset.mpr hi))
      exact ⟨some (.inl ⟨q, hm⟩), rfl⟩
    · have hm : n ∈ u.toRight := mem_toRight.mpr (mem_eraseNone.mpr (ht.mem_toFinset.mpr hi))
      exact ⟨some (.inr ⟨n, hm⟩), rfl⟩
  choose e he using cover
  have hinj : Function.Injective e := by
    intro i j h
    exact Subtype.ext ((he i).symm.trans ((congrArg (Option.map f) h).trans (he j)))
  have h : AlgebraicIndependent AlgNumbers (fun a => tateValues (Option.map f a)) :=
    finite_joint (D.comparison u.toLeft u.toRight) (test _ _)
  simpa only [Function.comp_def, he] using h.comp e hinj

/-- Conditional joint algebraic independence of π, the logarithms of all primes,
and every noncritical primitive L-value, with only the pole excluded. -/
theorem joint (D : Systems) (test : ∀ p s, (D.rows p s).FixedLine) :
    AlgebraicIndependent AlgNumbers values := by
  let a : Option (Nat.Primes ⊕ Index) → AlgNumbers :=
    fun i => i.elim (2 * algI)⁻¹ (fun _ => 1)
  have ha : ∀ i, a i ≠ 0 := by
    rintro (_ | i)
    · exact inv_ne_zero (mul_ne_zero (by norm_num)
        (show algI ≠ 0 from fun e => Complex.I_ne_zero (congrArg Subtype.val e)))
    · exact one_ne_zero
  convert affine_powers (joint_tate D test) a (fun _ => 0)
    (fun _ => 1) ha (fun _ => one_ne_zero) using 1
  funext i
  rcases i with (_ | (p | n))
  · simp only [values, tateValues, a, Option.elim_none, map_zero, add_zero,
      map_inv₀, map_mul, map_ofNat, pow_one, tau]
    change (Real.pi : ℂ) = (2 * Complex.I)⁻¹ * _
    rw [show 2 * (Real.pi : ℂ) * Complex.I = 2 * Complex.I * Real.pi by ring,
      inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  · simp [values, tateValues, a]
  · simp [values, tateValues, a]

end OddZeta.V3.Character

#lint+ docBlameThm

