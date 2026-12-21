module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticCurves
import Mathlib.Tactic.Ring

/-! # Independent elementary subgroups by polynomial interpolation · v3.0.0

In each marked plane a single arithmetic transvection suffices for
the entire parameter line in polynomial tests. Different planes can
be treated independently, and the hypotheses persist after passing
to any subgroup of finite index.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open scoped Classical

variable {Γ K I : Type} [Group Γ] [Field K]

/-- Upper triangular transvection. -/
def up (a : K) : V K ≃ₗ[K] V K where
  toFun x := (x.1+a*x.2, x.2)
  invFun x := (x.1-a*x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by ext <;> simp; ring
  map_smul' b x := by ext <;> simp; ring

/-- Lower triangular transvection. -/
def down (a : K) : V K ≃ₗ[K] V K where
  toFun x := (x.1, x.2+a*x.1)
  invFun x := (x.1, x.2-a*x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by ext <;> simp; ring
  map_smul' b x := by ext <;> simp; ring

/-- Evaluation formula for the upper transvection. -/
@[simp] theorem up_apply (a : K) (x : V K) : up a x = (x.1+a*x.2, x.2) := rfl

/-- Evaluation formula for the lower transvection. -/
@[simp] theorem down_apply (a : K) (x : V K) : down a x = (x.1, x.2+a*x.1) := rfl

/-- Evaluation formula for the inverse upper transvection. -/
@[simp] theorem up_inv_apply (a : K) (x : V K) : (up a)⁻¹ x = (x.1-a*x.2, x.2) := rfl

/-- Evaluation formula for the inverse lower transvection. -/
@[simp] theorem down_inv_apply (a : K) (x : V K) : (down a)⁻¹ x = (x.1, x.2-a*x.1) := rfl

/-- Powers of upper transvections. -/
theorem up_pow (a : K) (n : ℕ) : up a ^ n = up (n*a) := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [mul_apply_eq_comp]; ring

/-- Powers of lower transvections. -/
theorem down_pow (a : K) (n : ℕ) : down a ^ n = down (n*a) := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [mul_apply_eq_comp]; ring

/-- Place a group element in exactly one marked plane. -/
def isolated (i : I) : (V K ≃ₗ[K] V K) →* Frame K I where
  toFun a k := if k = i then a else 1
  map_one' := by funext k; simp
  map_mul' a b := by funext k; by_cases h : k = i <;> simp [h]

/-- No change on the distinguished plane. -/
@[simp] theorem isolated_here (i : I) (a : V K ≃ₗ[K] V K) :
    isolated i a i = a := by simp [isolated]

/-- The identity on every other plane. -/
theorem isolated_away {k i : I} (hk : k ≠ i) (a : V K ≃ₗ[K] V K) :
    isolated i a k = 1 := by simp [isolated, hk]

/-- Upper transvections on a single plane are a polynomial curve. -/
theorem up_curve (i : I) : MatrixCurve (fun t : K => isolated i (up t)) := by
  constructor
  · intro k x
    by_cases hk : k = i
    · subst k
      simp only [isolated_here, up_apply]
      exact ⟨(ScalarCurve.const _).add (ScalarCurve.param.mul (ScalarCurve.const _)),
        ScalarCurve.const _⟩
    · simp only [isolated_away hk]
      exact ⟨ScalarCurve.const _, ScalarCurve.const _⟩
  · intro k x
    by_cases hk : k = i
    · subst k
      simp only [Pi.inv_apply, isolated_here, up_inv_apply]
      exact ⟨(ScalarCurve.const _).sub (ScalarCurve.param.mul (ScalarCurve.const _)),
        ScalarCurve.const _⟩
    · simp only [Pi.inv_apply, isolated_away hk]
      exact ⟨ScalarCurve.const _, ScalarCurve.const _⟩

/-- Lower transvections on a single plane are a polynomial curve. -/
theorem down_curve (i : I) : MatrixCurve (fun t : K => isolated i (down t)) := by
  constructor
  · intro k x
    by_cases hk : k = i
    · subst k
      simp only [isolated_here, down_apply]
      exact ⟨ScalarCurve.const _,
        (ScalarCurve.const _).add (ScalarCurve.param.mul (ScalarCurve.const _))⟩
    · simp only [isolated_away hk]
      exact ⟨ScalarCurve.const _, ScalarCurve.const _⟩
  · intro k x
    by_cases hk : k = i
    · subst k
      simp only [Pi.inv_apply, isolated_here, down_inv_apply]
      exact ⟨ScalarCurve.const _,
        (ScalarCurve.const _).sub (ScalarCurve.param.mul (ScalarCurve.const _))⟩
    · simp only [Pi.inv_apply, isolated_away hk]
      exact ⟨ScalarCurve.const _, ScalarCurve.const _⟩

variable {ρ : Action Γ K I} {L : Subgroup Γ}

/-- Isolating an upper transvection in the group image. -/
theorem upper_iff {i : I} {g : Γ} {a : K} : UpperAt ρ i g a ↔
    frame ρ g = isolated i (up a) := by
  constructor
  · intro h
    funext k
    by_cases hk : k = i
    · subst k
      rw [isolated_here]
      exact LinearEquiv.ext h.1
    · rw [isolated_away hk]
      exact h.2 _ hk
  · intro h
    constructor
    · have hh := congrFun h i
      rw [isolated_here] at hh
      exact DFunLike.congr_fun hh
    · intro k hk
      exact (congrFun h k).trans (isolated_away hk _)

/-- Isolating a lower transvection in the group image. -/
theorem lower_iff {i : I} {g : Γ} {a : K} : LowerAt ρ i g a ↔
    frame ρ g = isolated i (down a) := by
  constructor
  · intro h
    funext k
    by_cases hk : k = i
    · subst k
      rw [isolated_here]
      exact LinearEquiv.ext h.1
    · rw [isolated_away hk]
      exact h.2 _ hk
  · intro h
    constructor
    · have hh := congrFun h i
      rw [isolated_here] at hh
      exact DFunLike.congr_fun hh
    · intro k hk
      exact (congrFun h k).trans (isolated_away hk _)

/-- Both elementary groups in each factor, tested independently. -/
structure Elementary (ρ : Action Γ K I) (L : Subgroup Γ) : Prop where
  /-- All upper transvections supported on one plane. -/
  upper : ∀ i a, Visible ρ L (isolated i (up a))
  /-- All lower transvections supported on one plane. -/
  lower : ∀ i a, Visible ρ L (isolated i (down a))

/-- A finite-index restriction still supplies both lines by arithmetic powers. -/
theorem OpenImage.elementary [CharZero K] (ho : OpenImage ρ) (hl : L.index ≠ 0) :
    Elementary ρ L := by
  constructor
  · intro i a
    obtain ⟨g,r,hr,hg⟩ := ho.upper i
    obtain ⟨m,hm,_,hlg⟩ := L.exists_pow_mem_of_index_ne_zero hl g
    refine Visible.powers (up_curve i) hlg
      (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hr) (fun n => ?_) a
    rw [map_pow, map_pow, upper_iff.mp hg, ← map_pow, up_pow, ← map_pow, up_pow]
  · intro i a
    obtain ⟨g,r,hr,hg⟩ := ho.lower i
    obtain ⟨m,hm,_,hlg⟩ := L.exists_pow_mem_of_index_ne_zero hl g
    refine Visible.powers (down_curve i) hlg
      (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hr) (fun n => ?_) a
    rw [map_pow, map_pow, lower_iff.mp hg, ← map_pow, down_pow, ← map_pow, down_pow]

end OddZeta.V3.Elliptic

#lint+ docBlameThm
