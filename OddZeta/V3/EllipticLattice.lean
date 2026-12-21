module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticDivision
public import OddZeta.V3.EllipticElementary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The common-determinant subgroup of the dyadic Tate planes · v3.0.0

The ambient group is described inside the rational linear group by
preservation of the marked integral lattice in both directions and
equality of the determinants. In particular the common scalar 3
belongs to it, as do the independent elementary matrices with unit
off-diagonal entry.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

variable {K I : Type} [Field K]

/-- Determinant of a product in marked column coordinates. -/
theorem det_mul (a b : V K ≃ₗ[K] V K) :
    det (point (a*b)) = det (point a) * det (point b) := by
  simp only [det, point, mul_apply_eq_comp]
  rw [columns a (b (1,0)), columns a (b (0,1))]
  ring

/-- The forward action preserves the lattice and has a common determinant. -/
def Common (A : Frame ℚ_[2] I) : Prop :=
  (∀ i x, ∃ y, A i (includeV x) = includeV y) ∧
    ∀ i j, det (point (A i)) = det (point (A j))

/-- The identity preserves the marked lattice and determinant condition. -/
theorem Common.one : Common (1 : Frame ℚ_[2] I) :=
  ⟨fun _ x => ⟨x,rfl⟩, fun _ _ => rfl⟩

/-- Composition preserves both forward conditions. -/
theorem Common.mul {A B : Frame ℚ_[2] I} (ha : Common A) (hb : Common B) :
    Common (A*B) := by
  constructor
  · intro i x
    obtain ⟨y,hy⟩ := hb.1 i x
    obtain ⟨z,hz⟩ := ha.1 i y
    exact ⟨z,by rw [Pi.mul_apply, mul_apply_eq_comp, hy, hz]⟩
  · intro i j
    rw [Pi.mul_apply, Pi.mul_apply, det_mul, det_mul, ha.2 i j, hb.2 i j]

/-- The product of the integral linear groups with a single common determinant. -/
def commonGroup (I : Type) : Subgroup (Frame ℚ_[2] I) where
  carrier := {A | Common A ∧ Common A⁻¹}
  one_mem' := ⟨Common.one, by rw [inv_one]; exact Common.one⟩
  mul_mem' := fun ha hb => ⟨ha.1.mul hb.1, by rw [mul_inv_rev]; exact hb.2.mul ha.2⟩
  inv_mem' := fun ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

/-- A lattice-preserving determinant-one transformation in a single plane. -/
theorem isolated_common (i : I) (a : V ℚ_[2] ≃ₗ[ℚ_[2]] V ℚ_[2])
    (ha : ∀ x, ∃ y, a (includeV x) = includeV y) (hd : det (point a) = 1) :
    Common (isolated i a) := by
  have he (k : I) : det (point (isolated i a k)) = 1 := by
    by_cases hk : k = i
    · subst k
      rw [isolated_here, hd]
    · rw [isolated_away hk]
      simp [det, point]
  refine ⟨?_,fun j k => (he j).trans (he k).symm⟩
  intro k x
  by_cases hk : k = i
  · subst k
    rw [isolated_here]
    exact ha x
  · rw [isolated_away hk]
    exact ⟨x,rfl⟩

/-- Isolated upper transvections with parameter 1 are integral in both directions. -/
theorem up_mem (i : I) : isolated i (up 1) ∈ commonGroup I := by
  constructor
  · apply isolated_common
    · intro x
      exact ⟨(x.1+x.2,x.2),by simp [includeV]⟩
    · simp [point, det]
  · rw [← map_inv]
    apply isolated_common
    · intro x
      exact ⟨(x.1-x.2,x.2),by simp [includeV]⟩
    · simp [point, det]

/-- Isolated lower transvections with parameter 1 are integral in both directions. -/
theorem down_mem (i : I) : isolated i (down 1) ∈ commonGroup I := by
  constructor
  · apply isolated_common
    · intro x
      exact ⟨(x.1,x.2+x.1),by simp [includeV]⟩
    · simp [point, det]
  · rw [← map_inv]
    apply isolated_common
    · intro x
      exact ⟨(x.1,x.2-x.1),by simp [includeV]⟩
    · simp [point, det]

/-- The same infinite-order scalar on every plane. -/
def triple (I : Type) : Frame ℚ_[2] I :=
  fun _ => LinearEquiv.smulOfUnit (Units.mk0 3 (by norm_num : (3 : ℚ_[2]) ≠ 0))

/-- The scalar acts by multiplication by three. -/
theorem triple_apply (i : I) (x : V ℚ_[2]) : triple I i x = (3 : ℚ_[2]) • x := rfl

/-- Three is an integral dyadic unit, so its inverse acts integrally too. -/
theorem triple_mem (I : Type) : triple I ∈ commonGroup I := by
  have h3 : IsUnit (3 : ℤ_[2]) := by
    simpa only [Nat.cast_ofNat] using (PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 2 3)))
  obtain ⟨u,hu⟩ := isUnit_iff_dvd_one.mp h3
  have hu' : (3 : ℚ_[2]) * (u : ℚ_[2]) = 1 := by
    have hc : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := by
      simpa only [Nat.cast_ofNat] using (PadicInt.coe_natCast (p := 2) 3)
    rw [← hc, ← PadicInt.coe_mul, ← hu, PadicInt.coe_one]
  refine ⟨⟨?_,fun _ _ => rfl⟩,⟨?_,fun _ _ => rfl⟩⟩
  · intro i x
    refine ⟨(3 : ℕ) • x,?_⟩
    rw [map_nsmul, triple_apply, ← Nat.cast_smul_eq_nsmul ℚ_[2]]
    rfl
  · intro i x
    refine ⟨u • x,?_⟩
    apply (triple I i).injective
    rw [Pi.inv_apply, ← mul_apply_eq_comp (triple I i), mul_inv_cancel, triple_apply,
      includeV_smul, smul_smul, hu', one_smul]
    rfl

/-- The scalar on a power of this frame. -/
theorem triple_pow (i : I) (n : ℕ) (x : V ℚ_[2]) :
    (triple I ^ n) i x = (3 : ℚ_[2]) ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Pi.mul_apply, mul_apply_eq_comp, triple_apply, ih, smul_smul, pow_succ']

/-- No positive power of the chosen scalar is 1 in the dyadic field. -/
theorem triple_infinite {n : ℕ} (hn : 0 < n) : (3 : ℚ_[2])^n ≠ 1 := by
  have h : (3 : ℕ)^n ≠ 1 := (one_lt_pow₀ (by decide : 1 < (3 : ℕ)) hn.ne').ne'
  exact_mod_cast h

end OddZeta.V3.Elliptic

#lint+ docBlameThm
