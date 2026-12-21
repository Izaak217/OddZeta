module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchSymbols
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating both endpoint shifts at a primitive conductor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod


namespace Boundary

variable {m : ℕ} [NeZero m] {I : Type} {χ : DirichletCharacter ℂ m}

/-- For an exact conductor the normalized Fourier coefficients vanish away from
the primitive additive frequencies. -/
theorem primitive_support (hχ : χ.IsPrimitive) (j : ZMod m) (hj : ¬IsUnit j) :
    coefficients m χ j = 0 := by
  rw [coefficients_apply, hχ.fourierTransform_eq_inv_mul_gaussSum,
    MulChar.map_nonunit _ (by simpa using hj : ¬IsUnit (-j)), zero_mul, mul_zero]

/-- When the conductor is even, shifting the phase to its negative changes the
sign of every Fourier coefficient. This uses only the support of a character on units. -/
theorem opposite (χ : DirichletCharacter ℂ m) (hm : Even m)
    {j j' : ZMod m} (hj : stdAddChar j' = -stdAddChar j) :
    coefficients m χ j' = -coefficients m χ j := by
  have h (u j : ZMod m) : stdAddChar (-(u * j)) = (stdAddChar j ^ u.val)⁻¹ := by
    rw [AddChar.map_neg_eq_inv, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val]
  rw [coefficients_apply, coefficients_apply, dft_apply, dft_apply, ← mul_neg,
    ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : IsUnit u
  · have hc : Nat.Coprime u.val m := ZMod.val_coe_unit_coprime hu.unit
    have ho : Odd u.val := Nat.coprime_two_right.mp (hc.coprime_dvd_right hm.two_dvd)
    rw [h, h, hj, ho.neg_pow, inv_neg, neg_smul]
  · rw [MulChar.map_nonunit χ hu, smul_zero, smul_zero, neg_zero]

/-- Artin independence survives the normalized finite Fourier transform, in
arbitrary parity, for all distinct characters of one modulus. -/
theorem fourier_independent (x : I → DirichletCharacter ℂ m) (hx : Function.Injective x) :
    LinearIndependent ℂ (fun i => coefficients m (x i)) := by
  have h : LinearIndependent ℂ (fun i => (x i : ZMod m → ℂ)) := by
    apply (linearIndependent_monoidHom (ZMod m) ℂ).comp (fun i => (x i).toMonoidHom)
    intro i j he
    exact hx (MulChar.ext' (fun a => DFunLike.congr_fun he a))
  exact h.map' (coefficients m).toLinearMap
    (LinearMap.ker_eq_bot.mpr (coefficients m).injective)

variable [Fintype I]

/-- A Fourier relation tested only at primitive frequencies already detects every
coefficient of the list of distinct primitive characters. -/
theorem primitive_detect (x : I → DirichletCharacter ℂ m) (hx : Function.Injective x)
    (hp : ∀ i, (x i).IsPrimitive) (c : I → ℂ)
    (h : ∀ j : ZMod m, IsUnit j → (∑ i, c i * coefficients m (x i) j) = 0) :
    ∀ i, c i = 0 := by
  apply Fintype.linearIndependent_iff.mp (fourier_independent x hx) c
  funext j
  rw [Finset.sum_apply, Pi.zero_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hj : IsUnit j
  · exact h j hj
  · simp only [primitive_support (hp _) j hj, mul_zero, sum_const_zero]

/-- The coefficient at the tested sign before clearing its square. -/
def equation (x : I → DirichletCharacter ℂ m) (h : I → ℕ) (c : I → ℂ)
    (j : ZMod m) (η : ℂ) : ℂ :=
  ∑ i, c i * (coefficients m (x i) j * (η ^ h i)⁻¹)

/-- Split the cleared equation into the two sums, one for each endpoint. -/
theorem equation_split (x : I → DirichletCharacter ℂ m) (h : I → ℕ)
    (hh : ∀ i, h i = 1 ∨ h i = 2) (c : I → ℂ) (j : ZMod m) (η : ℂ) (hη : η ≠ 0) :
    η ^ 2 * equation x h c j η =
      η * (∑ i : {i // h i = 1}, c i.val * coefficients m (x i.val) j) +
          (∑ i : {i // h i ≠ 1}, c i.val * coefficients m (x i.val) j) := by
  unfold equation
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => h i = 1), mul_add, mul_sum,
    mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [i.property, pow_one]
    field_simp
  · refine sum_congr rfl fun i _ => ?_
    rw [(hh i.val).resolve_left i.property]
    field_simp

/-- A tested sign at the opposite phase works just as well. -/
theorem opposite_equation (x : I → DirichletCharacter ℂ m) (h : I → ℕ) (c : I → ℂ)
    (hm : Even m) {j j' : ZMod m} (hj : stdAddChar j' = -stdAddChar j) (η : ℂ) :
    equation x h c j' η = -equation x h c j η := by
  simp only [equation, opposite _ hm hj, neg_mul, mul_neg, sum_neg_distrib]

/-- The linear system has determinant η - η', nonzero even if the second test
came from the opposite phase. -/
theorem separate {η η' A B : ℂ} (hne : η ≠ η') (h : η * A + B = 0)
    (h' : η' * A + B = 0) : A = 0 ∧ B = 0 := by
  have ha : A = 0 := (mul_eq_zero.mp (show (η - η') * A = 0 by
    rw [sub_mul, sub_eq_zero]
    exact add_right_cancel (h.trans h'.symm))).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨ha, by simpa only [ha, mul_zero, zero_add] using h⟩

/-- Both shifts and all primitive characters are separated simultaneously. The
two signs tested at each primitive frequency may come from distinct square fibers. -/
theorem detect (x : I → DirichletCharacter ℂ m) (h : I → ℕ)
    (hh : ∀ i, h i = 1 ∨ h i = 2) (hp : ∀ i, (x i).IsPrimitive)
    (hx : Function.Injective (fun i => (h i, x i))) (c : I → ℂ)
    (ht : ∀ j : ZMod m, IsUnit j → ∃ η η' : ℂ, η ≠ 0 ∧ η' ≠ 0 ∧ η ≠ η' ∧
      equation x h c j η = 0 ∧ equation x h c j η' = 0) : ∀ i, c i = 0 := by
  have h2 (i : {i // h i ≠ 1}) := (hh i.val).resolve_left i.property
  have hs (j : ZMod m) (hj : IsUnit j) :
      (∑ i : {i // h i = 1}, c i.val * coefficients m (x i.val) j) = 0 ∧
      (∑ i : {i // h i ≠ 1}, c i.val * coefficients m (x i.val) j) = 0 := by
    obtain ⟨η, η', hη, hη', hne, he, he'⟩ := ht j hj
    apply separate hne
    · rw [← equation_split x h hh c j η hη, he, mul_zero]
    · rw [← equation_split x h hh c j η' hη', he', mul_zero]
  intro i
  by_cases hi : h i = 1
  · exact primitive_detect (fun u : {i // h i = 1} => x u.val)
      (fun u v he => Subtype.ext (hx (Prod.ext (u.property.trans v.property.symm) he)))
      (fun u => hp u.val) (fun u => c u.val) (fun j hj => (hs j hj).1) ⟨i, hi⟩
  · exact primitive_detect (fun u : {i // h i ≠ 1} => x u.val)
      (fun u v he => Subtype.ext (hx (Prod.ext ((h2 u).trans (h2 v).symm) he)))
      (fun u => hp u.val) (fun u => c u.val) (fun j hj => (hs j hj).2) ⟨i, hi⟩

end Boundary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
