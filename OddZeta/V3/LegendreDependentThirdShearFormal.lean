module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdShear
public import OddZeta.V3.LegendreLogBridgeMatrix
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.NormNum

/-! # Formal logarithmic shear before quotienting · v3.0.4

Rational relations between actual logarithms of algebraic arguments
give formal relations by exponentiation. There is no injectivity
hypothesis on evaluation, or on its reduction modulo an old space.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent.Shear

open Legendre.LogBridge
open scoped Classical

/-- The domain on which exponentiation takes values in the algebraic units. -/
def logarithms : Submodule ℚ ℂ where
  carrier := {z | Complex.exp z ∈ AlgNumbers}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change Complex.exp (x + y) ∈ AlgNumbers
    rw [Complex.exp_add]
    exact AlgNumbers.mul_mem hx hy
  smul_mem' := by
    intro q x hx
    change Complex.exp (q • x) ∈ AlgNumbers
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero q.den_ne_zero)
    rw [← Complex.exp_nat_mul,Rat.smul_def,← mul_assoc,mul_comm (q.den:ℂ),
      Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero),Complex.exp_int_mul]
    exact mem_algebraicClosure_iff.mp (AlgNumbers.toSubfield.zpow_mem hx q.num)

/-- Exponentiation into the multiplicative tensor is additive on its domain. -/
theorem bracket_add (x y : logarithms) :
    bracket (Complex.exp (x.val + y.val)) =
      bracket (Complex.exp x.val) + bracket (Complex.exp y.val) := by
  apply LogBridge.embed_injective
  rw [Complex.exp_add,map_add,embed_bracket,embed_bracket,embed_bracket]
  exact Lerch.Primitive.bracketTensor_bracket (x := Complex.exp x.val) (y := Complex.exp y.val)
    x.property y.property
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- Extend rationally by a complement. Only the values on logarithms
of algebraic arguments are prescribed or used. -/
theorem exponentiation :
    ∃ e : ℂ →ₗ[ℚ] V, ∀ z : ℂ, z ∈ AlgNumbers → z ≠ 0 → e (Complex.log z) = bracket z := by
  let g : logarithms →+ V :=
    { toFun := fun x => bracket (Complex.exp x.val)
      map_add' := bracket_add
      map_zero' := by
        have he := bracket_add 0 0
        rw [show (0 : logarithms).val = 0 from rfl,zero_add] at he
        exact (add_left_cancel (he.symm.trans (add_zero _).symm)) }
  obtain ⟨e,he⟩ := g.toRatLinearMap.exists_extend
  refine ⟨e,fun z hz hn => ?_⟩
  have hx : Complex.log z ∈ logarithms := by
    change Complex.exp (Complex.log z) ∈ AlgNumbers
    rwa [Complex.exp_log hn]
  have eq : e (Complex.log z) = bracket (Complex.exp (Complex.log z)) :=
    DFunLike.congr_fun he (⟨_,hx⟩ : logarithms)
  rwa [Complex.exp_log hn] at eq

/-- The rational scalars used in a tensor relation are the same scalars
after extension to the algebraic numbers. -/
theorem algebraic_smul {X : Type} [AddCommGroup X] [Module ℚ X] [Module AlgNumbers X]
    (q : ℚ) (x : X) : q • x = (q:AlgNumbers) • x := by
  simpa only [Rat.cast_id] using ratCast_smul_eq ℚ AlgNumbers q x

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)]
variable {s t : D.Selection} {C : ∀ i k, Clearing s i k} {C' : ∀ i k, Clearing t i k}
variable {f : Principal C} {g : Principal C'}

/-- The same rational linear map recovers every combined formal logarithm,
for all bases and all allowed normalized functions. -/
theorem recover :
    ∃ e : ℂ →ₗ[ℚ] V, ∀ (s : D.Selection) (d : Differential s) (p : Square J),
      e (d.total p) = totalClass d p := by
  obtain ⟨e,he⟩ := exponentiation
  refine ⟨e,fun s d p => ?_⟩
  have hL (u : Square J) : e (d.L u) = poleClass d u := by
    let q : ℚ := (2 * (d.N u.1 u.2.2:ℚ))⁻¹
    have hq : d.L u = q • Complex.log (d.ratio u) := by
      simp only [Differential.L,Rat.smul_def,q,Rat.cast_inv,Rat.cast_mul,Rat.cast_ofNat,
        Rat.cast_natCast,div_eq_inv_mul]
    rw [hq,map_smul,he _ (d.ratio_data u).1 (d.ratio_data u).2,algebraic_smul]
    simp only [poleClass,q,Rat.cast_inv,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
  have hmul (q : ℚ) (z : ℂ) : (q:ℂ) * z = q • z := (Rat.smul_def _ _).symm
  simp only [Differential.total,hmul,map_add,map_sum,map_smul,hL,totalClass]
  simp only [algebraic_smul]

/-- The two-variable class M is symmetric already in the multiplicative
tensor, before removing the old logarithmic directions. -/
theorem class_swap (hf : f.Closed) (i : I) (j k : J i) :
    totalClass f.differential ⟨i,j,k⟩ = totalClass f.differential ⟨i,k,j⟩ := by
  obtain ⟨e,he⟩ := recover (D := D)
  rw [← he,← he,hf.symmetric]

/-- M' equals M minus its double interpolation on the second point basis.
The equality holds in V without any arithmetic comparison. -/
theorem change_class (hf : f.Closed) (hg : g.Closed) (p : Square J) :
    totalClass g.differential p =
      totalClass f.differential p - project t (totalClass f.differential) p := by
  obtain ⟨e,he⟩ := recover (D := D)
  simpa only [map_sub,project,interpolate,expand,map_sum,map_smul,he] using
    congrArg e (change_reading hf hg p)

variable [∀ i, LinearOrder (J i)] [Fintype I]

/-- A single linear map on the symmetric components gives the correction
for every ordered pair on every curve. -/
theorem class_shear (hf : f.Closed) (hg : g.Closed) (p : Square J) :
    totalClass g.differential p = totalClass f.differential p -
      Fintype.linearCombination ℚ (totalClass f.differential ∘ mark t) (symmetricRow t p) := by
  rw [change_class hf hg,project_eq t _ (class_swap hf)]

/-- The correction vanishes on every rational relation of symmetric rows.
In particular, the logarithmic image of the kernel is basis-independent. -/
theorem class_kernel (hf : f.Closed) (hg : g.Closed) {A : Type} [Fintype A]
    (b : A → Square J) (a : Kernel.Relations (symmetricRow t ∘ b)) :
    Kernel.evaluate (totalClass g.differential ∘ b) a.val =
      Kernel.evaluate (totalClass f.differential ∘ b) a.val := by
  have hz : ∑ u, a.val u • symmetricRow t (b u) = 0 := a.property
  change (∑ u, a.val u • totalClass g.differential (b u)) =
    ∑ u, a.val u • totalClass f.differential (b u)
  simp only [class_shear hf hg,smul_sub,Finset.sum_sub_distrib,
    ← map_smul,← map_sum,hz,map_zero,sub_zero]

end OddZeta.V3.Legendre.Third.Dependent.Shear
end

#lint+ docBlameThm
