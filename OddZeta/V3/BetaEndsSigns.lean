module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsValuation
public import OddZeta.V3.LegendreSigns
public import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsSigns · v3.0.0

Kummer signs over the cyclotomic field. No assumption is made
about independence over any larger auxiliary or marking field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


open Finset

variable {Q D : A → ℕ}
    {K L : Type*} [Field K] [Field L] [Algebra K L] {v : A → L}

/-- Sign of a square root under an automorphism fixing the rotation field. -/
def sign (v : L) (σ : L ≃ₐ[K] L) : L := σ v / v

/-- Every image of a prescribed root differs from it by a sign. -/
theorem root_cases {x : L} {r : K} (h : x^2 = algebraMap K L r) (σ : L ≃ₐ[K] L) :
    σ x = x ∨ σ x = -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,h,σ.commutes]

/-- The Galois sign is multiplicative. -/
theorem sign_mul {x : L} {r : K} (h : x^2 = algebraMap K L r) (hn : x ≠ 0)
    (σ τ : L ≃ₐ[K] L) : sign x (σ*τ) = sign x σ * sign x τ := by
  change σ (τ x)/x = σ x/x * (τ x/x)
  rcases root_cases h τ with he|he
  · rw [he,div_self hn,mul_one]
  rw [he,map_neg,neg_div,neg_div,div_self hn,mul_neg,mul_one]

/-- Every sign is one or minus one, before choosing the automorphism. -/
theorem sign_cases {x : L} {r : K} (h : x^2 = algebraMap K L r) (hn : x ≠ 0)
    (σ : L ≃ₐ[K] L) : sign x σ = 1 ∨ sign x σ = -1 := by
  rcases root_cases h σ with he|he
  · exact Or.inl (by rw [sign,he,div_self hn])
  exact Or.inr (by rw [sign,he,neg_div,div_self hn])

/-- A nonempty product of the signs cannot be identically one when
the product of the corresponding radicands is nonsquare. -/
theorem nontrivial [IsGalois K L] {S : Finset A} {r : A → K}
    (hv : ∀ i, v i ^ 2 = algebraMap K L (r i)) (hn : ∀ i, v i ≠ 0)
    (hs : ¬ IsSquare (∏ i ∈ S, r i)) :
    ∃ σ : L ≃ₐ[K] L, (∏ i ∈ S, sign (v i) σ) ≠ 1 := by
  by_contra! h
  have hf (σ : L ≃ₐ[K] L) : σ (∏ i ∈ S, v i) = ∏ i ∈ S, v i := by
    specialize h σ
    unfold sign at h
    rw [prod_div_distrib,← map_prod] at h
    exact (div_eq_one_iff_eq (prod_ne_zero_iff.mpr (fun _ _ => hn _))).mp h
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K)
    (∏ i ∈ S, v i)).mpr hf
  refine hs ⟨x,?_⟩
  apply (algebraMap K L).injective
  rw [map_prod,map_mul,hx,← sq,← prod_pow]
  exact prod_congr rfl (fun i _ => (hv i).symm)

/-- An automorphism of the geometric field can change only one sign
among all labels at all levels over a given primitive denominator. -/
theorem Spaced.isolate [NumberField K] [NeZero d] [IsCyclotomicExtension {d} ℚ K]
    [IsGalois K L] [Fintype A] (H : Spaced Q D) (hd : ∀ i, d ∣ Q i)
    (hv : ∀ i, v i ^ 2 = algebraMap K L (rad K (Q i) (D i))) (hn : ∀ i, v i ≠ 0)
    (j : A) :
    ∃ σ : L ≃ₐ[K] L, σ (v j) = -v j ∧ ∀ i, i ≠ j → σ (v i) = v i := by
  classical
  let f := fun i (σ : L ≃ₐ[K] L) => sign (v i) σ
  let w := fun i => if i = j then (-1:L) else 1
  obtain ⟨σ,hσ⟩ := Legendre.all_signs f univ
    (fun i => sign_mul (hv i) (hn i)) (fun i => sign_cases (hv i) (hn i))
    (fun _ _ hs => nontrivial hv hn (H.nonsquare K hd hs)) w
    (by intro i _; unfold w; split <;> simp)
  have he (i : A) : σ (v i) = w i * v i :=
    (div_eq_iff (hn i)).mp (hσ i (mem_univ i))
  exact ⟨σ,by simpa [w] using he j,fun i hi => by simpa [w,hi] using he i⟩


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
