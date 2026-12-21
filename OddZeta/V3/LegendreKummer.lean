module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreSequence
public import OddZeta.V3.LegendreSigns
public import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreKummer · v3.0.0

Kummer separation of all the square roots by rational automorphisms.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Finset

variable {K : Type*} [Field K] [CharZero K] {a : ℕ → ℕ}

/-- The sign of a chosen square root under a rational automorphism. -/
def sign (v : K) (σ : K ≃ₐ[ℚ] K) : K := σ v / v

/-- Any square root choice defines a sign with values one and minus one. -/
theorem sign_cases {v : K} {r : ℚ} (hv : v^2 = (r:K)) (hn : v ≠ 0)
    (σ : K ≃ₐ[ℚ] K) : sign v σ = 1 ∨ sign v σ = -1 := by
  have he : (σ v)^2 = v^2 := by rw [← map_pow,hv,map_ratCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · left
    rw [sign,h,div_self hn]
  right
  rw [sign,h,neg_div,div_self hn]

/-- The signs are multiplicative on the absolute Galois group. -/
theorem sign_mul {v : K} {r : ℚ} (hv : v^2 = (r:K)) (σ τ : K ≃ₐ[ℚ] K) :
    sign v (σ*τ) = sign v σ * sign v τ := by
  have he : (τ v)^2 = v^2 := by rw [← map_pow,hv,map_ratCast]
  by_cases hn : v = 0
  · simp [sign,hn]
  change σ (τ v) / v = σ v / v * (τ v / v)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rw [h,div_self hn,mul_one]
  rw [h,map_neg,neg_div,neg_div,div_self hn,mul_neg,mul_one]

/-- A nontrivial square class gives a nontrivial product of signs. -/
theorem signs_nontrivial [IsGalois ℚ K] {s : Finset ℕ} {r : ℕ → ℚ} {v : ℕ → K}
    (hv : ∀ i, (v i)^2 = (r i:K)) (hn : ∀ i, v i ≠ 0)
    (hs : ¬IsSquare (∏ i ∈ s, r i)) :
    ∃ σ : K ≃ₐ[ℚ] K, (∏ i ∈ s, sign (v i) σ) ≠ 1 := by
  by_contra! h
  have hf (σ : K ≃ₐ[ℚ] K) : σ (∏ i ∈ s, v i) = ∏ i ∈ s, v i := by
    specialize h σ
    unfold sign at h
    rw [prod_div_distrib,← map_prod] at h
    exact (div_eq_one_iff_eq (prod_ne_zero_iff.mpr (fun _ _ => hn _))).mp h
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ)
    (∏ i ∈ s, v i)).mpr hf
  refine hs ⟨x,?_⟩
  apply (algebraMap ℚ K).injective
  rw [map_prod,map_mul,hx,← sq,← prod_pow]
  exact prod_congr rfl (fun i _ => (hv i).symm)

/-- Every sign pattern occurs simultaneously on any finite sublist of the
sparse family. The square roots may be chosen in any Galois field containing them. -/
theorem Sparse.signs [IsGalois ℚ K] (H : Sparse p a) (hp : 1 < p)
    {v : ℕ → K} (hv : ∀ i, (v i)^2 = (radicand p (a i):K))
    (s : Finset ℕ) (w : ℕ → K) (hw : ∀ i ∈ s, w i = 1 ∨ w i = -1) :
    ∃ σ : K ≃ₐ[ℚ] K, ∀ i ∈ s, σ (v i) = w i * v i := by
  have hn (i : ℕ) : v i ≠ 0 := by
    intro he
    have hz := hv i
    rw [he,zero_pow (by decide)] at hz
    exact (Rat.cast_ne_zero.mpr (radicand_pos hp (H.prime i).one_lt).ne') hz.symm
  obtain ⟨σ,hσ⟩ := all_signs (fun i => sign (v i)) s
    (fun i => sign_mul (hv i)) (fun i => sign_cases (hv i) (hn i))
    (fun t _ ht => signs_nontrivial hv hn (H.not_square hp ht)) w hw
  exact ⟨σ,fun i hi => (div_eq_iff (hn i)).mp (hσ i hi)⟩


end OddZeta.V3.Legendre

#lint+ docBlameThm
