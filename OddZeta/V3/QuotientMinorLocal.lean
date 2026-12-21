module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientMinorOdd
public import OddZeta.V3.QuotientMinorCost
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientMinorLocal · v3.0.0

Uniform quotients §4.3. The full local square map after dividing out
the nonzero column and row factors. The variable at the second node is
negated, as in the note. At the next-to-top weight both entries are
available, so the second entry may be replaced by its positive-node
coordinate. The top two entries are the beta difference and eta sum.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Minor

open Polynomial

variable {F : Type*} [Field F]

variable {s δ u v ℓ : ℕ}

/-- The lower columns through weight s−1, a separate coordinate at s−1,
and the beta and eta columns at weight s. -/
abbrev Columns (s : ℕ) := Fin (s - 1) ⊕ Fin 3

/-- Normalized column values of the two local polynomials and the constant term. -/
def entries (s : ℕ) (A B : F[X]) (c : F) : Columns s → F
  | .inl i => A.coeff i.val + B.coeff i.val
  | .inr i => if i.val = 0 then A.coeff (s - 2)
      else if i.val = 1 then A.coeff (s - 1) - (-1) ^ (s - 1) * B.coeff (s - 1)
      else A.coeff (s - 1) + (-1) ^ (s - 1) * B.coeff (s - 1) + c

/-- No combination of admissible polynomials and a constant can annihilate
all s+2 columns over a large enough residue field. -/
theorem entries_zero [CharP F ℓ] (h : Split s δ u v) (hℓ : s < ℓ)
    {A B : F[X]} {c : F} (ha : A.natDegree ≤ s - 1) (hb : B.natDegree ≤ s - 1)
    (hu : (X - C (-1)) ^ u ∣ A) (hv : (X - C 1) ^ v ∣ B)
    (hc : δ = 0 → c = 0) (he : entries s A B c = 0) : A = 0 ∧ B = 0 ∧ c = 0 := by
  obtain ⟨hos, hd, ht, hlo, hhi⟩ := h
  have h2 : (2 : F) ≠ 0 := by
    simpa using (cast_ne_below (F := F) (n := 2) (ℓ := ℓ) (by omega) (i := 0) (by omega)).symm
  have hs : ∀ i < s - 1, A.coeff i + B.coeff i = 0 :=
    fun i hi => congrFun he (.inl ⟨i, hi⟩)
  have hl : A.coeff (s - 2) = 0 := congrFun he (.inr 0)
  have hβ : A.coeff (s - 1) = (-1) ^ (s - 1) * B.coeff (s - 1) :=
    sub_eq_zero.mp (congrFun he (.inr 1))
  have hη : A.coeff (s - 1) + (-1) ^ (s - 1) * B.coeff (s - 1) + c = 0 :=
    congrFun he (.inr 2)
  suffices hAB : A = 0 ∧ B = 0 by
    rw [hAB.1, hAB.2, coeff_zero, mul_zero, add_zero, zero_add] at hη
    exact ⟨hAB.1, hAB.2, hη⟩
  by_cases hd0 : δ = 0
  · rw [hc hd0, add_zero, ← hβ, ← two_mul] at hη
    have hA := (mul_eq_zero.mp hη).resolve_left h2
    rw [hA, eq_comm] at hβ
    have hB := (mul_eq_zero.mp hβ).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    exact no_constant h2 (by omega) (by omega) ha hb hu hv hs hA hB hl
  rcases show v = u ∨ v = u + 1 by omega with hvu|hvu
  · subst v
    have hn : s - 1 = 2 * u := by omega
    rw [hn, pow_mul, neg_one_sq, one_pow, one_mul] at hβ
    rw [hn] at ha hb hs
    rw [show s - 2 = 2 * u - 1 by omega] at hl
    exact odd_constant (ℓ := ℓ) (by omega) (by omega) ha hb hu hv hs hβ hl
  · subst v
    have hn : s - 1 = 2 * u + 1 := by omega
    rw [hn, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul] at hβ
    rw [hn] at ha hb hs
    rw [show s - 2 = 2 * u by omega] at hl
    exact even_constant h2 ha hb hu hv hs hβ hl

/-- One of the two polynomial encodings, in the monomial basis. -/
def encode (a : F) (s u : ℕ) : (Fin (s - u) → F) →ₗ[F] F[X] :=
  (LinearMap.mulLeft F ((X - C a) ^ u)).comp
    ((degreeLT F (s - u)).subtype.comp (degreeLTEquiv F (s - u)).symm.toLinearMap)

/-- The encoded polynomial has its prescribed factor. -/
theorem encode_dvd (a : F) (w : Fin (s - u) → F) :
    (X - C a) ^ u ∣ encode a s u w := dvd_mul_right _ _

/-- The encoded polynomial fits in the specified s coefficients. -/
theorem encode_bound (a : F) (w : Fin (s - u) → F) :
    (encode a s u w).natDegree ≤ s - 1 := by
  let P := (degreeLTEquiv F (s - u)).symm w
  change ((X - C a) ^ u * P.val).natDegree ≤ _
  by_cases hp : P.val = 0
  · simp [hp]
  have hd := (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp P.property)
  apply natDegree_mul_le.trans
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  omega

/-- Each local encoding is injective, also in characteristic ℓ. -/
theorem encode_zero (a : F) {w : Fin (s - u) → F} (he : encode a s u w = 0) : w = 0 := by
  change (X - C a) ^ u * ((degreeLTEquiv F (s - u)).symm w).val = 0 at he
  apply (degreeLTEquiv F (s - u)).symm.injective
  rw [map_zero]
  exact Subtype.ext ((mul_eq_zero.mp he).resolve_left ((monic_X_sub_C a).pow u).ne_zero)

/-- Addition of the normalized output vectors. -/
theorem entries_add (A B P Q : F[X]) (c d : F) :
    entries s (A + P) (B + Q) (c + d) = entries s A B c + entries s P Q d := by
  ext i
  rcases i with i|i
  · simp only [entries, Pi.add_apply, coeff_add]
    ring
  · simp only [entries, Pi.add_apply, coeff_add]
    split_ifs <;> ring

/-- Scaling of the normalized output vectors. -/
theorem entries_smul (A B : F[X]) (c d : F) :
    entries s (d • A) (d • B) (d • c) = d • entries s A B c := by
  ext i
  rcases i with i|i
  · simp only [entries, Pi.smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    ring
  · simp only [entries, Pi.smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    split_ifs <;> ring

/-- The second minor as a linear map from the selected row coefficients.
The optional constant contributes through its nonzero normalized factor g. -/
def combination (s δ u v : ℕ) (g : F) :
    (Row (s - u) (s - v) δ → F) →ₗ[F] (Columns s → F) where
  toFun w := entries s (encode (-1) s u (fun i => w (.inl i)))
    (encode 1 s v (fun i => w (.inr (.inl i)))) (g * ∑ i : Fin δ, w (.inr (.inr i)))
  map_add' w z := by
    change entries s (encode (-1) s u ((fun i => w (.inl i)) + (fun i => z (.inl i))))
      (encode 1 s v ((fun i => w (.inr (.inl i))) + (fun i => z (.inr (.inl i)))))
      (g * ∑ i : Fin δ, (w (.inr (.inr i)) + z (.inr (.inr i)))) = _
    rw [map_add, map_add, Finset.sum_add_distrib, mul_add, entries_add]
  map_smul' d w := by
    change entries s (encode (-1) s u (d • (fun i => w (.inl i))))
      (encode 1 s v (d • (fun i => w (.inr (.inl i)))))
      (g * ∑ i : Fin δ, d • w (.inr (.inr i))) = _
    rw [map_smul, map_smul, ← Finset.smul_sum, mul_smul_comm, entries_smul]
    rfl

/-- An injective square linear map between function spaces is bijective. -/
theorem square_bijective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : (ι → F) →ₗ[F] (κ → F)) (he : Fintype.card ι = Fintype.card κ)
    (hinj : Function.Injective f) : Function.Bijective f := by
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_pi, Module.finrank_pi, he])).mp hinj

/-- The complete normalized second minor is invertible for both parities
and both choices of the harmonic term. -/
theorem local_bijective [CharP F ℓ] (h : Split s δ u v) (hℓ : s < ℓ)
    {g : F} (hg : g ≠ 0) : Function.Bijective (combination s δ u v g) := by
  apply square_bijective
  · obtain ⟨_, _, _, _, _⟩ := h
    simp [Row, Columns]
    omega
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have hc : δ = 0 → g * ∑ i : Fin δ, w (.inr (.inr i)) = 0 := by
    intro he
    subst δ
    simp
  obtain ⟨hA, hB, hC⟩ := entries_zero h hℓ (encode_bound _ _) (encode_bound _ _)
    (encode_dvd _ _) (encode_dvd _ _) hc hw
  ext i
  rcases i with i|i|i
  · exact congrFun (encode_zero _ hA) i
  · exact congrFun (encode_zero _ hB) i
  · have hδ := h.one
    have hi' := i.isLt
    have he : δ = 1 := by omega
    subst δ
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa using (mul_eq_zero.mp hC).resolve_left hg

end OddZeta.V3.Quotient.Minor

#lint+ docBlameThm
