module

import Batteries.Tactic.Lint
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.Relrank

/-! # Polynomial channels in a quotient window · v3.0.0

The coefficient field may already contain the interior coordinates.
The rational recovery claim imposes no degree bound on the decoder.
-/

@[expose] public section

namespace OddZeta.V3.WindowField

open IntermediateField Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- The degree of the inclusion of rational function fields, including
the constant case where the finrank convention gives zero. -/
theorem degree (p : K[X]) :
    Module.finrank K⟮(algebraMap K[X] (RatFunc K) p)⟯ (RatFunc K) = p.natDegree := by
  rw [RatFunc.finrank_eq_max_natDegree, RatFunc.num_algebraMap,
      RatFunc.denom_algebraMap, natDegree_one, max_eq_left (Nat.zero_le _)]

/-- Evaluation as an embedding of the entire rational function field. -/
noncomputable def embed {x : L} (ht : Transcendental K x) : RatFunc K →ₐ[K] L :=
  (K⟮x⟯).val.comp (RatFunc.algEquivOfTranscendental x ht).toAlgHom

/-- Polynomial channels are unchanged under specialization. -/
@[simp]
theorem embed_poly {x : L} (ht : Transcendental K x) (p : K[X]) :
    embed ht (algebraMap K[X] (RatFunc K) p) = aeval x p := by
  simp [embed]

/-- The indeterminate specializes to the recovery parameter. -/
@[simp]
theorem embed_X {x : L} (ht : Transcendental K x) :
    embed ht (RatFunc.X : RatFunc K) = x := by
  simp [embed]

/-- Any intermediate field containing a polynomial channel has relative
index in the rational function field dividing its degree. -/
theorem divides {x : L} (ht : Transcendental K x) {E : IntermediateField K L}
    {p : K[X]} (hp : aeval x p ∈ E) :
    Module.finrank (E.comap (embed ht)) (RatFunc K) ∣ p.natDegree := by
  have h : K⟮(algebraMap K[X] (RatFunc K) p)⟯ ≤ E.comap (embed ht) := by
    apply adjoin_simple_le_iff.mpr
    change embed ht _ ∈ E
    rwa [embed_poly]
  rw [← degree]
  exact dvd_of_mul_left_eq _ (relfinrank_mul_finrank_top h)

/-- Two coprime polynomial degrees recover the parameter by field operations. -/
theorem recover {x : L} (ht : Transcendental K x) {E : IntermediateField K L}
    {p q : K[X]} (hp : aeval x p ∈ E) (hq : aeval x q ∈ E)
    (hc : Nat.Coprime p.natDegree q.natDegree) : x ∈ E := by
  have hn := Nat.dvd_gcd (divides ht hp) (divides ht hq)
  rw [hc.gcd_eq_one, Nat.dvd_one, finrank_eq_one_iff_eq_top] at hn
  have hm : (RatFunc.X : RatFunc K) ∈ E.comap (embed ht) := by
    rw [hn]
    exact mem_top
  change embed ht _ ∈ E at hm
  rwa [embed_X] at hm

/-- A single polynomial value admits rational recovery only in degree one. -/
theorem linear {x : L} (ht : Transcendental K x) (p : K[X])
    (hx : x ∈ K⟮aeval x p⟯) : p.natDegree = 1 := by
  let f := algebraMap K[X] (RatFunc K) p
  let A : IntermediateField K (RatFunc K) := K⟮f⟯
  have hh : x ∈ A.map (embed ht) := by
    apply (show K⟮aeval x p⟯ ≤ A.map (embed ht) from ?_) hx
    apply adjoin_simple_le_iff.mpr
    exact ⟨f, mem_adjoin_simple_self _ _, embed_poly ht p⟩
  obtain ⟨y, hy, he⟩ := hh
  have he' : y = RatFunc.X := (embed ht).injective (he.trans (embed_X ht).symm)
  have ha : A = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X (K := K)]
    exact adjoin_simple_le_iff.mpr (he' ▸ hy)
  rw [← degree, finrank_eq_one_iff_eq_top]
  exact ha

end OddZeta.V3.WindowField

#lint+ docBlameThm
