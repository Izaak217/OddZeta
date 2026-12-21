module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientModulo
public import OddZeta.V3.QuotientPi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientResolveAll · v3.0.0

The two highest degrees give π by the coprime degree argument.
Substitution then recovers the entire circular subsystem over ℚ.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

variable {s n b h : ℕ} {E : Subfield ℂ} {q μ : ℚ} {P : ℕ → ℚ[X]}

/-- All rational polynomials in π belong to any subfield containing π. -/
theorem poly_pi_mem (hp : (Real.pi : ℂ) ∈ E) (p : ℚ[X]) :
    aeval (Real.pi : ℂ) p ∈ E := by
  induction p using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    exact E.add_mem hP hQ
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, scalar_rat, map_pow, aeval_X]
    exact E.mul_mem (SubfieldClass.ratCast_mem E _) (E.pow_mem hp _)

/-- The two polynomial channels of successive degrees force π itself. -/
theorem extract_pi (hs : 1 < s)
    (h : ∀ i, Modulo E s (fun M => slots s M i)) : (Real.pi : ℂ) ∈ E := by
  obtain ⟨p,hp,hp'⟩ := peak_channel h ⟨0,by omega⟩ (by dsimp; omega)
  obtain ⟨r,hr,hr'⟩ := peak_channel h ⟨1,by omega⟩ (by dsimp; omega)
  have hc : p.natDegree.Coprime r.natDegree := by
    rw [hp,hr]
    change s.Coprime (s-1)
    simpa only [show s-1+1 = s by omega] using (show (s-1+1).Coprime (s-1) from
      Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))
  let F : IntermediateField ℚ ℂ :=
    E.toIntermediateField (fun z => by rw [scalar_rat]; exact SubfieldClass.ratCast_mem E z)
  exact WindowField.recover pi_transcendental (E := F) hp' hr' hc

/-- On the actual rational truncations, a rational left inverse of the
augmented observations recovers every circle coordinate over the subfield. -/
theorem resolve_all (hs : 1 < s) (hs' : 0 < s)
    (L : (Coord s ⊕ Fin (s+2) → ℚ) →ₗ[ℚ] (Coord s → ℚ))
    (hl : ∀ v, L (augmented hs' q μ P n b h v) = v)
    (hy : ∀ j < s+2, Visible E fun M => signal hs' q μ P n b h j (slots s M)) :
    (Real.pi : ℂ) ∈ E ∧ ∀ i, circleLimit s i ∈ E := by
  have ha (i) : Modulo E s (fun M => augmented hs' q μ P n b h (slots s M) i) := by
    rcases i with k|j
    · exact modulo_low E s k
    exact modulo_visible s (hy j.val j.isLt)
  have hv (i : Coord s) : Modulo E s (fun M => slots s M i) := by
    have ht := Modulo.row ((project ℚ i).comp L)
      (y := fun M => augmented hs' q μ P n b h (slots s M)) ha
    simpa only [LinearMap.comp_apply, hl, project, LinearMap.proj_apply] using ht
  have hp := extract_pi hs hv
  refine ⟨hp, ?_⟩
  intro i
  obtain ⟨p,z,_,hz,ht⟩ := hv i
  rw [tendsto_nhds_unique (slots_tendsto s i) ht]
  exact E.add_mem hz (poly_pi_mem hp p)


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
