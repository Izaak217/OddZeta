module

import Batteries.Tactic.Lint
public import OddZeta.PrimitiveMinima
public import OddZeta.RaysBlocks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PrimitiveFamily · v0.3.1

Taking a star graph makes each fraction individually reduced. A strict
upper bound on the real dyadic interval requires discarding its possible
extra endpoint.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Primitive

open Filter Finset Curve Approx
open scoped Topology

open Witness PrimeLogs

variable {ι : Type} [Fintype ι] {α : ι → ℝ} {S : Finset Nat.Primes}

/-- Edges from the denominator to each of the numerators. -/
def star (ι : Type) [Fintype ι] : Finset (Option ι × Option ι) := by
  classical
  exact univ.image (fun i => (none, some i))

/-- No edge of the fraction graph is a loop. -/
theorem simple (e : Option ι × Option ι) (h : e ∈ star ι) : e.1 ≠ e.2 := by
  classical
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  simp

/-- Individual coprimality is exactly the graph prescription. -/
theorem star_iff {D : ℕ} {P : ι → ℕ} :
    coprimeOn (star ι) D P ↔ ∀ i, D.Coprime (P i) := by
  classical
  refine ⟨fun h i => h (none, some i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩), ?_⟩
  intro h e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact h i

variable [Nonempty ι]

/-- A real dyadic block contains a simultaneous approximation with all
fractions reduced, at the scale of the primitive-vector minima. -/
theorem star_upper (C : CoordinateSubspace) (S : Finset Nat.Primes)
    (hF : ∀ i, (α i : ℂ) ∈ curvePeriodField) (hi : AlgebraicIndependent ℚ α)
    {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
      (∀ i, D.Coprime (P i)) → localMass D P ≤ X^(1-δ) →
      ∃ n, HasParts S (linRows α) X D P n ∧
        (∀ i, n.Coprime (round (linRows α n i)).natAbs) ∧
        ∀ i, distZ (linRows α n i) ≤ (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^ε := by
  let κ := min ε (min δ 1)
  have hκ : 0 < κ := lt_min he (lt_min hδ one_pos)
  have hk : κ ≤ min δ 1 := min_le_right _ _
  have hk' : κ ≤ 1 := hk.trans (min_le_right _ _)
  have hp (i) : PhaseData (fun n => linRows α n i) (α i) 0 0 :=
    linear_data (hi.transcendental i) (hF i)
  have ha := GraphSieve.abundant (u := linRows α) C hp (linear_with_one hi)
    simple S hκ hk hk' 1
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℝ), Ray.ceil_top.eventually ha,
    Ray.ceil_top.eventually (ht.eventually (eventually_ge_atTop 1))] with X hx hb hl
  intro D hD P hP hdp hm
  have hw := hb D hD P hP (star_iff.mpr hdp) (Ray.mass_ceil hx hm)
  have hN := (show (1:ℝ) ≤ 1 * Real.log (⌈X⌉₊:ℝ)^4 by
    rw [one_mul]; exact one_le_pow₀ hl).trans_lt hw
  obtain ⟨n,hn,hne⟩ := exists_mem_ne (Nat.one_lt_cast.mp hN) (2*⌈X⌉₊-1)
  obtain ⟨hn₁,hn₂,hn₃,hn₄⟩ := mem_graphRows.mp hn
  have hx' := one_pos.trans_le hx
  obtain ⟨h₁,h₂⟩ := Ray.interior_mem hx'.le hn₁ hne
  refine ⟨n,⟨h₁,h₂,hn₂,fun i => (hn₃ i).2⟩,star_iff.mp hn₄,fun i => ?_⟩
  have hd := localMass_nonneg D P
  have hu := Ray.width_antitone hx' hd hk' (Fintype.card ι)
  have he' := dim_root (Fintype.card_ne_zero (α := ι)) (div_nonneg hd hx'.le) hx hκ
  have hq := (hn₃ i).1
  have hpos : 0 ≤ distZ (linRows α n i) := abs_nonneg _
  have hb' : distZ (linRows α n i) ≤ width (Fintype.card ι) (localMass D P) X κ := by
    linarith only [hpos,hq,hu]
  exact (hb'.trans he'.1).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (min_le_left ε _)) (by positivity))

end OddZeta.Asym.Primitive
end

#lint+ docBlameThm
