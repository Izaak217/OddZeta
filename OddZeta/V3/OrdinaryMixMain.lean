module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixCertificate
public import OddZeta.V3.OrdinaryMixEnclosures
public import OddZeta.V3.OrdinaryMixSlopes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixMain · v3.0.0

The mixed approximation theorem with exact parts, graphs, arbitrary delays,
ordinary real period coefficients and rational oracle selection.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray

variable {ι : Type} [Fintype ι] [Nonempty ι]
    {G : Finset (Option ι × Option ι)} {l : ι → Coordinate}
    {e : ι → Enclosure} {δ ε : ℝ}

/-- The same certified row realizes the product and maximum upper rates
on every sufficiently late real block. -/
def RealRows (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (l : ι → Coordinate) (δ ε : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D →
    ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
      localMass D P ≤ X^(1-δ) → ∃ z, Certificate G S l X D P ε z

/-- The explicitly computed output is certified on every sufficiently late
integer block, uniformly in the prescribed parts. -/
def ComputedRows (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (l : ι → Coordinate) (e : ι → Enclosure) (δ ε : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
    ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
      localMass D P ≤ (X:ℝ)^(1-δ) →
        Certificate G S l X D P ε (output (program l e) G S X D P)

/-- Recover the certificate on an arbitrary real block. -/
theorem real_rows (C : CoordinateSubspace) (hL : Periods l) (hi : InitialLI l)
    (S : Finset Nat.Primes) (hG : ∀ z ∈ G, z.1 ≠ z.2)
    (hδ : 0 < δ) (hε : 0 < ε) : RealRows G S l δ ε := by
  filter_upwards [(real_joint C hL hi S hG hδ hε).2,eventually_gt_atTop (0:ℝ)] with X he hx
  intro D hD P hP hc hM
  obtain ⟨n,a,hl,hu,hd,hg,hlo,hup,hc'⟩ := (he D hD P hP hc hM).2
  exact ⟨(n,a),Nat.cast_pos.mp (hx.trans_le hl),⟨hl,hu⟩,hd,hg,⟨hlo,hup⟩,hc'⟩

/-- The two components of the actual routine output are the index and
all the certified nearest corrections. -/
theorem computed_rows (C : CoordinateSubspace) (hL : Periods l) (hi : InitialLI l)
    (he : Encloses l e) (S : Finset Nat.Primes) (hG : ∀ z ∈ G, z.1 ≠ z.2)
    (hδ : 0 < δ) (hε : 0 < ε) : ComputedRows G S l e δ ε := by
  filter_upwards [(integer_joint C hL hi he S hG hδ hε).2,
    eventually_gt_atTop (0:ℕ)] with X h hx
  intro D hD P hP hc hM
  have ht := (h D hD P hP hc hM).2
  unfold output
  rw [choose_eq]
  obtain ⟨hn,hd,hg,hlo,hup,hc'⟩ := ht
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  refine ⟨hx.trans_le hl,⟨Nat.cast_le.mpr hl,?_⟩,hd,hg,⟨hlo,hup⟩,?_⟩
  · exact_mod_cast hu
  · rw [Nat.ceil_natCast]
    exact hc'

omit [Fintype ι] [Nonempty ι] in
/-- A real block with integral left endpoint has exactly the integral
admissible costs, for every objective and all delays. -/
theorem costs_cast (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (l : ι → Coordinate) (X D : ℕ) (P : ι → ℕ) (F : (ι → ℝ) → ℝ) :
    realCosts G S (values l) X D P F = costs G S (values l) X D P F := by
  ext z
  constructor
  · rintro ⟨n,hl,hu,h⟩
    exact ⟨n,mem_Ico.mpr ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩,h⟩
  · rintro ⟨n,hn,h⟩
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    exact ⟨n,by exact_mod_cast hl,by exact_mod_cast hu,h⟩

/-- The two integer infima are unconditional on the availability of any
rational enclosures. -/
theorem restrict_infima {S : Finset Nat.Primes}
    (h : RealInfima G S (values l) δ ε) : Infima G S (values l) δ ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hx
  intro D hD P hP hc hM
  simpa only [costs_cast] using hx D hD P hP hc hM

/-- Explicit extension of the approximation theorem. Real endpoints,
arbitrary delays and simultaneous denominator heights need no oracle.
Only the executable choice of an integer row uses the brackets. -/
theorem simultaneous (C : CoordinateSubspace) (hL : Periods l) (hi : InitialLI l)
    (S : Finset Nat.Primes) (hG : ∀ z ∈ G, z.1 ≠ z.2)
    (hδ : 0 < δ) (hε : 0 < ε) :
    FreeProduct S (values l) ∧ RealInfima G S (values l) δ ε ∧
      Infima G S (values l) δ ε ∧ RealRows G S l δ ε ∧
      ∀ e, Encloses l e → ComputedRows G S l e δ ε := by
  have hr := (real_joint C hL hi S hG hδ hε).1
  exact ⟨free_product C hL hi S,hr,restrict_infima hr,real_rows C hL hi S hG hδ hε,
    fun _ he => computed_rows C hL hi he S hG hδ hε⟩

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
