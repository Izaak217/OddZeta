module

import Batteries.Tactic.Lint
public import OddZeta.RaysRange
public import OddZeta.RaysRealEstimate
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysFiniteCount · v0.3.1

Theorem 8.3 for finite-type slopes on the original real intervals.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


open Witness

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] {α β : ι → ℝ} {u : ℕ → ι → ℝ}
  {a : ℝ} {G : Finset (Option ι × Option ι)}

/-- The full uniform finite-type count. The least common multiple,
minimum radius, and product of the prescribed primes can all vary with X.
The density is bounded below independently of the varying local data. -/
def TypedCount (G : Finset (Option ι × Option ι)) (u : ℕ → ι → ℝ) (a : ℝ) : Prop :=
  ∀ {A c γ σ ε : ℝ}, 0 ≤ A → 0 < c → (a+1)*γ+a*σ < 1 → 0 < ε →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {S : Finset Nat.Primes} {D : ℕ} {P : ι → ℕ} {h : ι → ℝ},
      (primeBase S:ℝ) ≤ X^A → sPart S D = D → (∀ i, sPart S (P i) = P i) →
      coprimeOn G D P → (∀ i, 0 < h i ∧ h i ≤ 1/2) →
      (commonModulus D P:ℝ) ≤ X^γ → c*X^(-σ) ≤ minimumWidth h →
      let ω := graphFactor G S * partDensity S ^ Fintype.card (Option ι)
      let V := realVolume X D P h
      ω ≤ 1 ∧ 1 ≤ X^ε * ω ∧
        |((realRows G S u X D P h).card:ℝ) - ω*V| ≤
          K * V * X^ε * commonModulus D P * (X*(minimumWidth h)^a)^(-1/(a+1))

/-- The finite-type discrepancy, with the displayed exponent of §8.3.
Only the stated inverse-linear phase approximation and the real
Diophantine inequality are needed. -/
theorem FiniteType.count (hf : FiniteType α a) (ha : 1 ≤ a)
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n + β i)))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) : TypedCount G u a := by
  classical
  intro A c γ σ ε hA hc hr hε
  obtain ⟨C,B,hC,hB,he⟩ := hf.real_estimate ha hu hG hA hε
  have hC' := zero_lt_one.trans_le hC
  refine ⟨2*C*B,by positivity,?_⟩
  filter_upwards [he,typedScale_eventually ha hc C hr,eventually_gt_atTop (0:ℝ)]
    with X hest hs hx
  intro S D P h hS hD hP hcop hh hW hsmall
  have hW₀ := commonModulus_pos hD hP
  obtain ⟨ht,ht',ht₀⟩ := minimumWidth_bounds hh
  obtain ⟨L,hL,hscale,hl⟩ := typedScale_floor hx ha hC ht hW₀ (hs hW hsmall)
  obtain ⟨hw,hw',herr⟩ := hest hS hD hP hcop hW₀ hL (dvd_commonModulus D P none)
    (fun i => dvd_commonModulus D P (some i)) ht ht' (fun i => ⟨ht₀ i,(hh i).2⟩) hscale
  exact ⟨hw,hw',optimize_length (abs_nonneg _) hx ht hC' hl herr⟩

end OddZeta.GraphSieve
end

#lint+ docBlameThm
