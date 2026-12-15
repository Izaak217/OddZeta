module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveFamily
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveHits · v0.3.1

The two scales of the residue discrepancy theorem supply exactly
the seed and parity representatives used in the finite sieve. All
thresholds are uniform in the prescribed parts and excluded indices.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Approx Witness Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [Nonempty ι]
    {α β γ : ι → ℝ} {δ κ : ℝ} {S : Finset Nat.Primes}
    {G : Finset (Option ι × Option ι)}

/-- Supported lattice approximation in one dyadic block, with the
prescribed prime powers, graph and excluded list imposed simultaneously. -/
theorem affine_hit
    (C : CoordinateSubspace) (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α)) (β : ι → ℝ)
    (S : Finset Nat.Primes) (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (hκ : 0 < κ) (hk : κ ≤ δ) (hk' : κ ≤ 1) (K : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) → ∀ Z : Finset ℤ,
          (Z.card:ℝ) ≤ K * (Real.log X)^4 →
          let w := width (Fintype.card ι) (localMass D P) X κ
          ∃ z : Option ι → ℤ, (X:ℝ) ≤ z none ∧ (z none:ℝ) < 2*X ∧ z none ∉ Z ∧
            Near α β (w/4) z ∧ (∀ i, sPart S (z i).natAbs = i.elim D P) ∧
            ∀ e ∈ G, Nat.Coprime (z e.1).natAbs (z e.2).natAbs := by
  classical
  obtain ⟨η,U,hη,hU⟩ := prepare_tail G.card (Fintype.card (Directions ι))
  let T := insert (⟨2,by decide⟩ : Nat.Primes) (S ∪ U)
  have hT : (⟨2,by decide⟩ : Nat.Primes) ∈ T := mem_insert_self _ _
  have hST : S ⊆ T := subset_union_left.trans (subset_insert _ _)
  have hUT : U ⊆ T := subset_union_right.trans (subset_insert _ _)
  have hres (b : ι → ℝ) : ResidueDiscrepancy T (fun n i => α i*n + b i) :=
    residue_discrepancy C T (b := b) hF hi _ (fun _ => by simpa using Err.zero 1)
  let a := κ/4/(Fintype.card (Option ι):ℝ)
  have ha : 0 < a := by unfold a; positivity
  have h₁ := contracted_hits (hres β) hκ (primeBase_pos T)
    (H := fun _ => 1) (by simp only [div_one]; exact tendsto_id)
    (A := 1) (by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
      simpa using Real.one_le_rpow hx (by positivity : 0 ≤ κ/4)) S
  have hs := scale_limit hκ hk' (factor_ge_one ι) (Fintype.card_pos (α := Option ι))
  have h₂ := contracted_hits (hres 0) hκ (Nat.mul_pos (primeBase_pos T) (by decide : 0 < 2))
    hs.1 hs.2 S
  have h₃ := side_budget G.card (Fintype.card (Directions ι)) K ha
  have h₄ : ∀ᶠ X : ℝ in atTop, ∀ i, 2*|α i| + |β i| + 1 ≤ X :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h₁,
    tendsto_natCast_atTop_atTop.eventually h₂, tendsto_natCast_atTop_atTop.eventually h₃,
    tendsto_natCast_atTop_atTop.eventually h₄, eventually_ge_atTop (2:ℕ)]
    with X h1 h2 h3 h4 hx
  intro D hD P hP hc hM Z hZ
  let d := fun i : Option ι => i.elim D P
  let w := width (Fintype.card ι) (localMass D P) X κ
  let H := factor ι * (side a X:ℝ)
  have hd (i : Option ι) : sPart S (d i) = d i := by
    cases i with
    | none => exact hD
    | some i => exact hP i
  have h' {r : ℕ} (hr : sPart S r = r) :=
    supported_adjoin_base T (support_extend hST hr)
  have h'' {r : ℕ} (hr : sPart S r = r) :
      sPart T (r*(primeBase T*2)) = r*(primeBase T*2) := by
    rw [← mul_assoc]
    exact support_double hT (h' hr)
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hw : 0 < w ∧ w ≤ 1 := width_bounds (one_le_mass hD hP) (by linarith) hk hM
  obtain ⟨b,hl,hr,hn,hb⟩ := h1 D hD (h' hD) P hP (fun i => h' (hP i))
    w hw.1 hw.2 rfl (fun i => d i)
  simp only [div_one,mul_one] at hl hr hn
  have hsteps (j : Option ι) := h2 D hD (h'' hD) P hP (fun i => h'' (hP i))
    w hw.1 hw.2 rfl (fun i => (↑(d i * primeBase T):ℤ) * (if i = j then 1 else 0))
  choose x hl' hr' hn' hp using hsteps
  refine family hx' h4 hw.1 hw.2 h3.1 hST hT hUT hU hη (h3.2 Z hZ)
    hd hG hc hl hr hn hb (x := x) ?_ ?_
  · intro j i
    simpa only [d,← mul_assoc,Nat.cast_mul,Nat.cast_ofNat] using hp j i
  · intro j
    have hp' : 0 ≤ (x j none:ℝ) := le_trans (by
      have hH : 0 ≤ H := mul_nonneg (zero_le_one.trans (factor_ge_one ι)) (by positivity)
      exact div_nonneg (Nat.cast_nonneg X) hH) (hl' j)
    refine ⟨by rw [abs_of_nonneg hp']; exact (hr' j).le, fun i => ?_⟩
    simpa only [Pi.zero_apply,add_zero] using hn' j i

end OddZeta.GraphSieve
end

#lint+ docBlameThm
