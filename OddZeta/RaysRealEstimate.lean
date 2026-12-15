module

import Batteries.Tactic.Lint
public import OddZeta.RaysIntegerEstimate
public import OddZeta.RaysTransition
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysRealEstimate · v0.3.1

The length estimate with real dyadic endpoints.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


open Witness

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ι → ℝ} {u : ℕ → ι → ℝ}
  {a A ε : ℝ} {G : Finset (Option ι × Option ι)}

/-- Transfer to the literal real interval without an additive error
or any new dependence on the prescribed prime set. -/
theorem FiniteType.real_estimate (hf : FiniteType α a) (ha : 1 ≤ a)
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n + β i)))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C B : ℝ, 1 ≤ C ∧ 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {S : Finset Nat.Primes} {D W L : ℕ} {P : ι → ℕ} {t : ℝ} {h : ι → ℝ},
      (primeBase S:ℝ) ≤ X^A → sPart S D = D → (∀ i, sPart S (P i) = P i) →
      coprimeOn G D P → 0 < W → 8 ≤ L → D ∣ W → (∀ i, P i ∣ W) → 0 < t → t ≤ 1 →
      (∀ i, t ≤ h i ∧ h i ≤ 1/2) → C*((W:ℝ)*L)^(a+1) ≤ X*t^a →
      let ω := graphFactor G S * partDensity S ^ Fintype.card (Option ι)
      ω ≤ 1 ∧ 1 ≤ X^ε * ω ∧
        |((realRows G S u X D P h).card:ℝ) - ω * realVolume X D P h| * L ≤
          B * realVolume X D P h * X^ε := by
  obtain ⟨C,B,hC,hB,h⟩ :=
    hf.integer_estimate ha hu hG (show 0 ≤ 2*A by positivity) hε
  have hp := packCost_pos ι
  refine ⟨2*C,B+6*packCost ι,by linarith,by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N:ℝ),eventually_ge_atTop (2:ℝ)] with X hx hx'
  intro S D W L P t h hS hD hP hc hW hL hd hpd ht ht' hh hscale
  let n := ⌊X⌋₊
  have hx₀ : 0 < X := by linarith
  have hn : N ≤ n := Nat.le_floor hx
  have hn' : 2 ≤ n := Nat.le_floor (by exact_mod_cast hx')
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn'
  have hn₁ : (1:ℝ) ≤ n := by linarith
  have hl : (n:ℝ) ≤ X := Nat.floor_le hx₀.le
  have hr : X < n + 1 := Nat.lt_floor_add_one _
  have hs := hS.trans (endpoint_height hA hx₀.le hn₂ hr)
  have he : C*((W:ℝ)*L)^(a+1) ≤ n*t^a := by
    have ha' : X ≤ 2*n := by linarith
    linarith only [hscale,mul_le_mul_of_nonneg_right ha' (show 0 ≤ t^a by positivity)]
  obtain ⟨hw,hw',hfloor,hest⟩ := hN n hn hs hD hP hc hW hL hd hpd ht ht' hh he
  have hh' (i) := And.intro (ht.trans_le (hh i).1) (hh i).2
  have hw₀ := mul_pos (graphFactor_bounds hG S).1
    (pow_pos (partDensity_pos S) (Fintype.card (Option ι)))
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hl hε.le
  obtain ⟨hv,hv'⟩ := endpoint_volume hl hr hD hP hh'
  exact ⟨hw,hw'.trans (mul_le_mul_of_nonneg_right hpow hw₀.le),
    endpoint_cost (by omega) hp.le hB.le (volume_limits n hD hP hh').1 hv hv'
      (Real.one_le_rpow hn₁ hε.le) hpow hw₀.le hw hfloor
      (endpoint_count G S u D P h hl hr) hest⟩

end OddZeta.GraphSieve
end

#lint+ docBlameThm
