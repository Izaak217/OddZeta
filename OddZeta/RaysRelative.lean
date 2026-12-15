module

import Batteries.Tactic.Lint
public import OddZeta.RaysFiniteCount
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysRelative · v0.3.1

Relative power savings with a moving set of prescribed primes.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


variable {X a c γ σ ε K E V ω : ℝ} {W : ℕ}

/-- Combine the lower scale bound and the varying density bound.
The two losses of size epsilon come from the absolute estimate and
the reciprocal local density. -/
theorem relative_loss (hx : 0 < X) (ha : 1 ≤ a) (hc : 0 < c) (hk : 0 < K)
    (hE : 0 ≤ E) (hV : 0 < V) (hp : 0 < W) (hw : 1 ≤ X^ε*ω)
    {t : ℝ} (ht : 0 < t) (hW : (W:ℝ) ≤ X^γ) (hs : c*X^(-σ) ≤ t)
    (he : E ≤ K*V*X^ε*W*(X*t^a)^(-1/(a+1))) :
    E * X^(typedGap a γ σ - 2*ε) ≤ (K/(c^a)^((a+1)⁻¹)) * (ω*V) := by
  let b := (c^a)^((a+1)⁻¹)
  have hb : 0 < b := by unfold b; positivity
  rw [show -1/(a+1) = -((a+1)⁻¹) by ring,Real.rpow_neg (by positivity),
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)] at he
  have h₁ : E*b*X^(typedGap a γ σ) ≤ K*V*X^ε := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr hp)
    rw [mul_assoc E, mul_assoc E]
    exact (mul_le_mul_of_nonneg_left (typedScale_lower hx ha hc hW hs) hE).trans he
  have hpow : X^(typedGap a γ σ - 2*ε)*(X^ε*X^ε)=X^(typedGap a γ σ) := by
    rw [← Real.rpow_add hx,← Real.rpow_add hx,show typedGap a γ σ - 2*ε+(ε+ε) =
      typedGap a γ σ by ring]
  apply le_of_mul_le_mul_right _ (show 0 < b*(X^ε*X^ε) by positivity)
  calc
    _ = E*b*X^(typedGap a γ σ) := by rw [← hpow];ring
    _ ≤ K*V*X^ε*(X^ε*ω) := h₁.trans (le_mul_of_one_le_right (by positivity) hw)
    _ = _ := by
      change K*V*X^ε*(X^ε*ω) = K/b * (ω*V) * (b*(X^ε*X^ε))
      field_simp

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {u : ℕ → ι → ℝ} {G : Finset (Option ι × Option ι)}

/-- In the stated power range the discrepancy divided by its own varying
main term decays with every exponent strictly below the geometric gap. -/
theorem TypedCount.relative (hf : TypedCount G u a) (ha : 1 ≤ a)
    {A η : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hη : 0 < η) (hr : η < typedGap a γ σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {S : Finset Nat.Primes} {D : ℕ} {P : ι → ℕ} {h : ι → ℝ},
      (primeBase S:ℝ) ≤ X^A → sPart S D = D → (∀ i, sPart S (P i) = P i) →
      Witness.coprimeOn G D P → (∀ i, 0 < h i ∧ h i ≤ 1/2) →
      (commonModulus D P:ℝ) ≤ X^γ → c*X^(-σ) ≤ minimumWidth h →
      let ω := graphFactor G S * partDensity S ^ Fintype.card (Option ι)
      let V := realVolume X D P h
      0 < ω*V ∧ |((realRows G S u X D P h).card:ℝ)/(ω*V)-1| ≤ K * X^(-η) := by
  let ε := (typedGap a γ σ - η)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hr)
  have hgap := hη.trans hr
  have hr' : (a+1)*γ+a*σ < 1 := by
    unfold typedGap at hgap
    have ht := (lt_div_iff₀ (by linarith : 0 < a+1)).mp (sub_pos.mp hgap)
    linarith
  obtain ⟨B,hB,he⟩ := hf hA hc hr' hε
  refine ⟨B/(c^a)^((a+1)⁻¹),by positivity,?_⟩
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with X hest hx
  intro S D P h hS hD hP hcop hh hW hs
  let ω := graphFactor G S * partDensity S ^ Fintype.card (Option ι)
  let V := realVolume X D P h
  obtain ⟨_,hw,hres⟩ := hest hS hD hP hcop hh hW hs
  have hw' : 0 < ω := pos_of_mul_pos_right (zero_lt_one.trans_le hw) (by positivity)
  have hv : 0 < V := by
    have hd : 0 < D := hD ▸ sPart_pos S D
    refine mul_pos (div_pos hx (by positivity)) (prod_pos (fun i _ => ?_))
    have hp : 0 < P i := hP i ▸ sPart_pos S _
    have := (hh i).1
    positivity
  have hmain := mul_pos hw' hv
  have h₁ := relative_loss hx ha hc hB (abs_nonneg _) hv (commonModulus_pos hD hP)
    hw (minimumWidth_bounds hh).1 hW hs hres
  rw [show typedGap a γ σ - 2*ε = η by unfold ε;ring] at h₁
  refine ⟨hmain,?_⟩
  change |((realRows G S u X D P h).card:ℝ)/(ω*V)-1| ≤ _ 
  rw [div_sub_one hmain.ne',abs_div,abs_of_pos hmain,Real.rpow_neg hx.le,
    ← div_eq_mul_inv,div_le_div_iff₀ hmain (by positivity)]
  exact h₁

end OddZeta.GraphSieve
end

#lint+ docBlameThm
