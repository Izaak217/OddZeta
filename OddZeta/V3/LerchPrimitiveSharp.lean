module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitivePairs
public import OddZeta.V3.LerchPrimitiveArch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact small-prime cutoff multipliers from rational tail estimates · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology

variable {g e : ℕ} {t : ℂ} {V P : Type} [AddCommGroup V] [Module ℂ V]
    {J : Finset Index} {D : Places V P}

/-- An integral square comparison controls the geometric ratio of both
tails for any conjugate real-prime radical. -/
theorem radius_bound (q : Nat.Primes) (ht : t ^ (2 * e) = (q.val : ℂ)⁻¹)
    {r : ℝ} (hr : 0 ≤ r) (hq : 1 ≤ q.val * r ^ 2) : ‖t‖ ^ e ≤ r := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hr
  rw [← pow_mul, Nat.mul_comm e 2, ← norm_pow, ht, norm_inv, Complex.norm_natCast]
  have hpos : 0 < (q.val : ℝ) := by exact_mod_cast q.property.pos
  rw [← one_div, div_le_iff₀ hpos, mul_comm]
  exact hq

/-- The certified majorant at p = 2 and g/e ≤ 8/25. -/
theorem two_tail (he : 0 < e) (hg : 0 < g) (hx : 25 * g ≤ 8 * e)
    (q : Nat.Primes) (ht : t ^ (2 * e) = (q.val : ℂ)⁻¹)
    (w v : ℕ → ℂ) (hw : w g ≠ 0)
    (hm : ∀ k, ‖w k‖ ≤ ‖w g‖) (hv : ∀ k, ‖v k‖ ≤ ‖w g‖)
    (hl : Tendsto (fun n : ℕ => (∑ k ∈ range n, term t w (e * k + g)) +
      ∑ k ∈ range n, term (star t) v (e * (k + 1) - g)) atTop (𝓝 0)) : False := by
  have : NeZero e := ⟨he.ne'⟩
  have hq : 2 ≤ (q.val : ℝ) := by exact_mod_cast q.property.two_le
  have hr := radius_bound q ht (r := 708 / 1000) (by norm_num) (by linarith)
  have hs := reflected he (by decide) hx hr (by norm_num)
    (show (0 : ℝ) ≤ 885 / 1000 by norm_num) (by norm_num)
  have hb : (25 / 8 : ℝ) * g ≤ e := by
    have h : (25 : ℝ) * g ≤ 8 * e := by exact_mod_cast hx
    linarith
  obtain ⟨hp, hF⟩ := six_check (B := 25 / 8) (r := 708 / 1000) (s := 885 / 1000)
    (a := 989 / 1000) (b := 566 / 1000) (c := 423 / 1000) (d := 351 / 1000)
    (e := 312 / 1000) (f := 294 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [pairCost])
  exact sharp_contraction (by norm_num) hg hb hr hs (root_norm q e t ht).2.2
    w v hw hm hv _ hp (by norm_num [six]) hF hl

/-- The certified majorant at every prime at least 3 and g/e ≤ 3/8. -/
theorem odd_tail (he : 0 < e) (hg : 0 < g) (hx : 8 * g ≤ 3 * e)
    (q : Nat.Primes) (hq' : 3 ≤ q.val) (ht : t ^ (2 * e) = (q.val : ℂ)⁻¹)
    (w v : ℕ → ℂ) (hw : w g ≠ 0)
    (hm : ∀ k, ‖w k‖ ≤ ‖w g‖) (hv : ∀ k, ‖v k‖ ≤ ‖w g‖)
    (hl : Tendsto (fun n : ℕ => (∑ k ∈ range n, term t w (e * k + g)) +
      ∑ k ∈ range n, term (star t) v (e * (k + 1) - g)) atTop (𝓝 0)) : False := by
  have : NeZero e := ⟨he.ne'⟩
  have hq : 3 ≤ (q.val : ℝ) := by exact_mod_cast hq'
  have hr := radius_bound q ht (r := 578 / 1000) (by norm_num) (by linarith)
  have hs := reflected he (by decide) hx hr (by norm_num)
    (show (0 : ℝ) ≤ 873 / 1000 by norm_num) (by norm_num)
  have hb : (8 / 3 : ℝ) * g ≤ e := by
    have h : (8 : ℝ) * g ≤ 3 * e := by exact_mod_cast hx
    linarith
  obtain ⟨hp, hF⟩ := six_check (B := 8 / 3) (r := 578 / 1000) (s := 873 / 1000)
    (a := 969 / 1000) (b := 496 / 1000) (c := 350 / 1000) (d := 278 / 1000)
    (e := 238 / 1000) (f := 219 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [pairCost])
  exact sharp_contraction (by norm_num) hg hb hr hs (root_norm q e t ht).2.2
    w v hw hm hv _ hp (by norm_num [six]) hF hl

/-- The sharp archimedean obstruction. The same divisor must satisfy
both inequalities, and is coprime to the period. -/
theorem Failure.sharp (R : Failure J D.v) (H : Ordinary.Archimedean D) :
    ∃ g : ℕ, 0 < g ∧ g ∣ 2 * R.M ∧ g.Coprime R.e ∧
      8 * R.e < 25 * g ∧ (3 ≤ R.q.val → 3 * R.e < 8 * g) := by
  obtain ⟨χ, hi, hc⟩ := R.B.eigen
  obtain ⟨g, u, hg, hd, hn, hm⟩ := maximal_frequency R.B.full' χ hi R.B.w R.B.nonzero hc
  obtain ⟨t, ht, he⟩ := R.equation H u
  refine ⟨g, hg, hd, coprime_divisor R.B.full' χ hi R.B.w hc u hn, ?_, ?_⟩
  · by_contra! h
    exact two_tail (NeZero.pos R.e) hg h R.q ht
      (fun a => W R.B.w (u.val * a)) (fun a => W R.B.w (-(u.val * a))) hn
      (fun _ => hm _) (fun _ => hm _) (he g hg (by omega))
  · intro hq
    by_contra! h
    exact odd_tail (NeZero.pos R.e) hg h R.q hq ht
      (fun a => W R.B.w (u.val * a)) (fun a => W R.B.w (-(u.val * a))) hn
      (fun _ => hm _) (fun _ => hm _) (he g hg (by omega))


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
