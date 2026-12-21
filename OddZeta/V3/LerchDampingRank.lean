module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingOrbit
public import OddZeta.V3.LerchDampingProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduced rank from primitive valuation tests and conjugate logarithms · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open Filter
open scoped Topology

variable {d e g M Q : ℕ} {A B : ℝ} {t : ℂ}

/-- An ordinary zero limit is incompatible with the geometric bounds of the
two-sided projected series. -/
theorem limit_contradiction (hA : 1 < A) (hB : 2 ≤ B) (hR : tailRatio A B < 1)
    (hg : 0 < g) (he : B * g ≤ e) (ht : ‖t‖ ^ e = A⁻¹) (ht' : ‖t‖ ≤ 1)
    (ht0 : t ≠ 0) (w v : ℕ → ℂ) (hw : w g ≠ 0)
    (hm : ∀ k, ‖w k‖ ≤ ‖w g‖) (hv : ∀ k, ‖v k‖ ≤ ‖w g‖)
    (hl : Tendsto (fun n : ℕ => (∑ k ∈ range n, term t w (e * k + g)) +
      ∑ k ∈ range n, term (star t) v (e * (k + 1) - g)) atTop (𝓝 0)) : False := by
  have hp := positive_tail hB hg he ht w hm
  have hn := negative_tail hB hg he ht ht' w v hv
  have ha : 0 ≤ A⁻¹ := inv_nonneg.mpr (by linarith)
  have ha' := inv_lt_one_of_one_lt₀ hA
  have hs : Summable (fun n : ℕ => term t w (e * n + g)) :=
    (summable_nat_add_iff 1).mp (geometric_bound ha ha' _ hp).1
  have hs' : Summable (fun n : ℕ => term (star t) v (e * (n + 1) - g)) :=
    (geometric_bound ha ha' _ hn).1
  exact projected_nonzero hA hB hR hg he ht ht' ht0 w v hw hm hv
    (tendsto_nhds_unique (hs.hasSum.tendsto_sum_nat.add hs'.hasSum.tendsto_sum_nat) hl)

variable [NeZero e] [NeZero Q] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- After the lower bound B M ≤ e, the maximal Fourier coefficient rules
out an eigenrelation modulo the fixed subspace. The conjugate root may vary with
the unit u, and the modulus condition can be verified separately at each u. -/
theorem arch_rank (hQ : Q = e * M) (hB : 2 ≤ B) (he : B * M ≤ e)
    (χ : AddChar (ZMod e) ℂ) (hi : Function.Injective χ)
    (w : ZMod Q → ℂ) (hw : w ≠ 0) (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (x : ZMod Q → V) (U : Submodule ℂ V)
    (ρ : V →ₗ[ℂ] V) (hρ : ∀ y ∈ U, ρ y = y) (hx : ∀ b, ρ (x b) = x (b + M))
    (hL : ∀ u : (ZMod Q)ˣ, ∃ (t : ℂ) (A : ℝ),
      LogOrbit e x u t ∧ ‖disk t‖ ^ e = A⁻¹ ∧ 1 < A ∧ tailRatio A B < 1) :
    (∑ b, w b • x b) ∉ U := by
  intro hU
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => NeZero.ne Q (by rw [hQ, h, mul_zero])
  have h2 : 2 * M ≤ (e : ℝ) :=
    (mul_le_mul_of_nonneg_right hB (by positivity)).trans he
  have h3 : 2 * M ≤ e := by exact_mod_cast h2
  have hz := fixed_zero (by omega : 1 < e) χ hi w hc x U hU ρ hρ hx
  obtain ⟨g, u, hg, hd, hw', hm⟩ := maximal_frequency hQ χ hi w hw hc
  have hgM := Nat.le_of_dvd hM hd
  have hge : B * g ≤ (e : ℝ) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hgM) (by linarith : 0 ≤ B)).trans he
  obtain ⟨t, A, hlog, ht, hA, hR⟩ := hL u
  have hn : disk t ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (NeZero.ne e)] at ht
    exact (inv_pos.mpr (show 0 < A by linarith)).ne ht
  have hl := rotated_limit hg (by omega : g < e) w x hz u hlog
  exact limit_contradiction hA hB hR hg hge ht (norm_disk_le t) hn
    (fun a => W w (u.val * a)) (fun a => W w (-(u.val * a))) hw'
    (fun _ => hm _) (fun _ => hm _) hl

/-- The reduced rank criterion at any real mass multiplier B ≥ 3.
The primitive tests refer only to nonzero labels and to places killing U.
The logarithm functionals are used after eliminating that fixed subspace. -/
theorem reduced_rank (hQ : Q = e * M) (hd : 0 < d) (hB : 3 ≤ B)
    (χ : AddChar (ZMod e) ℂ) (hi : Function.Injective χ)
    (w : ZMod Q → ℂ) (hw : w ≠ 0) (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (x : ZMod Q → V) (U : Submodule ℂ V)
    (ρ : V →ₗ[ℂ] V) (hρ : ∀ y ∈ U, ρ y = y) (hx : ∀ b, ρ (x b) = x (b + M))
    (D : Ideals d) (S : Finset ℕ) (hne : S.Nonempty) (hpos : ∀ m ∈ S, 0 < m)
    (hM : M ∣ S.lcm id) (ord : D.I → ℕ) (hS : ∀ i ∈ D.places, ord i ∈ S)
    (hl : ∀ m ∈ S, (B * m) ^ d ≤ (D.part ord m : ℝ))
    (ht : ∀ i ∈ D.places, PrimitiveTest e M (D.count i) (e.factorization (D.base i)) w x U)
    (hL : ∀ u : (ZMod Q)ˣ, ∃ (t : ℂ) (A : ℝ),
      LogOrbit e x u t ∧ ‖disk t‖ ^ e = A⁻¹ ∧ 8 / 3 < A) :
    (∑ b, w b • x b) ∉ U := by
  intro hU
  have hp := product_dvd hQ χ hi w hc x U hU D S ord hS ht
  have he := maximal_mass hd (NeZero.pos e) (by linarith : 1 ≤ B) S hne hpos hM _ hl hp
  refine arch_rank hQ (by linarith : 2 ≤ B) he χ hi w hw hc x U ρ hρ hx ?_ hU
  intro u
  obtain ⟨t, A, ha, hb, hA⟩ := hL u
  exact ⟨t, A, ha, hb, by linarith, tailRatio_lt_one hA hB⟩


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
