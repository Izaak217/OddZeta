module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveApproximation
public import OddZeta.V3.LerchPrimitiveSharp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The conjugate logarithm equations on an eigenspace · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology

variable {V P : Type} [AddCommGroup V] [Module ℂ V] {J : Finset Index}
    {D : Places V P} {q : Nat.Primes} {e L Q : ℕ} [NeZero e] [NeZero Q]
    {χ : AddChar (ZMod e) ℂ} {w w' : ZMod Q → ℂ}

/-- The logarithm equations at all complex embeddings, without a
comparison to a particular ambient bracket space. -/
def Kernel (q : Nat.Primes) (e : ℕ) [NeZero e] (w : ZMod Q → ℂ) : Prop :=
  ∀ g : Gamma, (∑ b, w b * Ordinary.logValue (point q e g b)) = 0

/-- A common rotation-frequency condition. -/
def Eigen (L : ℕ) (χ : AddChar (ZMod e) ℂ) (w : ZMod Q → ℂ) : Prop :=
  ∀ b, w (b + (L : ZMod Q)) = (χ 1)⁻¹ * w b

/-- Every surviving relation satisfies the entire set of logarithmic equations. -/
theorem Failure.kernel (R : Failure J D.v) (H : Ordinary.Archimedean D) :
    Kernel R.q R.e R.B.w := by
  intro g
  obtain ⟨L, hL⟩ := point_test H R.q R.e R.Q g
  have ht := congrArg L R.relation
  simp only [Band.point, map_sum, _root_.map_smul, smul_eq_mul, hL, map_zero] at ht
  exact ht

/-- Subtract two solutions without assuming that the difference still
comes from a primitive character profile. -/
theorem Kernel.sub (h : Kernel q e w) (h' : Kernel q e w') : Kernel q e (w - w') := by
  intro g
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, h g, h' g, sub_zero]

omit [NeZero e] [NeZero Q] in
/-- The difference remains in the same eigenspace. -/
theorem Eigen.sub (h : Eigen L χ w) (h' : Eigen L χ w') : Eigen L χ (w - w') := by
  intro b
  rw [Pi.sub_apply, Pi.sub_apply, h b, h' b, mul_sub]

/-- The Fourier array commutes with subtraction. -/
theorem W_sub (w w' : ZMod Q → ℂ) (v : ZMod Q) :
    W (w - w') v = W w v - W w' v := by
  simp only [W, Pi.sub_apply, sub_mul, sum_sub_distrib]

/-- All zero Fourier entries force the original array to vanish. -/
theorem W_inj (h : ∀ v, W w v = 0) : w = 0 := by
  apply dft.injective
  rw [map_zero]
  ext1 v
  rw [← W_neg, h, Pi.zero_apply]

/-- The projected equation at any conjugate multiplier, even after
taking differences of transformed arrays. -/
theorem Kernel.equation (h : Kernel q e w) (hQ : Q = e * L)
    (hw : Eigen L χ w) (u : (ZMod Q)ˣ) :
    ∃ t : ℂ, t ^ (2 * e) = (q.val : ℂ)⁻¹ ∧
      ∀ g : ℕ, 0 < g → g < e →
        Tendsto (fun n : ℕ =>
          (∑ k ∈ range n, term t (fun a => W w (u.val * a)) (e * k + g)) +
            ∑ k ∈ range n, term (star t) (fun a => W w (-(u.val * a)))
              (e * (k + 1) - g)) atTop (𝓝 0) := by
  obtain ⟨σ, hσ⟩ := Character.Kummer.exists_embedding u
  let a := Ordinary.rad q.val (2 * e)
  have ha : a ^ (2 * e) = (q.val : AlgNumbers)⁻¹ := Subtype.ext (radial_pow _ _)
  have ht : σ a ^ (2 * e) = (q.val : AlgNumbers)⁻¹ := by
    rw [← map_pow, ha, map_inv₀, map_natCast]
  have hr (b : ZMod Q) : σ (Ordinary.ph b) = Ordinary.ph (b * u.val) := by
    rw [hσ _ (Ordinary.ph_pow b)]
    apply Subtype.ext
    change stdAddChar b ^ u.val.val = stdAddChar (b * u.val)
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val, mul_comm]
  have hL := h σ
  simp only [point, map_mul, hr] at hL
  have ht' : (σ a : ℂ) ^ (2 * e) = (q.val : ℂ)⁻¹ := congrArg Subtype.val ht
  exact ⟨σ a, ht', fun _ hg hge => log_limit hQ χ w hw u _ (root_norm q e _ ht').2.1 hL hg hge⟩

/-- Any nonzero logarithmic solution has a large supported divisor at
the maximum of its Fourier array. -/
theorem Kernel.maximum (h : Kernel q e w) (hQ : Q = e * L)
    (hw : Eigen L χ w) (hi : Function.Injective χ) (hn : w ≠ 0) :
    ∃ g : ℕ, ∃ u : (ZMod Q)ˣ, 0 < g ∧ g ∣ L ∧ g.Coprime e ∧
      8 * e < 25 * g ∧ (3 ≤ q.val → 3 * e < 8 * g) ∧ W w (u.val * g) ≠ 0 ∧
      ∀ v, ‖W w v‖ ≤ ‖W w (u.val * g)‖ := by
  obtain ⟨g, u, hg, hd, hn, hm⟩ := maximal_frequency hQ χ hi w hn hw
  obtain ⟨t, ht, he⟩ := h.equation hQ hw u
  refine ⟨g, u, hg, hd, coprime_divisor hQ χ hi w hw u hn, ?_, ?_, hn, hm⟩
  · by_contra! hx
    exact two_tail (NeZero.pos e) hg hx q ht
      (fun a => W w (u.val * a)) (fun a => W w (-(u.val * a))) hn
      (fun _ => hm _) (fun _ => hm _) (he g hg (by omega))
  · intro hq
    by_contra! hx
    exact odd_tail (NeZero.pos e) hg hx q hq ht
      (fun a => W w (u.val * a)) (fun a => W w (-(u.val * a))) hn
      (fun _ => hm _) (fun _ => hm _) (he g hg (by omega))


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
