module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionPolynomial
import Mathlib.Tactic.Ring

/-! # Forward compact tests and homogenization · v3.0.0

Old inverse entries can be cleared by a common determinant. The
homogenization here applies to all finite sums and products of
linear tests, in arbitrary non-coordinate vector spaces.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module

variable {Γ K A V X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z]

/-- The point (old identity, s) belongs to the joint polynomial closure. -/
def OverAt (σ : Γ →* A) (ρ : Γ →* End K V) (s : End K V) : Prop :=
  ∀ f : A × End K V → K, Regular f → (∀ g, f (σ g,ρ g) = 0) → f (1,s) = 0

/-- Multiplication of a vector polynomial map by a scalar polynomial. -/
theorem PolynomialMap.smul {u : X → Z} (hu : PolynomialMap K u)
    {d : X → K} (hd : Regular d) : PolynomialMap K (fun t => d t • u t) := by
  intro f
  simp only [map_smul,smul_eq_mul]
  exact hd.mul (hu f)

/-- Homogenize a polynomial test with respect to its whole vector argument. -/
theorem Regular.homogenize {f : X → K} (hf : Regular f) :
    ∃ n : ℕ, ∃ p : X × K → K, Regular p ∧ ∀ x d, p (d • x,d) = d^n * f x := by
  induction hf with
  | const c => exact ⟨0,_,Regular.const c,fun x d => by simp⟩
  | linear L =>
    exact ⟨1,_,Regular.linear (L.comp (LinearMap.fst K X K)),
      fun x d => by simp⟩
  | @add f g _ _ ih ik =>
    obtain ⟨m,p,hp,ep⟩ := ih
    obtain ⟨n,q,hq,eq⟩ := ik
    have hd := Regular.linear (LinearMap.snd K X K)
    refine ⟨m+n,_,((hd.pow n).mul hp).add ((hd.pow m).mul hq),?_⟩
    intro x d
    rw [ep,eq,LinearMap.snd_apply,pow_add]
    ring
  | mul _ _ ih ik =>
    obtain ⟨m,p,hp,ep⟩ := ih
    obtain ⟨n,q,hq,eq⟩ := ik
    refine ⟨m+n,_,hp.mul hq,?_⟩
    intro x d
    rw [ep,eq,pow_add]
    ring

/-- A regular adjugate and a denominator equal to one at the identity
remove the need to test inverse old entries separately. -/
theorem OverAt.clear {σ : Γ →* A} {ρ : Γ →* End K V} (h : OverAt σ ρ (-1))
    {d : A → K} {N : A → A} (hd : Regular d) (hN : PolynomialMap K N)
    (he : d 1 = 1) (hi : ∀ a b, a*b = 1 → N a = d a • b) : SignOver σ ρ := by
  intro f hf hz
  obtain ⟨n,p,hp,ep⟩ := hf.homogenize
  have ha := PolynomialMap.linear (LinearMap.fst K A (End K V))
  have hb := PolynomialMap.linear (LinearMap.snd K A (End K V))
  have hδ : Regular (fun y : A × End K V => d y.1) := ha.pull hd
  have hm : PolynomialMap K (fun y : A × End K V => N y.1) := fun L => ha.pull (hN L)
  have hc : PolynomialMap K (fun y : A × End K V => d y.1) := by
    simpa only [smul_eq_mul,mul_one] using (PolynomialMap.const (1 : K)).smul hδ
  have hv := (((ha.smul hδ).prod (hm.prod (hb.smul hδ))).prod hc).pull hp
  have ht := h _ hv (by
    intro g
    change p ((d (σ g) • σ g,N (σ g),d (σ g) • ρ g),d (σ g)) = 0
    rw [hi _ (σ g⁻¹) (by rw [← map_mul,mul_inv_cancel,map_one])]
    exact (ep (σ g,σ g⁻¹,ρ g) (d (σ g))).trans (by rw [hz,mul_zero]))
  change p ((d 1 • (1 : A),N 1,d 1 • (-1 : End K V)),d 1) = 0 at ht
  rw [hi _ 1 (one_mul 1)] at ht
  have hx := (ep ((1 : A),1,(-1 : End K V)) (d 1)).symm.trans ht
  rwa [he,one_pow,one_mul] at hx
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
