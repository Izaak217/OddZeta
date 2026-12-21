module

import Batteries.Tactic.Lint
public import OddZeta.V3.CompactIntegrate
public import OddZeta.V3.CompactGenerate
public import OddZeta.V3.CompactTangent
public import OddZeta.V3.GeneralMotionSymplecticSeparation
public import Mathlib.FieldTheory.IsAlgClosed.Basic



/-! # Separation over all preceding rows · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Compact

open Module Symplectic
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
open GeneralMotion (OverAt PolynomialMap)
variable {G A : Type} [Group G] [Ring A] [Algebra K A]
  {σ : G →* A} {ρ : G →* End K V} {P : Form K V}

omit [CharZero K] in
/-- The compact fibre of the closure is multiplicatively closed. -/
theorem over_mul {s t : End K V} (hs : OverAt σ ρ s) (ht : OverAt σ ρ t) :
    OverAt σ ρ (s*t) := by
  intro f hf hz
  let L := LinearMap.mul K (A × End K V) (1,s)
  have h := (PolynomialMap.linear L).pull hf
  have hi (g : G) : f (L (σ g,ρ g)) = 0 := by
    let R := (LinearMap.mul K (A × End K V)).flip (σ g,ρ g)
    apply hs _ ((PolynomialMap.linear R).pull hf)
    intro k
    change f (σ k * σ g,ρ k * ρ g) = 0
    rw [← map_mul,← map_mul,hz]
  have w := ht _ h hi
  change f ((1:A)*1,s*t) = 0 at w
  rwa [mul_one] at w

omit [CharZero K] in
/-- The scalar in the arithmetic action can be split off over the
algebraically closed coefficient field. -/
theorem normalized [IsAlgClosed K] {M : End K V} (c : Kˣ)
    (h : ∀ x y, P.ψ (M x) (M y) = (c:K) * P.ψ x y) :
    ∃ a : K, a ≠ 0 ∧ a • M ∈ Sp P := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (c:K)⁻¹ (by decide : 0 < 2)
  have hn : a ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at ha
    exact (inv_ne_zero c.ne_zero) ha.symm
  refine ⟨a,hn,?_⟩
  intro x y
  simp only [LinearMap.smul_apply,map_smul,smul_eq_mul,h]
  rw [← mul_assoc,← pow_two,ha,inv_mul_cancel_left₀ c.ne_zero]

/-- A single rank-one tangent above the old identity supplies every
symplectic slide in this direction. -/
theorem over_slide {x : V} (h : Tangent K (σ.prod ρ) (0,T P x)) (a : K) :
    OverAt σ ρ (slide P x a) := by
  have hn : (0,T P x) * ((0,T P x) : A × End K V) = 0 := by
    refine Prod.ext (zero_mul _) ?_
    change T P x * T P x = 0
    ext y
    rw [mul_apply_eq_comp,T_apply,T_apply,map_smul,alt,smul_zero,zero_smul,LinearMap.zero_apply]
  intro f hf hz
  have w := h.integrate hn hf hz a
  change f (1 + a • (0:A),slide P x a) = 0 at w
  rwa [smul_zero,add_zero] at w

/-- Passing from joint Lie data to the polynomial fibre of the arithmetic image. -/
theorem separation [IsAlgClosed K] [FiniteDimensional K V]
    {L I : Type} [AddCommGroup L] [Module K L] [LinearOrder I] [Fintype I]
    {D : Joint P L} {U : Submodule K L} {g : ℕ}
    (F : Frame P I) (dim : Fintype.card I = 2*g) (nd : Perfect P)
    (h : D.Cuts g U) (ht : ∀ z ∈ U, Tangent K (σ.prod ρ) (0,D.pr z))
    (sim : ∀ k, ∃ c : Kˣ, ∀ x y, P.ψ (ρ k x) (ρ k y) = (c:K) * P.ψ x y) :
    Separation σ ρ (Sp P) := by
  refine Separation.of_mul (fun _ _ => rfl) ?_ (fun _ hx _ hy => sp_mul hx hy) ?_ ?_
  · intro s hs x y
    rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,map_neg,
      LinearMap.neg_apply,neg_neg,hs]
  · intro k
    obtain ⟨c,hc⟩ := sim k
    exact normalized c hc
  · intro s hs
    apply generated (p := OverAt σ ρ) _ nd _ hs
    · intro x a N hN
      obtain ⟨z,hz,hx⟩ := Joint.separate F dim nd h x
      have hr := ht z hz
      rw [hx] at hr
      exact over_mul (over_slide hr a) hN
    · intro f _ hz
      have he := hz 1
      rwa [map_one,map_one] at he

end OddZeta.V3.Compact

#lint+ docBlameThm
