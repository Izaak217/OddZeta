module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionEntries

/-! # Tests after translation above the compact identity · v3.0.0

On the compact and Tate kernel the old system can still vary.
The action on an arbitrary right translate is regular in its old,
compact displacement, and central coordinates.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module

variable {Γ K A V X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z]

variable {σ : Γ →* A} {ρ : Γ →* End K V} {R : Γ →* End K X}
    {τ : Γ →* Kˣ} {x : Γ → X} {z : Γ → Z} {B : X →ₗ[K] X →ₗ[K] Z}

namespace Dynamics

variable (D : Dynamics R τ x z B) (C : Copies ρ R)

include D C in
omit [Algebra K A] in
/-- Full left translation above the compact identity, with arbitrary old action. -/
theorem shifted (σ : Γ →* A) (a : Γ) (ha : a ∈ pureKernel ρ τ) (g : Γ) :
    orbit (σ.prod ρ) x z (a*g) =
    ((σ a*σ g,ρ g),x a+x g,z a+z g+B (x a) (x g)) := by
  have hr : ρ a = 1 := ha.1
  have ht : τ a = 1 := ha.2
  simp only [orbit,MonoidHom.prod_apply,map_mul σ,map_mul ρ,D.first a g,D.second a g,C.fixed hr,
    hr,ht,Units.val_one,one_smul,one_mul,one_apply_eq_self]

end Dynamics

namespace Regular

variable [FiniteDimensional K A] {f : Point (A × End K V) X Z → K}

/-- A test above the compact identity when the first shift vanishes. -/
theorem central_test (hf : Regular f) (a : A) (r : End K V) (v : X) (w : Z) :
    Regular (fun y : A × Z => f ((y.1*a,r),v,y.2+w)) := by
  have hp := (PolynomialMap.linear (LinearMap.fst K A Z)).mul (.const a)
  have hz := (PolynomialMap.linear (LinearMap.snd K A Z)).add (.const w)
  exact ((hp.prod (.const r)).prod ((PolynomialMap.const v).prod hz)).pull hf

/-- A test above the compact identity after correcting the central shift. -/
theorem first_test (hf : Regular f) (a : A) (r : End K V) (v : X) (w : Z)
    (B : X →ₗ[K] X →ₗ[K] Z) :
    Regular (fun y : A × X => f ((y.1*a,r),y.2+v,w+B y.2 v)) := by
  have hp := (PolynomialMap.linear (LinearMap.fst K A X)).mul (.const a)
  have hx := PolynomialMap.linear (LinearMap.snd K A X)
  have hz := (PolynomialMap.const w).add (hx.map (B.flip v))
  exact ((hp.prod (.const r)).prod ((hx.add (.const v)).prod hz)).pull hf

end Regular
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
