module

import Batteries.Tactic.Lint
public import OddZeta.V3.CompactJet
public import OddZeta.V3.GeneralMotionPolynomial



/-! # From nilpotent directions to the full additive lines · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Compact

open Polynomial
open GeneralMotion (Regular PolynomialMap)
variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]

/-- Membership in the tangent to the polynomial closure at the identity.
Only tests on the original group are used in this definition. -/
def Tangent (K : Type) [Field K] [Algebra K A] (r : G →* A) (v : A) : Prop :=
  ∀ f : A → K, Regular f → (∀ g, f (r g) = 0) →
  ∀ p : K[X], (∀ t : K, p.eval t = f (1 + t • v)) → p.coeff 1 = 0

variable [CharZero K] {r : G →* A} {v : A}

omit [CharZero K] in
/-- For a square-zero direction the affine line is an additive group. -/
theorem law (nil : v*v = 0) (s t : K) :
    (1+s • v)*(1+t • v) = 1+(s+t) • v := by
  rw [mul_add,mul_one,add_mul,one_mul,smul_mul_assoc,mul_smul_comm,nil,smul_zero,
    smul_zero,add_zero,add_smul,add_assoc]

/-- The derivative test can be iterated on the ideal of relations. -/
theorem Tangent.coefficient (tan : Tangent K r v) (nil : v*v = 0)
    {f : A → K} (hf : Regular f) (hz : ∀ g, f (r g) = 0)
    {p : K[X]} (hp : ∀ t, p.eval t = f (1+t • v)) (n : ℕ) : p.coeff n = 0 := by
  induction n generalizing f p with
  | zero =>
    have h := hz 1
    rw [map_one] at h
    rw [coeff_zero_eq_eval_zero,hp,zero_smul,add_zero,h]
  | succ n ih =>
    obtain ⟨q,hq,hreg⟩ := restrict v hf
    have hy (g : G) : (q (r g)).coeff 1 = 0 := by
      let L := (LinearMap.mul K A).flip (r g)
      exact tan _ ((PolynomialMap.linear L).pull hf) (fun s => by
        change f (r s * r g) = 0
        rw [← map_mul,hz]) _ (hq (r g))
    have he (b : K) : q (1 + b • v) = taylor b p := by
      let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
      apply Polynomial.funext
      intro x
      rw [hq,taylor_apply,eval_comp,eval_add,eval_X,eval_C,hp,law nil]
    have hd : p.derivative.coeff n = 0 :=
      ih hreg hy (p := p.derivative) fun t => (taylor_coeff_one t p).symm.trans
        (congrArg (fun z : K[X] => z.coeff 1) (he t).symm)
    rw [coeff_derivative] at hd
    exact (mul_eq_zero.mp hd).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)

/-- A square-zero Lie element integrates without any exponential convergence
or assumption that the elementary matrices are actual Galois images. -/
theorem Tangent.integrate (tan : Tangent K r v) (nil : v*v = 0)
    {f : A → K} (hf : Regular f) (hz : ∀ g, f (r g) = 0) (t : K) :
    f (1 + t • v) = 0 := by
  obtain ⟨p,hp,_⟩ := restrict v hf
  have he (s : K) : (p 1).eval s = f (1 + s • v) := by rw [hp,mul_one]
  have hx : p 1 = 0 := by
    ext n
    rw [tan.coefficient nil hf hz he,coeff_zero]
  rw [← he,hx,eval_zero]

end OddZeta.V3.Compact

#lint+ docBlameThm
