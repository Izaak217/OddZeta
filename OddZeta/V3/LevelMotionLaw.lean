module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionGeometry
public import OddZeta.V3.GeneralMotionDynamics
import Mathlib.Tactic.Abel

/-! # Deriving the bilinear law on the entire arithmetic image · v3.0.0

The Tate multiplier of the duality pairing gives the similitude
law on the compact terms. Evaluating the same identity on a moved
pole path determines the full closed action. Thus the polynomial
identities already hold before the parity specialization.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Module
open Beta (Slot index)

variable {Γ K I : Type} [Group Γ] [Field K]
    {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    {P : ∀ i, Polarization K (q i)} {p : Γ → First K q J}
    {ρ : ∀ i, Γ →* End K (Plane K (q i))} {τ : Γ →* Kˣ}

namespace Geometry

variable (R : Geometry P ρ τ p)

include R in
/-- The geometric compact displacement satisfies the crossed law. -/
theorem first : GeneralMotion.Crossed (assemble J ρ) p := by
  intro g h
  funext i j
  exact (R.C i).crossed g h j

include R in
/-- Equivariance on absolute cycles for a single retained puncture. -/
theorem absolute (g : Γ) (i : I) (j : J i) (k : Punct (q i) j)
    (v u : Plane K (q i)) :
    (P i).ψ (ρ i g v) (ρ i g u) = (τ g : K) * (P i).ψ v u := by
  have he := R.equiv g i j k v 0 0 u (ρ i g u)
    (by simp only [zero_smul,zero_add,(R.C i).compact])
  rw [R.closed,(R.pair i j k).absolute,(R.pair i j k).absolute,mul_left_comm (τ g : K)] at he
  exact mul_left_cancel₀ (R.pair i j k).hα he

include R in
/-- All the rotated cross terms transform by the same Tate multiplier. -/
theorem sim (g : Γ) (v u : First K q J) :
    cross P (assemble J ρ g v) (assemble J ρ g u) = (τ g : K) • cross P v u := by
  funext i b
  change (P i).ψ (rotate (P i).ζ (index b.val.2.2) (ρ i g (v i b.val.2.1)))
    (ρ i g (u i b.val.1)) = _
  rw [← (R.C i).compact_rot,R.absolute g i b.val.1 ⟨b.val.2,b.property⟩]
  rfl

variable [CharZero K]

/-- Equivariance against the moved dual path fixes the actual
closed displacement before any restriction to a pure kernel. -/
theorem closed_shift (g : Γ) (i : I) (j : J i) (k : Punct (q i) j)
    (v : Plane K (q i)) (w : Punct (q i) j → K) :
    (R.pair i j k).read (ρ i g v) (R.row i j g (0,v,w)).2.2 =
      (τ g : K) * (R.pair i j k).read v w +
      (P i).ψ (rotate (P i).ζ (index k.val.2) (p g i k.val.1)) (ρ i g v) := by
  apply (R.pair i j k).normalize
  rw [← R.closed]
  apply R.equiv
  simp only [one_smul,map_zero,add_zero,(R.C i).double]

/-- The full central product law, on the same arithmetic elements. -/
theorem second (g h : Γ) :
    R.normalized (g*h) = R.normalized g + (τ g : K) • R.normalized h +
      cross P (p g) (assemble J ρ g (p h)) := by
  funext i b
  rcases b with ⟨⟨j,k⟩,hjk⟩
  let t : Punct (q i) j := ⟨k,hjk⟩
  let w := (R.row i j h (1,0,0)).2.2
  have hs := R.closed_shift g i j t (p h i j) w
  have hm : R.row i j (g*h) (1,0,0) =
      R.row i j g (1,0,0) + R.row i j g (0,p h i j,w) := by
    rw [map_mul,mul_apply_eq_comp,R.marked h,← map_add]
    congr 1
    ext <;> simp [w]
  change (R.pair i j t).read (p (g*h) i j) (R.row i j (g*h) (1,0,0)).2.2 =
    (R.pair i j t).read (p g i j) (R.row i j g (1,0,0)).2.2 +
    (τ g : K) * (R.pair i j t).read (p h i j) w +
    (P i).ψ (rotate (P i).ζ (index t.val.2) (p g i t.val.1)) (ρ i g (p h i j))
  rw [add_assoc,← hs,hm,(R.C i).crossed g h j,Prod.snd_add,Prod.snd_add]
  simp only [Pairing.read,Pi.add_apply,map_add,mul_add]
  abel

/-- All hypotheses on the two relative layers used by the sign argument. -/
theorem dynamics :
    GeneralMotion.Dynamics (assemble J ρ) τ p R.normalized (cross P) where
  sim := R.sim
  first := R.first
  second := R.second

end Geometry
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
