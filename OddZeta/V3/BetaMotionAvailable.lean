module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionVisible
public import OddZeta.V3.BetaMotionLayers

/-! # Removing the old Tate image in the joint polynomial closure · v3.0.0

For each old increment and first displacement we maintain visibility
of all their simultaneous conjugates, with some central coordinate
which may depend on the conjugating element. This avoids assuming a
formula for the action on unmarked central lifts outside the pure
kernel. A conjugated element times an interpolated power removes
one Tate quotient. The first displacement survives because its
characters are not Tate powers.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {Γ K A X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]

/-- No quotient of the first action has a prescribed Tate character.
This criterion will follow from the individual split characters. -/
def NonTate (D : Γ →* Module.End K X) (τ : Γ →* Kˣ) : Prop :=
  ∀ k : ℤ, ∀ W : Submodule K X, (∀ g v, D g v - ((τ g ^ k : Kˣ) : K) • v ∈ W) → W = ⊤

/-- The first and old coordinates are specified on all conjugates,
while the central displacement is existential for each conjugate. -/
def Available (D : Γ →* Module.End K X) (N : Subgroup Γ) (σ : Γ →* A)
    (x : Γ → X) (z : Γ → Z) (a : A) (v : X) : Prop :=
  ∀ g : Γ, ∃ w : Z, Visible K N σ x z (adjoint K σ g a) (D g v) w

variable {N : Subgroup Γ} {σ : Γ →* A} {x : Γ → X} {z : Γ → Z}
    {B : X →ₗ[K] X →ₗ[K] Z} {a b : A} {v y : X}
    {D : Γ →* Module.End K X} {τ : Γ →* Kˣ}

namespace Available

/-- Forget the requirement on other conjugates. -/
theorem out (ha : Available D N σ x z a v) : ∃ w, Visible K N σ x z a v w := by
  obtain ⟨w,hw⟩ := ha 1
  rw [adjoint_one, map_one] at hw
  exact ⟨w,hw⟩

/-- Closed under the simultaneous conjugation. -/
theorem conj (ha : Available D N σ x z a v) (g : Γ) :
    Available D N σ x z (adjoint K σ g a) (D g v) := by
  intro l
  rw [adjoint_mul, ← mul_apply_eq_comp, ← map_mul]
  exact ha (l*g)

/-- The origin is available. -/
theorem zero (h : Law N x z B) : Available D N σ x z 0 0 := by
  intro g
  rw [map_zero, map_zero]
  exact ⟨0,Visible.zero h⟩

/-- Multiplication adds the first coordinates. -/
theorem mul (ha : Available D N σ x z a v) (hb : Available D N σ x z b y) (h : Law N x z B) :
    Available D N σ x z (a+b+a*b) (v+y) := by
  intro g
  obtain ⟨w,hw⟩ := ha g
  obtain ⟨u,hu⟩ := hb g
  rw [map_add, map_add, map_mul, map_add]
  exact ⟨_,hw.mul hu h⟩

/-- Power interpolation scales the first coordinate and starts with
the same scalar on the current Tate layer. -/
theorem scale [CharZero K] (ha : Available D N σ x z a v) (h : Law N x z B)
    {m : ℕ} (hn : a^(m+1) = 0) (t : K) : Available D N σ x z (rise m a t) (t • v) := by
  intro g
  obtain ⟨w,hw⟩ := ha g
  have hn' : (adjoint K σ g a)^(m+1) = 0 := by rw [← map_pow, hn, map_zero]
  rw [rise_map, map_smul]
  exact ⟨_,hw.scale h hn' t⟩

/-- A genuine group element in the normal kernel gives availability. -/
theorem actual [hN : N.Normal]
    (hx : ∀ g h, h ∈ N → x (g*h*g⁻¹) = D g (x h))
    {h : Γ} (hh : h ∈ N) : Available D N σ x z (σ h - 1) (x h) := by
  intro g
  have he : adjoint K σ g (σ h-1) = σ (g*h*g⁻¹)-1 := by
    rw [map_sub, map_one, map_mul, map_mul]
    rfl
  rw [he, ← hx g h hh]
  exact ⟨_,Visible.actual (hN.conj_mem h hh g)⟩

end Available

namespace TateLayers

variable [CharZero K] (T : TateLayers N σ τ) (D : Γ →* Module.End K X) (h : Law N x z B)

/-- First displacements for which the old increment lies at or below layer d. -/
def active (d : ℕ) : Submodule K X where
  carrier := {v | ∃ a ∈ T.layer d, Available D N σ x z a v}
  zero_mem' := ⟨0,Submodule.zero_mem _,Available.zero h⟩
  add_mem' := by
    rintro v y ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
    refine ⟨_,?_,ha'.mul hb' h⟩
    exact (T.layer d).add_mem ((T.layer d).add_mem ha hb)
      (T.down d (T.mul d _ ha _ (T.start hb)))
  smul_mem' := by
    rintro t v ⟨a,ha,ha'⟩
    exact ⟨_,T.rise_mem ha t,ha'.scale h (T.nilpotent ha) t⟩

/-- Full first rank on the pure kernel suffices to start the induction. -/
theorem active_zero [N.Normal] (hx : ∀ g h, h ∈ N → x (g*h*g⁻¹) = D g (x h))
    (ht : Submodule.span K (x '' (N : Set Γ)) = ⊤) : T.active D h 0 = ⊤ := by
  apply top_unique
  rw [← ht]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨_,T.initial _ hg,Available.actual hx hg⟩

/-- Cancel each graded quotient by a conjugate and a scalar power.
Only noncoincidence with that one Tate character enters the step. -/
theorem active_next (hd : NonTate D τ) {d : ℕ} (ht : T.active D h d = ⊤) :
    T.active D h (d+1) = ⊤ := by
  apply hd (T.weight d)
  intro g v
  have hv : v ∈ T.active D h d := by rw [ht]; exact Submodule.mem_top
  obtain ⟨a,ha,ha'⟩ := hv
  refine ⟨_,T.cancel ha g,?_⟩
  rw [sub_eq_add_neg, ← neg_smul]
  exact (ha'.conj g).mul (ha'.scale h (T.nilpotent ha) _) h

include T h in
/-- All first directions with old increment zero are visible, with
some as yet unspecified central displacement. -/
theorem fixed_old [N.Normal] (hd : NonTate D τ)
    (hx : ∀ g h, h ∈ N → x (g*h*g⁻¹) = D g (x h))
    (ht : Submodule.span K (x '' (N : Set Γ)) = ⊤) (v : X) :
    ∃ w, Visible K N σ x z 0 v w := by
  have he (d : ℕ) : T.active D h d = ⊤ := by
    induction d with
    | zero => exact T.active_zero D h hx ht
    | succ d ih => exact T.active_next D h hd ih
  have hv : v ∈ T.active D h T.depth := by rw [he]; exact Submodule.mem_top
  obtain ⟨a,ha,ha'⟩ := hv
  rw [T.final,Submodule.mem_bot] at ha
  subst a
  exact ha'.out

end TateLayers

end OddZeta.V3.Beta

#lint+ docBlameThm
