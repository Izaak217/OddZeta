module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterRational

/-! # Constructing the Tate extension in a faithful Betti fiber · v3.0.0

An exact faithful rational fiber functor presents morphisms as linear
maps. We use only closure under rational linear combinations, composition
and kernels. The inverse image of the power eigenspace is obtained as
the kernel of the complementary projector composed with residue. Its
two marked arrows and short exactness are proved here. The existence of
the geometric category with this fiber functor remains external.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Betti

/-- Underlying Betti vector space of any Tate line in its marking. -/
abbrev line : Space ℚ where
  carrier := ℚ

/-- Underlying vector space of the indicated subobject. -/
abbrev subspace {X : Space ℚ} (U : Submodule ℚ X) : Space ℚ where
  carrier := U

/-- Data of the faithful Betti functor needed for ordinary kernels.
The tags distinguish structures even when the marked vector space is
the same. Morphism spaces are rational linear subspaces. -/
structure Fiber where
  /-- Objects over the given rational vector space. -/
  Tag : Space ℚ → Type
  /-- Allowed morphisms in the faithful fiber. -/
  hom : ∀ {X Y}, Tag X → Tag Y → Submodule ℚ (X →ₗ[ℚ] Y)
  /-- Identities are morphisms. -/
  id : ∀ {X} (x : Tag X), LinearMap.id ∈ hom x x
  /-- Composition is defined in the fiber. -/
  comp : ∀ {X Y Z} {x : Tag X} {y : Tag Y} {z : Tag Z}
    {g : Y →ₗ[ℚ] Z} {f : X →ₗ[ℚ] Y},
    g ∈ hom y z → f ∈ hom x y → g.comp f ∈ hom x z
  /-- A kernel is represented by its ordinary vector space kernel
  with the universal factorization of maps into it. -/
  kernel : ∀ {X Y} {x : Tag X} {y : Tag Y} {f : X →ₗ[ℚ] Y},
    f ∈ hom x y → ∀ (U : Submodule ℚ X), U = f.ker →
    ∃ u : Tag (subspace U), U.subtype ∈ hom u x ∧
    ∀ {Z} {z : Tag Z} {g : Z →ₗ[ℚ] X}, g ∈ hom z x → ∀ h : ∀ v, g v ∈ U,
      g.codRestrict U h ∈ hom z u

variable {N d : ℕ} {B : Localization ℚ N d}

/-- The unit map from the rational line on the original pair. -/
def unit (B : Localization ℚ N d) : ℚ →ₗ[ℚ] B.E := LinearMap.id.smulRight B.unit

/-- Morphism data on the unprojected motivic localization sequence. -/
structure Marking (B : Localization ℚ N d) where
  /-- The ambient exact faithful realization. -/
  fiber : Fiber
  /-- Trivial object. -/
  trivial : fiber.Tag line
  /-- Tate object of weight d+1. -/
  tate : fiber.Tag line
  /-- The original relative pair. -/
  pair : fiber.Tag B.E
  /-- The full residue group. -/
  torus : fiber.Tag (B.tower.V d)
  /-- Unit inclusion before any pullback. -/
  inc : unit B ∈ fiber.hom trivial pair
  /-- Residue map before any pullback. -/
  res : B.res ∈ fiber.hom pair torus
  /-- The power morphism of the marked torus pair. -/
  power : B.tower.P d ∈ fiber.hom torus torus
  /-- The ordered product line. -/
  top : B.tower.top d ∈ fiber.hom torus tate

namespace Marking

variable (D : Marking B)

/-- Every numerator of the power projector is a morphism. -/
theorem factors (v : ℕ → ℚ) (k : ℕ) :
    numerator (B.tower.P d) v k ∈ D.fiber.hom D.torus D.torus := by
  induction k with
  | zero => exact D.fiber.id _
  | succ k ih =>
    exact D.fiber.comp ih ((D.fiber.hom D.torus D.torus).sub_mem D.power
      ((D.fiber.hom D.torus D.torus).smul_mem (v k) (D.fiber.id _)))

/-- Rational division by the interpolation denominator is allowed. -/
theorem projector (hN : 0 < N) :
    (B.tower.filtered hN d).projector ∈ D.fiber.hom D.torus D.torus :=
  (D.fiber.hom D.torus D.torus).smul_mem _ (D.factors _ _)

/-- A morphism from the original pair whose kernel is the required
extension, with no power endomorphism of the pair itself. -/
def complement (B : Localization ℚ N d) (hN : 0 < N) :=
  (LinearMap.id - (B.tower.filtered hN d).projector).comp B.res

/-- The composite defining the kernel is a morphism. -/
theorem morphism (hN : 0 < N) :
    complement B hN ∈ D.fiber.hom D.pair D.torus :=
  D.fiber.comp ((D.fiber.hom D.torus D.torus).sub_mem (D.fiber.id _) (D.projector hN)) D.res

/-- Exact identification of the ordinary kernel with the geometric pullback. -/
theorem kernel_eq (B : Localization ℚ N d) (hN : 0 < N) (h : B.row B.unit = 1) :
    (B.ambient hN h).D.pullback = (complement B hN).ker := by
  ext x
  rw [Residue.mem_pullback]
  change (B.tower.filtered hN d).projector (B.res x) = B.res x ↔
    B.res x - (B.tower.filtered hN d).projector (B.res x) = 0
  exact (eq_comm.trans sub_eq_zero.symm)

end Marking

/-- Any short exact sequence of a Tate line by the unit with a morphism
to the original relative pair respecting the two endpoint markings. -/
structure Sequence (D : Marking B) where
  /-- Underlying rational middle term. -/
  V : Space ℚ
  /-- Motivic structure on this middle term. -/
  object : D.fiber.Tag V
  /-- Unit inclusion. -/
  inc : ℚ →ₗ[ℚ] V
  /-- Projection to the Tate generator. -/
  proj : V →ₗ[ℚ] ℚ
  /-- Morphism into the ordinary unselected localization. -/
  send : V →ₗ[ℚ] B.E
  /-- The three linear maps belong to the geometric category. -/
  inclusion : inc ∈ D.fiber.hom D.trivial object
  /-- The quotient map is motivic. -/
  projection : proj ∈ D.fiber.hom object D.tate
  /-- The comparison with the ordinary pair is motivic. -/
  morphism : send ∈ D.fiber.hom object D.pair
  /-- Exactness at the first term. -/
  injective : Function.Injective inc
  /-- Exactness at the last term. -/
  surjective : Function.Surjective proj
  /-- Composite of the two arrows. -/
  zero : ∀ c, proj (inc c) = 0
  /-- Exactness in the middle. -/
  exact : ∀ x, proj x = 0 → ∃ c, inc c = x
  /-- Compatibility on the marked unit. -/
  lower : ∀ c, send (inc c) = c • B.unit
  /-- Compatibility on the ordered top quotient. -/
  upper : ∀ x, B.tower.top d (B.res (send x)) = proj x

namespace Marking

variable (D : Marking B)

/-- Kernel construction of a motivic extension carrying both marked
arrows to the unprojected localization. Faithful exact realization
reflects short exactness, so this is tested on the Betti spaces. -/
theorem sequence (hN : 0 < N) (h : B.row B.unit = 1) : Nonempty (Sequence D) := by
  let F : Residue ℚ B.E (B.tower.V d) d := (B.ambient hN h).D
  let U := F.pullback
  obtain ⟨tag,hm,hl⟩ := D.fiber.kernel (D.morphism hN) U (kernel_eq B hN h)
  have hi : ∀ c, unit B c ∈ U := fun c => U.smul_mem c F.unit_mem
  let a := (unit B).codRestrict U hi
  let b := (B.tower.top d).comp (B.res.comp U.subtype)
  refine ⟨⟨subspace U, tag, a, b, U.subtype, hl D.inc hi,
    D.fiber.comp D.top (D.fiber.comp D.res hm), hm, ?_, ?_, ?_, ?_, fun _ => rfl,
    fun _ => rfl⟩⟩
  · intro c e he
    have ht := congrArg (fun x : U => B.row x.val) he
    change B.row (c • B.unit) = B.row (e • B.unit) at ht
    simpa only [map_smul, h, smul_eq_mul, mul_one] using ht
  · intro c
    refine ⟨⟨c • F.lift, U.smul_mem c F.lift_mem⟩, ?_⟩
    change F.A.top (F.res (c • F.lift)) = c
    rw [map_smul, F.res_lift, map_smul, F.A.generator_top, smul_eq_mul, mul_one]
  · intro c
    change B.tower.top d (B.res (c • B.unit)) = 0
    rw [map_smul, B.zero, smul_zero, map_zero]
  · intro x hx
    refine ⟨F.row x.val, Subtype.ext ?_⟩
    change F.A.top (F.res x.val) = 0 at hx
    have he := F.decompose x.property
    rw [hx, zero_smul, add_zero] at he
    exact he.symm

end Marking

end OddZeta.V3.Character.Cube.Betti

#lint+ docBlameThm
