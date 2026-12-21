module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticDensity

/-! # Joint polynomial tests on path translations and absolute matrices · v3.0.0

The arithmetic translations form an additive subgroup. Full span
therefore suffices to remove them from a polynomial identity by
interpolation on integer multiples. We then specialize the absolute
matrices while the old solvable coefficient image stays fixed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

/-- A scalar-valued function which is polynomial on each affine line. -/
def LineTest (K : Type) [Field K] {E : Type} [AddCommGroup E] [Module K E]
    (f : E → K) : Prop :=
  ∀ x v, ScalarCurve (fun t : K => f (x + t • v))

namespace LineTest

variable {f g : E → K}

/-- Constants are polynomial on every affine line. -/
theorem const (a : K) : LineTest K (fun _ : E => a) :=
  fun _ _ => ScalarCurve.const a

/-- Every linear coordinate gives a line test. -/
theorem linear (L : E →ₗ[K] K) : LineTest K L := by
  intro x v
  simp only [map_add, map_smul, smul_eq_mul]
  exact (ScalarCurve.const _).add (ScalarCurve.param.mul (ScalarCurve.const _))

/-- The sum of two tests is again a test. -/
theorem add (hf : LineTest K f) (hg : LineTest K g) :
    LineTest K (fun x => f x + g x) := fun x v => (hf x v).add (hg x v)

/-- The product of two tests is again a test. -/
theorem mul (hf : LineTest K f) (hg : LineTest K g) :
    LineTest K (fun x => f x * g x) := fun x v => (hf x v).mul (hg x v)

/-- Translation of the argument preserves the tests. -/
theorem shift (hf : LineTest K f) (a : E) : LineTest K (fun x => f (a+x)) := by
  intro x v
  simpa only [add_assoc] using hf (a+x) v

/-- Scalar multiplication in the argument preserves the tests. -/
theorem scale (hf : LineTest K f) (a : K) : LineTest K (fun x => f (a • x)) := by
  intro x v
  simp only [smul_add, smul_comm a]
  exact hf (a • x) (a • v)

/-- Identities on an additive set containing zero hold throughout its linear span. -/
theorem span [CharZero K] {S : Set E} (h0 : (0 : E) ∈ S)
    (ha : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S) {x : E} (hx : x ∈ Submodule.span K S)
    (hf : LineTest K f) (hz : ∀ v ∈ S, f v = 0) : f x = 0 := by
  induction hx using Submodule.span_induction generalizing f with
  | mem v hv => exact hz _ hv
  | zero => exact hz 0 h0
  | add x y _ _ ih ik =>
    apply ik (hf.shift x)
    intro b hb
    rw [add_comm]
    exact ih (hf.shift b) (fun a h => hz _ (ha b hb a h))
  | smul a x _ ih =>
    apply ih (hf.scale a)
    intro b hb
    have hp (n : ℕ) : n • b ∈ S := by
      induction n with
      | zero => rwa [zero_smul]
      | succ n ih => rw [succ_nsmul]; exact ha _ ih _ hb
    have h := (hf 0 b).on_multiples one_ne_zero (fun n => by
      rw [mul_one, zero_add, Nat.cast_smul_eq_nsmul]
      exact hz _ (hp n)) a
    simpa only [zero_add] using h

end LineTest

variable {Γ I : Type} [Group Γ] {J : I → Type} [CharZero K]
    {ρ : Action Γ K I} {c : Γ → Block K J} {L : Subgroup Γ}

/-- The actual arithmetic translations in the joint kernel are polynomially dense. -/
theorem translation_density (hc : Crossed ρ c) (ht : translations ρ c L = ⊤)
    {f : Block K J → K} (hf : LineTest K f)
    (hz : ∀ g ∈ L, g ∈ kernel ρ → f (c g) = 0) (x : Block K J) : f x = 0 := by
  have hx : x ∈ translations ρ c L := by rw [ht]; exact Submodule.mem_top
  apply LineTest.span _ _ hx hf
  · rintro _ ⟨⟨g,hg,hl⟩,rfl⟩
    exact hz _ hl hg
  · exact ⟨⟨1,(kernel ρ).one_mem,L.one_mem⟩,hc.one⟩
  · rintro _ ⟨⟨g,hg,hl⟩,rfl⟩ _ ⟨⟨h,hh,hm⟩,rfl⟩
    exact ⟨⟨g*h,(kernel ρ).mul_mem hg hh,L.mul_mem hl hm⟩,hc.add hg h⟩

/-- Jointly specialize all first path vectors and absolute matrices.
No choice of an arithmetic lift having zero translation is needed. -/
theorem affine_density [Fintype I] (hc : Crossed ρ c)
    (he : Elementary ρ L) (ht : translations ρ c L = ⊤)
    {f : (I → Mat K) → Block K J → K}
    (hm : ∀ x, Regular (fun M => f M x)) (hp : ∀ M, LineTest K (f M))
    (hz : ∀ g ∈ L, f (fun i => point (ρ i g)) (c g) = 0)
    (M : I → Mat K) (hd : ∀ i, det (M i) = 1) (x : Block K J) : f M x = 0 := by
  refine he.vanish (hm x) ?_ M hd
  intro g hg
  have hs := (hp (fun i => point (ρ i g))).shift (c g)
  have ha (h : Γ) (hl : h ∈ L) (hh : h ∈ kernel ρ) :
      f (fun i => point (ρ i g)) (c g + c h) = 0 := by
    have ha := hz (h*g) (L.mul_mem hl hg)
    have hi (i : I) : ρ i (h*g) = ρ i g := by
      rw [map_mul, (mem_kernel ρ).mp hh, one_mul]
    simpa only [hi, hc.add hh, add_comm (c h)] using ha
  simpa only [add_sub_cancel] using translation_density hc ht hs ha (x - c g)

end OddZeta.V3.Elliptic

#lint+ docBlameThm
