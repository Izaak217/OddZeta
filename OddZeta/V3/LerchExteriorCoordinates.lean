module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchExteriorTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Faithful rational coordinates and the alternating dual test · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Alternating

open Finset
open scoped Classical

open Primitive Symbols
open scoped TensorProduct


variable {V P I : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}

/-- The endpoint and its complementary factor are nonzero algebraic arguments. -/
theorem arguments {x : ℂ} (hx : EndpointArgument x) :
    x ∈ AlgNumbers ∧ x ≠ 0 ∧ 1 - x ∈ AlgNumbers ∧ 1 - x ≠ 0 := by
  have hn : 1 - x ≠ 0 := sub_ne_zero.mpr fun h ↦ hx.norm_lt.ne (by rw [← h,norm_one])
  obtain ⟨p,hp,z,⟨n,h₀,he⟩,rfl⟩ := hx
  let : NeZero n := ⟨h₀.ne'⟩
  obtain ⟨j,rfl,-⟩ := phase_unique he
  have ht := mul_mem (radial_mem p 2) (phase_mem j)
  exact ⟨ht,mul_ne_zero (radial_ne_zero hp.one_lt 2) (Damping.phase_nonzero j),
    sub_mem (one_mem _) ht,hn⟩

/-- The two inputs of the dilogarithm become simple rational classes. -/
theorem on_endpoint (U : Universal D.v) {x : ℂ} (hx : EndpointArgument x) :
    lift U (D.left x) = (1 : ℂ) ⊗ₜ[ℚ] D.left x ∧
      lift U (D.v x) = (1 : ℂ) ⊗ₜ[ℚ] D.v x := by
  obtain ⟨ha,h₀,hb,h₁⟩ := arguments hx
  exact ⟨by rw [Places.left,map_neg,lift_apply U hb h₁,TensorProduct.tmul_neg],
    lift_apply U ha h₀⟩

/-- Evaluation at all pairs of algebraic-linear functionals. -/
theorem test (U : Universal D.v) (L R : V →ₗ[AlgNumbers] ℂ) :
    ∃ f : Square V →ₗ[AlgNumbers] ℂ, ∀ x, EndpointArgument x →
      f (pair U (D.left x) (D.v x)) =
        L (D.left x) * R (D.v x) - L (D.v x) * R (D.left x) := by
  refine ⟨(evaluation L R).restrictScalars AlgNumbers, fun x hx ↦ ?_⟩
  rw [LinearMap.restrictScalars_apply,pair_apply,map_sub,evaluation_apply,evaluation_apply,
    (on_endpoint U hx).1,(on_endpoint U hx).2]
  simp only [extend_apply]

/-- The tests giving the tensor coordinates relative to a rational basis. -/
def basic (U : Universal D.v) (b : Module.Basis I ℚ V) (i : I × I) : Test V ℂ 0 :=
  ⟨((b.baseChange ℂ).coord i.1).comp (lift U),
    ((b.baseChange ℂ).coord i.2).comp (lift U),[],rfl⟩

/-- The whole tensor square, including its alternating subspace, is read faithfully. -/
def coordinates (b : Module.Basis I ℚ V) : Square V →ₗ[ℂ] (I × I → ℂ) :=
  let B := b.baseChange ℂ
  LinearMap.pi (B.tensorProduct B).coord

/-- Zero coordinates force a zero tensor. -/
theorem coordinates_injective (b : Module.Basis I ℚ V) :
    Function.Injective (coordinates b) := by
  intro x y h
  apply ((b.baseChange ℂ).tensorProduct (b.baseChange ℂ)).repr.injective
  ext i
  exact congrFun h i

/-- The alternating tensor has the exact sign prescribed by the symbolic row. -/
theorem paired (U : Universal D.v) (b : Module.Basis I ℚ V) (i : I × I) (x y : V) :
    coordinates b (pair U x y) i = symbol x y (basic U b i) := by
  obtain ⟨i,j⟩ := i
  simp only [coordinates,LinearMap.pi_apply,Module.Basis.coord_apply,pair_apply,map_sub,
    Module.Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,symbol,basic,
    LinearMap.comp_apply,List.map_nil,List.prod_nil,mul_one]
  ring

/-- In fact every coordinate of an endpoint lies in the rational numbers. -/
theorem rational (U : Universal D.v) (b : Module.Basis I ℚ V) (i : I × I)
    {x : ℂ} (hx : EndpointArgument x) :
    ∃ a : ℚ, coordinates b (pair U (D.left x) (D.v x)) i = (a : ℂ) := by
  obtain ⟨i,j⟩ := i
  refine ⟨b.repr (D.v x) j * b.repr (D.left x) i - b.repr (D.left x) j * b.repr (D.v x) i,?_⟩
  simp only [coordinates,LinearMap.pi_apply,Module.Basis.coord_apply,pair_apply,map_sub,
    Module.Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,
    (on_endpoint U hx).1,(on_endpoint U hx).2,Module.Basis.baseChange_repr_tmul,
    Rat.smul_def,mul_one,Rat.cast_sub,Rat.cast_mul]

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
