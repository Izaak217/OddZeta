module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchClassRows
import Mathlib.Tactic.Ring

/-! # Reduction to the two arithmetic class lemmas · v3.0.0

The nonendpoint input is the order-independent radical-class rank in the abelian
quotient. The endpoint input involves only unmarked classes at one prime at a time.
The same tests give both the lowest weights and all the higher ordinary rows.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped Classical
open Symbols

variable {I V P U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] {J : Finset Index} {D : Places V P} {E : D.Exterior W}

/-- The two local arithmetic rank inputs. The first uses nonendpoint classes with
their common scalar removed. The second uses the elementary endpoint class modulo
the rational prime. No numerical Lerch values occur in these hypotheses. -/
structure ArithmeticRanks (J : Finset Index) (D : Places V P) where
  /-- A coordinate set on the nonabelian quotient. -/
  U : Type
  /-- Test the nonabelian quotient. -/
  project : V →ₗ[ℂ] (U → ℂ)
  /-- The abelian subspace vanishes there. -/
  abelian : ∀ z ∈ D.space, project z = 0
  /-- Primitive rotation rank across all primes, on a fixed order to avoid repeated
  copies of the same class. -/
  rotation : ∀ {I : Type} [Fintype I] (x : I → Index), Function.Injective x →
    (∀ i, x i ∈ J) → (∀ i, ¬(x i).Endpoint) → ∀ k, (∀ i, (x i).k = k) →
      LinearIndependent ℂ (fun i => project ((x i).baseClass D.v))
  /-- The sign and conductor rank modulo the prime line at a single prime.
  Both the cubic and the marked part of its tower are omitted. -/
  boundary : ∀ {I : Type} [Fintype I] (x : I → Index), Function.Injective x →
    (∀ i, x i ∈ regularPart J) → (∀ i, (x i).Endpoint) → (∀ i, ¬(x i).Special) →
    ∀ k, 3 ≤ k → (∀ i, (x i).k = k) → ∀ q, (∀ i, (x i).prime = q) →
      LinearIndependent ℂ (fun i => D.endpointBase (x i))

namespace ArithmeticRanks

variable (R : ArithmeticRanks J D)

/-- Restore the analytic scalars on the nonendpoint complementary classes. -/
theorem projected [Fintype I] (x : I → Index) (hx : Function.Injective x)
    (hJ : ∀ i, x i ∈ J) (hn : ∀ i, ¬(x i).Endpoint) (k : ℕ) (hk : ∀ i, (x i).k = k) :
    LinearIndependent ℂ (fun i => R.project ((x i).firstClass D.v)) := by
  have hs (i) : ¬(x i).Special := fun h => hn i (.inr h.2.2.1)
  simp only [Index.firstClass_eq _ _ (hs _), map_smul]
  exact scale_independent (R.rotation x hx hJ hn k hk) _ (fun i => (x i).scale_ne_zero)

/-- The first-order nonendpoint rotation rank in the exact normalization used by
the Kummer row. -/
theorem first :
    LinearIndependent ℂ (fun i : RegularFirst J => i.val.val.firstClass (R.project ∘ D.v)) := by
  simp only [← Index.map_firstClass]
  apply R.projected (fun i : RegularFirst J => i.val.val) _ _ _ 1 (fun i => i.property)
  · exact fun _ _ h => Subtype.ext (Subtype.ext h)
  · exact fun i => (Finset.mem_filter.mp i.val.property).1
  · exact fun i he => (show i.val.val.Regular from
      (Finset.mem_filter.mp i.val.property).2).1 ⟨he, i.property⟩

/-- A simultaneous second letter taking the value one on every damping prime in J. -/
def allPrimes (J : Finset Index) (D : Places V P) : Module.Dual ℂ V :=
  ∑ q ∈ J.image Index.prime, D.gauge q

/-- Every requested positive step is detected, including primes used more than once. -/
theorem allPrimes_apply (D : Places V P) (i : Index) (hi : i ∈ J) :
    allPrimes J D (D.v (i.p : ℂ)) = 1 := by
  change allPrimes J D (D.v (i.prime.val : ℂ)) = 1
  simp only [allPrimes, LinearMap.sum_apply, D.gauge_prime, Finset.sum_ite_eq']
  rw [ite_eq_left (Finset.mem_image_of_mem Index.prime hi)]

/-- Rotation coordinates in the first letter, all requested primes in the second. -/
def rotationTest (u : R.U) : Test V ℂ 0 where
  a := (LinearMap.proj u).comp R.project
  b := allPrimes J D
  ls := []
  size := rfl

/-- This choice kills all endpoint pairs without any condition on their coefficients. -/
theorem rotationTest_zero (u : R.U) (x : ℂ) (hx : EndpointArgument x) :
    symbol (-D.v (1 - x)) (D.v x) (R.rotationTest u) = 0 := by
  simp only [symbol, rotationTest, LinearMap.comp_apply, map_neg,
    R.abelian _ (D.arguments hx), D.projected_argument R.abelian hx, neg_zero, map_zero,
    zero_mul, mul_zero, sub_zero]

/-- The surviving second-order evaluations are the first projected classes times
one more nonzero step. -/
theorem rotationTest_apply (i : Index) (hi : i ∈ J) (hs : ¬i.Special) (u : R.U) :
    regularSymbol D.v i (R.rotationTest u) =
      -((i.level : ℂ)⁻¹) * R.project (i.firstClass D.v) u := by
  rw [regularSymbol, i.sample_symbol D.bracket, Index.step, ite_eq_right hs]
  simp only [symbol, rotationTest, LinearMap.comp_apply, LinearMap.proj_apply, map_neg,
    map_smul, D.projected_prime R.abelian i, Pi.zero_apply,
    allPrimes_apply D i hi, smul_eq_mul, List.map_nil, List.prod_nil]
  ring

/-- No independent assumption about rotation ranks at weight two is required. -/
theorem second :
    LinearIndependent ℂ (fun i : RegularSecond J => fun t =>
      regularSymbol D.v i.val.val (R.rotationTest t)) := by
  have hj (i : RegularSecond J) : i.val.val ∈ J := (Finset.mem_filter.mp i.val.property).1
  have hn (i : RegularSecond J) : ¬i.val.val.Endpoint := fun he =>
    (show i.val.val.Regular from (Finset.mem_filter.mp i.val.property).2).2.1 ⟨he, i.property⟩
  have h := R.projected (fun i : RegularSecond J => i.val.val)
    (fun _ _ he => Subtype.ext (Subtype.ext he)) hj hn 2 (fun i => i.property)
  have hs (i : RegularSecond J) : ¬i.val.val.Special := fun h => hn i (.inr h.2.2.1)
  simp only [R.rotationTest_apply _ (hj _) (hs _)]
  exact scale_independent h (fun i => -((i.val.val.level : ℂ)⁻¹))
    (fun _ => neg_ne_zero.mpr (inv_ne_zero (NeZero.ne _)))

/-- At grades at least three the labels all come from the regular sublist. -/
theorem high_regular (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) (t : Labels J D E)
    (ht : 3 ≤ selectedWeight A B t) : (selected A B t).val ∈ regularPart J := by
  rcases t with i | j | k
  · exact i.property
  · have h : (A.pick j).val.Low 1 := (Finset.mem_filter.mp (A.pick j).property).2
    change 3 ≤ (A.pick j).val.k at ht
    rw [h.2] at ht
    omega
  · have h : (B.pick k).val.Low 2 := (Finset.mem_filter.mp (B.pick k).property).2
    change 3 ≤ (B.pick k).val.k at ht
    rw [h.2] at ht
    omega

/-- Detect the nonendpoint part in a quotient and the remaining endpoint part inside
the original space. -/
theorem independent_projected [Fintype I] (L : V →ₗ[ℂ] U) (x : I → V) (P : I → Prop)
    (ha : LinearIndependent ℂ (fun i : {j // ¬P j} => L (x i.val)))
    (hb : LinearIndependent ℂ (fun i : {j // P j} => x i.val))
    (hz : ∀ i, P i → L (x i) = 0) : LinearIndependent ℂ x := by
  let e : {i // ¬P i} ⊕ {i // P i} ≃ I := (Equiv.sumComm ..).trans (Equiv.sumCompl P)
  rw [← linearIndependent_equiv e]
  apply LinearIndependent.of_comp (L.prod (LinearMap.id (R := ℂ) (M := V)))
  exact independent_pair _ ha hb (fun i => hz i.val i.property)

set_option maxHeartbeats 700000 in
include R in
/-- A single prime and a single unmarked grade. The two basic class calculations
suffice to separate their union. -/
theorem prime_rank [Fintype I] (x : I → Index) (hx : Function.Injective x)
    (hJ : ∀ i, x i ∈ regularPart J) (hn : ∀ i, ¬(x i).Special)
    (k : ℕ) (hk : 3 ≤ k) (he : ∀ i, (x i).k = k)
    (q : Nat.Primes) (hq : ∀ i, (x i).prime = q) :
    LinearIndependent ℂ (fun i => D.complementary (x i)) := by
  apply independent_projected R.project _ (fun i => (x i).Endpoint)
  · simp only [D.projected_complement R.abelian]
    exact R.projected (fun i : {i // ¬(x i).Endpoint} => x i.val)
      (hx.comp Subtype.val_injective)
      (fun i => (Finset.mem_filter.mp (hJ i.val)).1)
      (fun i => i.property) k (fun i => he i.val)
  · have hu := R.boundary (fun i : {i // (x i).Endpoint} => x i.val)
      (hx.comp Subtype.val_injective) (fun i => hJ i.val) (fun i => i.property)
      (fun i => hn i.val) k hk (fun i => he i.val) q (fun i => hq i.val)
    have hd (i : {i // (x i).Endpoint}) :=
      D.complementary_endpoint (x i.val) (hn _) i.property
    simp only [hd]
    exact scale_independent hu _ (fun i => (x i.val).scale_ne_zero)
  · exact fun i hi => D.projected_endpoint R.abelian _ (hn i) hi

include R in
/-- Transfer to all original positions of the given higher grade and damping prime. -/
theorem higher (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) (r : ℕ) (hr : 3 ≤ r) :
    D.PrimeRanks (higherIndices A B) r := by
  intro q
  let x := higherIndices A B
  let e := fun j : Places.AtPrime x r q => x j.val.val.val
  have he : Function.Injective e := by
    intro i j h
    exact Subtype.ext (Subtype.ext (Subtype.ext (higherIndices_injective A B h)))
  refine R.prime_rank e he ?_ (fun i => i.val.property) r hr
    (fun i => i.val.val.property) q (fun i => i.property)
  intro i
  have hi : selectedWeight A B i.val.val.val.val = r := i.val.val.property
  exact high_regular A B _ (hr.trans_eq hi.symm)

/-- Produce every class input required by the joint rank theorem from the two
arithmetic lemmas and an algebraic realization of the exterior coordinates. -/
def toClassRanks (C : ExteriorCoordinates E) (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) : ClassRanks J D E A B where
  exterior := C
  U := R.U
  project := R.project
  abelian := R.abelian
  first := R.first
  T := R.U
  rot := R.rotationTest
  vanish := R.rotationTest_zero
  second := R.second
  higher := R.higher A B

end ArithmeticRanks

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
