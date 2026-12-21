module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterRestriction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # A compatible Kummer tower for every nonzero algebraic argument · v3.0.0

The principal logarithm specifies the path. A change of path does not
affect the finite classes. The normalization of the cohomological entry
is adapted to the negative logarithm of the modulus, with denominator two.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Kummer.Source

open PrimeLogs

variable {H J : Subgroup Gamma} {B C : Type} [AddCommGroup B] [AddCommGroup C]
  (S : Source H B)

/-- Nonvanishing survives the distinguished embedding. -/
theorem complex_ne (x : B) : (S.val x : ℂ) ≠ 0 :=
  (map_ne_zero (algebraMap AlgNumbers ℂ)).mpr (S.ne x)

/-- The root determined by the logarithm is algebraic. -/
def lift (x : B) (a : ℕ) : AlgNumbers :=
  ⟨Complex.exp (Complex.log (S.val x : ℂ) / ((2 ^ a : ℕ) : ℂ)),
    mem_algebraicClosure_iff.mpr (by
      apply IsAlgebraic.of_pow (n := 2 ^ a) (by positivity)
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr
      (by positivity : 2 ^ a ≠ 0)), Complex.exp_log (S.complex_ne x)]
      exact mem_algebraicClosure_iff.mp (S.val x).property)⟩

/-- Endpoint of the lifted path. -/
theorem lift_pow (x : B) (a : ℕ) : S.lift x a ^ 2 ^ a = S.val x := by
  apply (algebraMap AlgNumbers ℂ).injective
  rw [map_pow]
  change Complex.exp (Complex.log (S.val x : ℂ) / ((2 ^ a : ℕ) : ℂ)) ^ 2 ^ a = _
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr
      (by positivity : 2 ^ a ≠ 0)), Complex.exp_log (S.complex_ne x)]
  rfl

/-- The chosen lift is nonzero. -/
theorem lift_ne (x : B) (a : ℕ) : S.lift x a ≠ 0 := by
  intro h
  have e := S.lift_pow x a
  rw [h, zero_pow (by positivity : 2 ^ a ≠ 0)] at e
  exact S.ne x e.symm

/-- Successive exponential lifts are compatible. -/
theorem lift_step (x : B) (a : ℕ) : S.lift x (a+1) ^ 2 = S.lift x a := by
  apply Subtype.ext
  change Complex.exp (Complex.log (S.val x : ℂ) / ((2 ^ (a+1) : ℕ) : ℂ)) ^ 2 =
    Complex.exp (Complex.log (S.val x : ℂ) / ((2 ^ a : ℕ) : ℂ))
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

/-- Compactness gives a single exponent for the full radical tower. -/
theorem exists_exponent (x : B) (g : H) :
    ∃ u : ℤ_[2], ∀ a, g.val (S.lift x a) = deck a u * S.lift x a := by
  let T := fun a => {u : ℤ_[2] | g.val (S.lift x a) = deck a u * S.lift x a}
  have hn (a : ℕ) : (T a).Nonempty :=
    deck_transitive (S.ne x) (S.lift_pow x a)
      (show g.val (S.lift x a) ^ 2 ^ a = S.val x by rw [← map_pow, S.lift_pow, S.fixed])
  have hc (a : ℕ) : IsClosed (T a) := by
    obtain ⟨v, hv⟩ := hn a
    have e : T a = {u | deck a u = deck a v} := by
      ext u
      change g.val (S.lift x a) = deck a u * S.lift x a ↔ _
      rw [show g.val (S.lift x a) = deck a v * S.lift x a from hv,
        Set.mem_ofPred_eq, mul_left_inj' (S.lift_ne x a), eq_comm]
    rw [e]
    exact deck_closed a v
  have hs (a : ℕ) : T (a+1) ⊆ T a := by
    intro u hu
    change g.val (S.lift x (a+1)) = deck (a+1) u * S.lift x (a+1) at hu
    change g.val (S.lift x a) = deck a u * S.lift x a
    rw [← S.lift_step x a, map_pow, hu, mul_pow, deck_step]
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hs hn (hc 0).isCompact hc
  exact ⟨u, Set.mem_iInter.mp hu⟩

/-- The Kummer coordinate in the homological convention. -/
def kappa (x : B) (g : H) : ℤ_[2] := Classical.choose (S.exists_exponent x g)

/-- The coordinate records actual Galois action on every lift. -/
theorem kappa_spec (x : B) (g : H) (a : ℕ) :
    g.val (S.lift x a) = deck a (S.kappa x g) * S.lift x a :=
  Classical.choose_spec (S.exists_exponent x g) a

/-- This same coordinate gives all the finite comparisons. -/
theorem kappa_rep (x : B) (a : ℕ) : S.Represents x a (S.kappa x) :=
  ⟨S.lift x a, S.lift_pow x a, fun g => S.kappa_spec x g a⟩

/-- The dyadic action satisfies the cyclotomic cocycle identity. -/
theorem kappa_mul (x : B) (g l : H) :
    S.kappa x (g*l) = S.kappa x g + (chi g.val).val * S.kappa x l := by
  apply PadicInt.ext_of_toZModPow.mp
  intro a
  apply (deck_eq a _ _).mp
  apply mul_right_cancel₀ (S.lift_ne x a)
  rw [← S.kappa_spec, Subgroup.coe_mul, AlgEquiv.mul_apply, S.kappa_spec, map_mul,
    deck_galois, S.kappa_spec, deck_add]
  ac_rfl

/-- The specified path is unchanged under extension of the fixed field. -/
theorem kappa_restrict (h : J ≤ H) (T : Source J C)
    {x : B} {y : C} (he : S.val x = T.val y) (g : J) :
    S.kappa x (Subgroup.inclusion h g) = T.kappa y g := by
  have eq (a : ℕ) : S.lift x a = T.lift y a := by
    apply Subtype.ext
    simp only [lift, he]
  apply PadicInt.ext_of_toZModPow.mp
  intro a
  apply (deck_eq a _ _).mp
  apply mul_right_cancel₀ (S.lift_ne x a)
  rw [← S.kappa_spec, Subgroup.coe_inclusion, eq, T.kappa_spec]

/-- Cohomological entry for minus one half the logarithm of the argument. -/
def entry (x : B) (g : H) : ℚ_[2] := (S.kappa x g : ℚ_[2]) * tate g.val / 2

/-- Exact recovery after increasing the multiple to two. -/
theorem twist (x : B) (g : H) :
    (S.kappa x g : ℚ_[2]) = 2 * ((chi g.val).val : ℚ_[2]) * S.entry x g := by
  have h := twist_mul g.val 1
  rw [pow_one, pow_one] at h
  unfold entry
  linear_combination -(S.kappa x g : ℚ_[2]) * h

/-- The cohomological entry obeys the marked triangular group law. -/
theorem entry_mem (x : B) : S.entry x ∈ entries H 1 := by
  intro g l
  rw [entry, entry, entry, Subgroup.coe_mul, map_mul, S.kappa_mul, PadicInt.coe_add,
    PadicInt.coe_mul, pow_one]
  have h := twist_mul g.val 1
  rw [pow_one, pow_one] at h
  linear_combination ((S.kappa x l : ℚ_[2]) * tate l.val / 2) * h

/-- The negative real logarithm of the modulus in each embedding. -/
def negativeLog {X : Type} (σ : X → Gamma) : B →+ (X → ℂ) where
  toFun x i := -(Real.log ‖(σ i (S.val x) : ℂ)‖ : ℂ)
  map_zero' := by funext i; simp [S.zero]
  map_add' x y := by
    funext i
    have hn (z : B) : ‖(σ i (S.val z) : ℂ)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero (algebraMap AlgNumbers ℂ)).mpr
        ((map_ne_zero (σ i)).mpr (S.ne z)))
    simp only [Pi.add_apply, S.add, map_mul, IntermediateField.coe_mul, norm_mul,
      Real.log_mul (hn x) (hn y), Complex.ofReal_add, neg_add]

/-- Assemble the first weight from actual Kummer entries. Of the two
comparisons only the numerical generator marking remains to be specified. -/
def integral [Module.Finite ℤ B] {I X : Type} (c : I → B) (σ : X → Gamma)
    {v : I → X → ℂ} (hv : ∀ i x, S.negativeLog σ (c i) x = 2 * v i x) :
    IntegralSource H 1 (fun i => S.entry (c i)) v where
  B := B
  c := c
  m := 2
  positive := by decide
  reg := S.negativeLog σ
  hodge := by simpa only [Nat.cast_ofNat] using hv
  z i := S.kappa (c i)
  offset := 0
  twist := by
    intro i g
    rw [Pi.zero_apply, mul_zero, add_zero, pow_one, Nat.cast_ofNat, S.twist]
  red := S.red
  injective := S.injective
  compatible a _ i := S.compatible (S.kappa_rep (c i) a)

end OddZeta.V3.Character.Kummer.Source

#lint+ docBlameThm

