module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterFourier
public import OddZeta.V3.CharacterPrimes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Rank of the full primitive list · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open DirichletCharacter Finset

/-- A finite comparison field can be taken at this level.
The extra factor four puts the fourth roots of unity in the field. -/
def level (s : Finset Index) : ℕ := 4 * ∏ i : s, i.val.f

/-- All finite comparison levels are positive, also for the empty family. -/
theorem level_pos (s : Finset Index) : 0 < level s :=
  Nat.mul_pos (by decide) (prod_pos fun i _ => i.val.hf)

/-- Character induction and the reduction of units are at nonzero levels. -/
instance (s : Finset Index) : NeZero (level s) := ⟨(level_pos s).ne'⟩

/-- The common field contains each conductor field. -/
theorem divides {s : Finset Index} (i : s) : i.val.f ∣ level s :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t : s => t.val.f) (mem_univ i)) _

/-- A common-level character is determined by its values on the units.
Primitivity then recovers its original conductor and character. -/
theorem primitive_inj {m : ℕ} [NeZero m] {i k : Index} (hi : i.f ∣ m) (hk : k.f ∣ m)
    (hw : i.j = k.j) (hc : changeLevel hi i.χ = changeLevel hk k.χ) : i = k := by
  have hf : i.f = k.f := by
    have he := congrArg conductor hc
    rw [conductor_changeLevel, conductor_changeLevel, i.prim, k.prim] at he
    exact he
  cases i with
  | mk j f χ _ _ _ _ _ =>
    cases k with
    | mk j' f' χ' _ _ _ _ _ =>
      dsimp only at hf hw hi hk hc
      subst j' f'
      have hh : χ = χ' := changeLevel_injective hi hc
      subst χ'
      rfl

/-- The first factor records the integral weight. Evaluating it at zero
leaves the unweighted matrix of all embeddings. -/
abbrev Sample (s : Finset Index) := Multiplicative ℕ × (ZMod (level s))ˣ

/-- Separate weights and characters simultaneously, using the monoid character
`(n,b) ↦ j^n χ(b)`. Different weights of a single character are thus distinct. -/
def eigen {s : Finset Index} (i : s) : Sample s →* ℂ where
  toFun x := (i.val.j : ℂ) ^ x.1.toAdd * changeLevel (divides i) i.val.χ x.2
  map_one' := by
    change (i.val.j : ℂ) ^ 0 * changeLevel (divides i) i.val.χ (1 : ZMod (level s)) = 1
    rw [pow_zero, map_one, one_mul]
  map_mul' x y := by
    change (i.val.j : ℂ) ^ (x.1.toAdd + y.1.toAdd) *
      changeLevel (divides i) i.val.χ (x.2.val * y.2.val) = _
    rw [pow_add, map_mul]
    ring

/-- Recover the weight by evaluating a single marked element. -/
theorem eigen_weight {s : Finset Index} (i : s) :
    eigen i (Multiplicative.ofAdd 1, 1) = (i.val.j : ℂ) := by
  change (i.val.j : ℂ) ^ 1 * changeLevel (divides i) i.val.χ (1 : ZMod (level s)) = _
  rw [pow_one, map_one, mul_one]

/-- The weight marker is one at the identity of the auxiliary monoid. -/
theorem eigen_units {s : Finset Index} (i : s) (b : (ZMod (level s))ˣ) :
    eigen i (1, b) = changeLevel (divides i) i.val.χ b := by
  change (i.val.j : ℂ) ^ 0 * changeLevel (divides i) i.val.χ b = _
  rw [pow_zero, one_mul]

/-- The missing pole is precisely the trivial direction in the marked list. -/
theorem eigen_ne_one {s : Finset Index} (i : s) : eigen i ≠ 1 := by
  intro h
  have hj : i.val.j = 1 := by
    have hh := eigen_weight i
    rw [h, MonoidHom.one_apply] at hh
    exact_mod_cast hh.symm
  have hc : changeLevel (divides i) i.val.χ = 1 := by
    apply MulChar.ext
    intro b
    rw [← eigen_units, h, MonoidHom.one_apply, MulChar.one_apply b.isUnit]
  exact i.val.regular.elim (fun hn => hn ((changeLevel_eq_one_iff _).mp hc)) (fun hn => hn hj)

/-- Distinct indices stay distinct on the common field. This includes both
members of every nonreal conjugate pair. -/
theorem eigen_injective (s : Finset Index) : Function.Injective (eigen (s := s)) := by
  intro i k h
  apply Subtype.ext
  apply primitive_inj (divides i) (divides k)
  · have hh : (i.val.j : ℂ) = (k.val.j : ℂ) := by rw [← eigen_weight, h, eigen_weight]
    exact_mod_cast hh
  · apply MulChar.ext
    intro b
    rw [← eigen_units, h, eigen_units]

/-- Only a single trivial character is used, even when the prime set is large. -/
def marked (s : Finset Index) : Option s → Sample s →* ℂ
  | none => 1
  | some i => eigen i

/-- Artin independence for all marked primitive directions and the one
trivial character. The prime directions themselves will be treated over ℚ. -/
theorem marked_independent (s : Finset Index) :
    LinearIndependent ℂ (fun i x => marked s i x) := by
  apply (linearIndependent_monoidHom (Sample s) ℂ).comp (marked s)
  rintro (_ | i) (_ | k) h
  · rfl
  · exact (eigen_ne_one k h.symm).elim
  · exact (eigen_ne_one i h).elim
  · exact congrArg some (eigen_injective s h)

/-- A linear combination of actual L-values with distinct marked characters
cannot be constant on the full family of samples. Here the coefficients are
arbitrary complex scalars. -/
theorem constant_relation (s : Finset Index) (c : s → ℂ) (d : ℂ)
    (h : ∀ t : Sample s, d + ∑ i : s, c i * (eigen i t * i.val.value) = 0) :
    ∀ i, c i = 0 := by
  let a : Option s → ℂ := fun x => x.elim d (fun i => c i * i.val.value)
  have hz : ∑ x : Option s, a x • (fun t => marked s x t) = 0 := by
    rw [Fintype.sum_option]
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Pi.zero_apply, a, Option.elim_none, Option.elim_some, marked, MonoidHom.one_apply, mul_one]
    rw [← h t]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  intro i
  have hh : c i * i.val.value = 0 :=
    Fintype.linearIndependent_iff.mp (marked_independent s) a hz (some i)
  exact (mul_eq_zero.mp hh).resolve_right i.val.value_ne

/-- Full rank in rational coordinates for the combined transformation.
Rational rows for primes permit descent after the character directions have
been separated. A rank assumption on the complex period numbers is unnecessary. -/
theorem rows_independent {ι : Type} [Fintype ι] (p : Finset Nat.Primes) (s : Finset Index)
    (v : ι → Sample s → ℂ) (q : p → ι → ℚ) (r : s → ι → AlgNumbers)
    (hq : ∀ i t, ∑ k, (q i k : ℂ) * v k t = primeLog i.val)
    (hr : ∀ i t, ∑ k, (r i k : ℂ) * v k t = eigen i t * i.val.value) :
    LinearIndependent AlgNumbers
      (Sum.elim (fun (i : p) k => (q i k : AlgNumbers)) r) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  have hz : ∀ i : s, c (.inr i) = 0 := by
    have had (t : Sample s) :
        (∑ i : p, (c (.inl i) : ℂ) * primeLog i.val) +
          ∑ i : s, (c (.inr i) : ℂ) * (eigen i t * i.val.value) = 0 := by
      let E := Fintype.linearCombination AlgNumbers (fun k => v k t)
      have he := congrArg E hc
      simp only [map_add, map_sum, map_smul, map_zero] at he
      unfold E at he
      simp only [Fintype.linearCombination_apply, Algebra.smul_def, map_ratCast,
        IntermediateField.algebraMap_apply, hq, hr] at he
      exact he
    intro i
    have he := constant_relation s (fun i => c (.inr i)) _ had i
    exact Subtype.ext he
  simp only [hz, zero_smul, sum_const_zero, add_zero] at hc
  rintro (i | i)
  · exact Fintype.linearIndependent_iff.mp
      (prime_rows (fun x : p => x.val) Subtype.val_injective q (fun k => v k 1)
        (fun j => hq j 1)) (fun x => c (.inl x)) hc i
  · exact hz i

end OddZeta.V3.Character

#lint+ docBlameThm

