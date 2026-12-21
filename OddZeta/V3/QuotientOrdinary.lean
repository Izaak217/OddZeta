module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientBenchmark
public import OddZeta.V3.LerchOrdinaryMain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientOrdinary · v3.0.0

The first two rows of the independence ranges for shift windows.
All ordinary grids, of arbitrary even or odd lengths, are allowed together.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {S : Finset ℕ} {r d : ℕ → ℕ} {s : ℕ}



/-- Minimal weight two for odd primes, and four for the prime two. -/
def OrdinaryDepth (s : ℕ) (S : Finset ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ p ∈ S, if p = 2 then d p + 3 ≤ s else d p + 1 ≤ s

/-- Every requested layer clears the endpoint exceptions for its prime. -/
theorem OrdinaryDepth.weight (hd : OrdinaryDepth s S d) (i : Interior S r d) :
    2 ≤ s - i.2.2.val ∧ (i.1.val = 2 → 4 ≤ s - i.2.2.val) := by
  have h := hd i.1 i.1.property
  split at h <;> omega

/-- The ordinary primitive index for a residue and layer. -/
def ordinarySlot (hp : ∀ p ∈ S, Nat.Prime p) (hd : OrdinaryDepth s S d)
    (i : Interior S r d) : Lerch.Kept := by
  have ht : 0 < r i.1 := Nat.zero_lt_of_lt i.2.1.isLt
  have ha : 0 < ((i.2.1.val:ℚ) + 1) / r i.1 := by positivity
  have ha1 : ((i.2.1.val:ℚ) + 1) / r i.1 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast i.2.1.isLt
  obtain ⟨hk,hk'⟩ := hd.weight i
  have hp' := hp i.1 i.1.property
  refine ⟨⟨⟨i.1,s-i.2.2.val,((i.2.1.val:ℚ)+1)/r i.1,1,1,hp',by omega,
    ha,ha1,by decide,DirichletCharacter.isPrimitive_one_level_one⟩,rfl⟩,?_⟩
  simp only [Lerch.Retained]
  by_cases he : ((i.2.1.val:ℚ)+1)/r i.1 = 1
  · refine .inr (.inr ⟨he,?_⟩)
    by_cases ht : i.1.val = 2
    · exact .inr (hk' ht)
    exact .inl ⟨lt_of_le_of_ne hp'.two_le (Ne.symm ht),hk⟩
  by_cases hm : ((i.2.1.val:ℚ)+1)/r i.1 = 1/2
  · exact .inr (.inl ⟨hm,.inr hk⟩)
  exact .inl ⟨hm,he⟩

/-- All indices are distinct, including when the rational fractions reduce. -/
theorem ordinarySlot_injective (hp : ∀ p ∈ S, Nat.Prime p) (hd : OrdinaryDepth s S d) :
    Function.Injective (ordinarySlot (r := r) hp hd) := by
  rintro ⟨p,t,j⟩ ⟨q,u,l⟩ he
  have hpq : p.val = q.val := congrArg (fun i : Lerch.Kept => i.val.val.p) he
  have heq : p = q := Subtype.ext hpq
  subst q
  have hr : 0 < r p := Nat.zero_lt_of_lt t.isLt
  have ht : ((t.val:ℚ)+1)/r p = ((u.val:ℚ)+1)/r p :=
    congrArg (fun i : Lerch.Kept => i.val.val.a) he
  rw [div_left_inj₀ (by positivity),add_left_inj,Nat.cast_inj] at ht
  have hj : s-j.val = s-l.val := congrArg (fun i : Lerch.Kept => i.val.val.k) he
  have hk : 2 ≤ s-j.val := (hd.weight (r := r) ⟨p,t,j⟩).1
  have he' : j = l := Fin.ext (by omega)
  rw [Fin.ext ht,he']

/-- The selected primitive value is the exact rational-shift entry. -/
theorem ordinarySlot_value (hp : ∀ p ∈ S, Nat.Prime p) (hd : OrdinaryDepth s S d)
    (i : Interior S r d) :
    Lerch.keptValue (ordinarySlot hp hd i) =
      shiftList s S r d (primePoint ℚ (fun _ => 1)) (some (.inr i)) := by
  rcases i with ⟨p,t,j⟩
  rw [Lerch.keptValue,Lerch.ordinaryValue,Lerch.Index.value_at_one _ rfl,Lerch.dirichlet_one]
  simp [ordinarySlot,shiftList,primePoint]

/-- The complete ordinary theorem implies independence of the precise
list that gives the algebraic lower bounds on all ordinary grids. -/
theorem ordinary_independent (hp : ∀ p ∈ S, Nat.Prime p) (hd : OrdinaryDepth s S d)
    (r : ℕ → ℕ) (D : Lerch.OrdinaryConclusion) :
    AlgebraicIndependent ℚ (shiftList s S r d (primePoint ℚ (fun _ => 1))) :=
  shiftList_independent (ordinarySlot_injective hp hd) (ordinarySlot_value hp hd) D.joint

open Lerch

/-- Direct application of the complete ordinary Lerch theorem. Its
arithmetic actions and tensor comparisons remain explicit hypotheses. -/
theorem ordinary_from_presentations
    {V P W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {D : Places V P} {E : D.Exterior W}
    {Q : Ordinary.Quadratic D} {H : Ordinary.Archimedean D} {X : ExteriorCoordinates E}
    (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (T : Ordinary.Presentations Q H X)
    (hp : ∀ p ∈ S, Nat.Prime p) (hd : OrdinaryDepth s S d) (r : ℕ → ℕ) :
    AlgebraicIndependent ℚ (shiftList s S r d (primePoint ℚ (fun _ => 1))) :=
  ordinary_independent hp hd r (Ordinary.complete C tc T)


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
