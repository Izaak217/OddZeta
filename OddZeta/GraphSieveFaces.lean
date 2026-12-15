module

import Batteries.Tactic.Lint
public import OddZeta.GraphSievePack
public import OddZeta.GraphSieveEuler
public import OddZeta.WitnessCount
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveFaces · v0.3.1

Uniform control of every face after small integral shifts.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Witness Filter
open scoped Topology

variable {ι ξ : Type} {D : ℕ} {P : ι → ℕ} {α : ι → ℝ}
    {T : Finset (Option ι → ℤ)} {A : ξ → Option ι → ℤ} {L q : ℕ}
    {r lo hi : Option ι → ℝ} {m : Option ι → ℕ}

/-- The row geometry needed for boundary control. Coordinates on the
index and all error axes admit a perturbation of size r/L. -/
structure Window (T : Finset (Option ι → ℤ)) (α : ι → ℝ) (D : ℕ) (P : ι → ℕ)
    (m : Option ι → ℕ) (L : ℕ) (r lo hi : Option ι → ℝ) : Prop where
  /-- Each original row belongs to the unshifted divisibility lattice. -/
  div : ∀ z ∈ T, dividesRow D P z
  /-- Each shift belongs to the same lattice. -/
  step : ∀ l : Option ι, (l.elim D P) ∣ m l
  /-- Every interval has length at most twice the supplied radius. -/
  length : ∀ l, hi l - lo l ≤ 2*r l
  /-- The original set lies within a margin of the affine window. -/
  cap : ∀ z ∈ T, ∀ l,
    lo l - r l/L ≤ linear α z l ∧ linear α z l ≤ hi l + r l/L
  /-- A congruent translate strictly inside the eroded window is retained. -/
  fill : ∀ z ∈ T, ∀ y, (∀ l, (m l:ℤ) ∣ y l - z l) →
    (∀ l, lo l + r l/L < linear α y l ∧ linear α y l < hi l - r l/L) → y ∈ T

variable [Fintype ξ] [DecidableEq ξ]

/-- Short homogeneous generators, expressed in the same linear forms
as the original window. -/
def Steps (A : ξ → Option ι → ℤ) (α : ι → ℝ) (m : Option ι → ℕ)
    (L : ℕ) (r : Option ι → ℝ) : Prop :=
  (∀ j l, (m l:ℤ) ∣ A j l) ∧
    ∀ j l, |linear α (A j) l| ≤ r l / (Fintype.card ξ * (L:ℝ))

omit [DecidableEq ξ] in
/-- Row translations preserve the shift congruences. -/
theorem Steps.divides (hs : Steps A α m L r) (t : ξ → ℕ) (l : Option ι) :
    (m l:ℤ) ∣ shift A t l :=
  dvd_sum fun j _ => dvd_mul_of_dvd_left (hs.1 j l) _

omit [DecidableEq ξ] in
/-- The scaled coordinates of a parameter shift are finite sums. -/
theorem linear_shift (α : ι → ℝ) (A : ξ → Option ι → ℤ) (t : ξ → ℕ)
    (l : Option ι) : linear α (shift A t) l = ∑ j, (t j:ℝ) * linear α (A j) l := by
  cases l with
  | none =>
    simp only [linear,Option.elim_none,shift,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  | some i =>
    simp only [linear,Option.elim_some,shift,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
      mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring

/-- Total movement of each form for an arbitrary short parameter. -/
theorem Steps.bound [Nonempty ξ] (hs : Steps A α m L r) (hL : 0 < L)
    {t : ξ → ℕ} (ht : t ∈ box ξ q) (l : Option ι) :
    |linear α (shift A t) l| ≤ r l * q / L := by
  rw [linear_shift]
  have hh (j : ξ) : |(t j:ℝ)| ≤ q := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (mem_box.mp ht j).le
  refine (combination_bound (fun j => hs.2 j l) hh).trans_eq ?_
  field_simp

/-- Intervals with a one-cell margin lie in a uniform neighborhood
of their lower endpoints. -/
theorem Window.inside (hw : Window T α D P m L r lo hi) (hL : 0 < L)
    (hr : ∀ l, 0 < r l) {x : Option ι → ℤ} (hx : x ∈ T) (l : Option ι) :
    |linear α x l - lo l| ≤ 3*r l := by
  have he := div_le_self (hr l).le (by exact_mod_cast hL : (1:ℝ) ≤ L)
  obtain ⟨h₁,h₂⟩ := hw.cap x hx l
  exact abs_le.mpr (by constructor <;> linarith only [he,h₁,h₂,hw.length l,hr l])

/-- Backward shifts remain in the original divisibility lattice. -/
theorem Window.back_div (hw : Window T α D P m L r lo hi) (hs : Steps A α m L r)
    {x : Option ι → ℤ} (hx : x ∈ back T A q) :
    dividesRow D P x := by
  obtain ⟨z,hz,t,_,rfl⟩ := mem_back.mp hx
  intro l
  have hm : (↑(l.elim D P):ℤ) ∣ (m l:ℤ) := by exact_mod_cast hw.step l
  exact dvd_sub (hw.div z hz l) (hm.trans (hs.divides t l))

/-- The full backward expansion stays in one bounded window. -/
theorem Window.back_inside [Nonempty ξ] (hw : Window T α D P m L r lo hi)
    (hs : Steps A α m L r) (hL : 0 < L) (hr : ∀ l, 0 < r l)
    (hq : q ≤ 2*L) {x : Option ι → ℤ} (hx : x ∈ back T A q) :
    Within α r lo x := by
  obtain ⟨z,hz,t,ht,rfl⟩ := mem_back.mp hx
  intro l
  have h₀ : r l*q/L ≤ 2*r l := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < L)]
    have h : (q:ℝ) ≤ 2*L := by exact_mod_cast hq
    linarith only [mul_le_mul_of_nonneg_left h (hr l).le]
  have h₁ := abs_le.mp ((hs.bound hL ht l).trans h₀)
  have h₂ := abs_le.mp (hw.inside hL hr hz l)
  rw [linear_sub,abs_le]
  constructor <;> linarith only [h₁,h₂,hr l]

/-- If a small congruent movement exits the set, both endpoints of
the movement lie close to a common face. -/
theorem Window.exits (hw : Window T α D P m L r lo hi)
    (hL : 0 < L) (hr : ∀ l, 0 < r l) (hq : 0 < q)
    {x y : Option ι → ℤ} (hx : x ∈ T) (hy : y ∉ T)
    (hm : ∀ l, (m l:ℤ) ∣ y l - x l)
    (ht : ∀ l, |linear α y l - linear α x l| ≤ r l*q/L) :
    ∃ l : Option ι, ∃ c : Bool,
      let a := if c then hi l else lo l
      |linear α x l - a| ≤ 8*(q/(L:ℝ)*r l) ∧
      |linear α y l - a| ≤ 8*(q/(L:ℝ)*r l) := by
  have he := mt (hw.fill x hx y hm) hy
  obtain ⟨l,hl⟩ := not_forall.mp he
  have h₀ : r l/L ≤ r l*q/L := div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (hr l).le (by exact_mod_cast hq)) (by positivity)
  have h₁ := abs_le.mp (ht l)
  have h₂ := hw.cap x hx l
  have h₃ : q/(L:ℝ)*r l = r l*q/L := by ring
  have h₄ : 0 ≤ r l*q/L := by have := hr l; positivity
  refine ⟨l,?_⟩
  rcases not_and_or.mp hl with h | h
  · refine ⟨false,?_⟩
    simp only [Bool.false_eq_true,ite_false,h₃,abs_le]
    exact ⟨by constructor <;> linarith,by constructor <;> linarith⟩
  · refine ⟨true,?_⟩
    simp only [ite_true,h₃,abs_le]
    exact ⟨by constructor <;> linarith,by constructor <;> linarith⟩

end OddZeta.GraphSieve
end

#lint+ docBlameThm
