module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientParity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientTwoChoices · v3.0.0

Tailored sampling. After fixing π the harmonic correction affects
only one unknown at the top weight. A rank-one perturbation argument
therefore reduces the s+1 candidate constants in the note to 1 and 2.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset

variable {F : Type*} [Field F]

variable {s h : ℕ}

/-- A linear perturbation controlled by a single coordinate on the unknown
subspace cannot destroy injectivity for two different nonzero scalings. -/
theorem two_choices [CharZero F] {V W Z : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    (A B : V →ₗ[F] W) (S : V →ₗ[F] Z) (L : V →ₗ[F] F)
    (ha : ∀ v, S v = 0 → A v = 0 → v = 0)
    (hb : ∀ v, S v = 0 → L v = 0 → B v = 0) :
    ∃ c : F, (c = 1 ∨ c = 2) ∧ ∀ v, S v = 0 → c • A v + B v = 0 → v = 0 := by
  by_contra hn
  have bad (c : F) (hc : c = 1 ∨ c = 2) :
      ∃ v, S v = 0 ∧ c • A v + B v = 0 ∧ v ≠ 0 := by
    by_contra! hbad
    exact hn ⟨c, hc, hbad⟩
  obtain ⟨v, hsv, hv, hv0⟩ := bad 1 (Or.inl rfl)
  obtain ⟨w, hsw, hw, hw0⟩ := bad 2 (Or.inr rfl)
  rw [one_smul] at hv
  have lv : L v ≠ 0 := by
    intro hz
    rw [hb v hsv hz, add_zero] at hv
    exact hv0 (ha v hsv hv)
  have lw : L w ≠ 0 := by
    intro hz
    rw [hb w hsw hz, add_zero] at hw
    exact hw0 (ha w hsw ((smul_eq_zero.mp hw).resolve_left (by norm_num)))
  have hB : B (L w • v - L v • w) = 0 := by
    apply hb
    · rw [map_sub, map_smul, map_smul, hsv, hsw, smul_zero, smul_zero, sub_zero]
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have hA : L w • v - L v • ((2 : F) • w) = 0 := by
    apply ha
    · rw [map_sub, map_smul, map_smul, map_smul, hsv, hsw, smul_zero, smul_zero, smul_zero, sub_zero]
    rw [map_sub, map_smul, map_smul] at hB
    rw [map_sub, map_smul, map_smul, map_smul, eq_neg_of_add_eq_zero_left hv,
      eq_neg_of_add_eq_zero_left hw, smul_neg, smul_neg, sub_eq_zero.mp hB, sub_self]
  have he := congrArg L hA
  simp only [map_sub, map_smul, map_zero, smul_eq_mul] at he
  apply mul_ne_zero lv lw
  calc
    _ = -(L w * L v - L v * (2 * L w)) := by ring
    _ = 0 := by rw [he, neg_zero]

/-- The coordinates known once π is known, padded by zero. -/
def critical (F : Type*) [Field F] (s : ℕ) : (Coord s → F) →ₗ[F] (Coord s → F) :=
  LinearMap.pi fun i => if (s - 1 - i.2.val) % 2 = i.1.val then LinearMap.proj i else 0

/-- An input with zero known part is pure. -/
theorem pure_of_critical {v : Coord s → F} (hv : critical F s v = 0) : Pure v := by
  intro t k ht
  have he := congrFun hv (t,k)
  simpa [critical, ht] using he

/-- The first beta coordinate, corresponding to derivative order s−1. -/
def first (hs : 0 < s) : Coord s := (0, ⟨s - 1, by omega⟩)

/-- The top eta coordinate, corresponding to derivative order zero. -/
def last (hs : 0 < s) : Coord s := (1, ⟨0, hs⟩)

/-- Projection to a circle coordinate over the specified field. -/
def project (F : Type*) [Field F] (i : Coord s) : (Coord s → F) →ₗ[F] F :=
  LinearMap.proj i

/-- The endpoint coordinate is the sum of the two top entries. On the
pure subspace only one of them is unknown. -/
def endpoint (F : Type*) [Field F] (hs : 0 < s) : (Coord s → F) →ₗ[F] F :=
  project F ((0, ⟨0, hs⟩) : Coord s) + project F (last hs)

/-- Vanishing of this single coordinate kills both entries of weight s. -/
theorem endpoint_zero (hs : 0 < s) {v : Coord s → F} (hv : Pure v)
    (he : endpoint F hs v = 0) (t : Fin 2) : v (t, ⟨0, hs⟩) = 0 := by
  change v (0, ⟨0, hs⟩) + v (1, ⟨0, hs⟩) = 0 at he
  rcases (show (s - 1) % 2 = 0 ∨ (s - 1) % 2 = 1 by omega) with h|h
  · have hz := hv 0 ⟨0, hs⟩ (by simp [h])
    rw [hz, zero_add] at he
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · exact hz
    · exact he
  · have hz := hv 1 ⟨0, hs⟩ (by simp [h])
    rw [hz, add_zero] at he
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · exact he
    · exact hz

/-- Zeroth derivative after translation uses only the two top entries. -/
theorem move_last (hs : 0 < s) (N : ℕ) (v : Coord s → F) :
    move s N v (last hs) = phase F N 1 * v (turn N 1, ⟨0,hs⟩) := by
  rw [last, move_apply, sum_eq_single_of_mem (⟨0,hs⟩ : Fin s) (mem_univ _)]
  · simp [bin]
  intro k _ hk
  have hk' : 0 < k.val := Nat.pos_of_ne_zero (fun he => hk (Fin.ext he))
  simp [bin, Nat.choose_eq_zero_of_lt hk']

/-- The leading first-beta rows at positive indices 1 through s. -/
def mainRows (F : Type*) [Field F] (hs : 0 < s) (h : ℕ) :
    (Coord s → F) →ₗ[F] (Fin s → F) :=
  LinearMap.pi fun j => (LinearMap.proj (first hs)).comp (move s ((j.val + 1) * h))

/-- The remaining correction rows. -/
def correctionRows (hs : 0 < s) (h : ℕ) (μ : F) :
    (Coord s → F) →ₗ[F] (Fin s → F) :=
  LinearMap.pi fun j => μ • (LinearMap.proj (last hs) -
    (LinearMap.proj (last hs)).comp (move s ((j.val + 1) * h)))

/-- The correction vanishes on the pure subspace when its one endpoint is zero. -/
theorem correction_zero (hs : 0 < s) (h : ℕ) (μ : F) (v : Coord s → F)
    (hc : critical F s v = 0) (he : endpoint F hs v = 0) : correctionRows hs h μ v = 0 := by
  funext j
  have ht := endpoint_zero hs (pure_of_critical hc) he
  change μ * (v (last hs) - move s ((j.val + 1) * h) v (last hs)) = 0
  rw [move_last, last, ht, ht, mul_zero, sub_zero, mul_zero]

end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
