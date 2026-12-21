module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientTwoChoices
public import OddZeta.V3.QuotientPrescribe
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientTailored · v3.0.0

Tailored windows. Normalize the harmonic weight by μ times the top
eta entry. The zeroth filtered sample is exactly κβ(1). The next s,
together with the critical powers of π, determine every coordinate
by linear operations over the original coefficient field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset

variable {F : Type*} [Field F]

variable {s h : ℕ}

/-- Translation by zero leaves all circle data unchanged. -/
theorem move_zero (v : Coord s → F) : move s 0 v = v := by
  funext ⟨t,j⟩
  rw [move_apply, sum_eq_single_of_mem j (mem_univ _)]
  · simp [bin, turn, phase]
  intro k _ hk
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt|hgt
  · simp [bin, zero_pow (show j.val - k.val ≠ 0 by omega)]
  simp [bin, Nat.choose_eq_zero_of_lt hgt]

/-- Prescribed first row including cancellation of the top eta term. -/
def design (hs : 0 < s) (κ μ : F) : (Coord s → F) →ₗ[F] F :=
  κ • project F (first hs) - μ • project F (last hs)

/-- Acceptance of a prescribed row after adding the harmonic contribution. -/
def measured (hs : 0 < s) (h : ℕ) (κ μ : F) (j : ℕ) : (Coord s → F) →ₗ[F] F :=
  μ • project F (last hs) + (design hs κ μ).comp (move s (j*h))

/-- Row zero isolates the first beta coordinate with no residual top contribution. -/
theorem measured_zero (hs : 0 < s) (h : ℕ) (κ μ : F) (v : Coord s → F) :
    measured hs h κ μ 0 v = κ * v (first hs) := by
  change μ * v (last hs) + (κ * move s (0*h) v (first hs) - μ * move s (0*h) v (last hs)) = _
  rw [zero_mul, move_zero]
  ring

/-- Package the known critical data and the next s measured rows. -/
def encode (hs : 0 < s) (h : ℕ) (κ μ : F) :
    (Coord s → F) →ₗ[F] (Coord s ⊕ Fin s → F) :=
  LinearMap.pi fun i => match i with
    | .inl k => (project F k).comp (critical F s)
    | .inr j => measured hs h κ μ (j.val + 1)

/-- At least one of the two rational choices κ=1,2 gives a left inverse
for the measured rows after zero. -/
theorem tailored_decode [CharZero F] (hs : 0 < s) (hh : Odd h) (μ : F) :
    ∃ κ : F, (κ = 1 ∨ κ = 2) ∧
      ∃ L : (Coord s ⊕ Fin s → F) →ₗ[F] (Coord s → F),
        ∀ v, L (encode hs h κ μ v) = v := by
  have ha : ∀ v, critical F s v = 0 → mainRows F hs h v = 0 → v = 0 := by
    intro v hv hm
    apply (pure_of_critical hv).detect hs hh
    intro j hj hjs
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact congrFun hm ⟨k, by omega⟩
  obtain ⟨κ, hk, hκ⟩ := two_choices (mainRows F hs h) (correctionRows hs h μ)
    (critical F s) (endpoint F hs) ha (correction_zero hs h μ)
  have hinj : LinearMap.ker (encode hs h κ μ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    apply hκ v (funext fun i => congrFun hv (.inl i))
    funext j
    have he : measured hs h κ μ (j.val + 1) v = 0 := congrFun hv (.inr j)
    change μ * v (last hs) + (κ * move s ((j.val+1)*h) v (first hs) -
      μ * move s ((j.val+1)*h) v (last hs)) = 0 at he
    change κ * move s ((j.val+1)*h) v (first hs) +
      μ * (v (last hs) - move s ((j.val+1)*h) v (last hs)) = 0
    rw [← he]
    ring
  obtain ⟨L, hl⟩ := (encode hs h κ μ).exists_leftInverse_of_injective hinj
  exact ⟨κ, hk, L, fun v => DFunLike.congr_fun hl v⟩

/-- The entire tailored construction over the base field. The first filtered
row is κβ(1), and the other s rows determine all noncritical data given the
critical ones. The finite formula retains the harmonic contribution exactly. -/
theorem tailored_realization [CharZero F] {ι : Type*} {S : Finset ι} {r d : ι → ℕ}
    {x : ι → F} (hs : 0 < s) (hh : Odd h)
    (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i)
    (hc : ∀ i ∈ S, (x i ^ h) ^ 2 ≠ (-1 : F) ^ (h * r i))
    (b : ℕ) (K : F[X]) (μ : F) :
    let J := circle F s
    let H := grid S r d x
    let W := gridWeights S r d x h
    ∃ (U : F[X]) (κ : F) (L : (Coord s ⊕ Fin s → F) →ₗ[F] (Coord s → F)),
      (κ = 1 ∨ κ = 2) ∧ U.natDegree < 2 * s ∧ (H * U + J).natDegree < (J * H).natDegree ∧
      (∀ v, measured hs h κ μ 0 v = κ * v (first hs)) ∧
      (∀ v, L (encode hs h κ μ v) = v) ∧
      ∀ j M, b + j*h + W.natDegree * h ≤ M →
        window W (corrected (J * H) K (H * U + J) s M) (b + j*h) h =
          W.eval 1 * (K.eval 1 * harmonic F s M) +
            design hs κ μ (move s (j*h) (orbitVector 2 s (-1) (input F s M))) := by
  intro J H W
  obtain ⟨κ, hk, L, hl⟩ := tailored_decode hs hh μ
  obtain ⟨U, hu, hdeg, he⟩ := prescribed_samples hs hr hx hd hc b K (design hs κ μ)
  exact ⟨U, κ, L, hk, hu, hdeg, measured_zero hs h κ μ, hl, he⟩

end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
