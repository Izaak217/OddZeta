module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingRows
public import OddZeta.V3.LerchDampingFull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full Fourier block of complementary classes modulo fixed units · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {d N M Q : ℕ} [NeZero N] [NeZero Q] {A : ℝ} {t η : ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {v : ℂ → V} {U : Submodule ℂ V} {I : Type*} [Fintype I]

/-- Independence of all selected shifts and phases, with the exact convention
on the last shift. -/
theorem phase_rows_rank (hd : 0 < d) (hv : IsBracket v) (ht : Radical t)
    (ha : t ∈ algebraicClosure ℚ ℂ) (H : Levels d N A t v U) (hQ : Q = N * M)
    (h : I → ℕ) (μ : I → ℂ) (hh : ∀ i, 0 < h i) (hhN : ∀ i, h i ≤ N)
    (hinj : Function.Injective (fun i => (h i, μ i))) (hμ : ∀ i, μ i ^ M = 1) :
    LinearIndependent ℂ (fun i => U.mkQ (phaseRow Q N (h i) (μ i) t v)) := by
  obtain ⟨D⟩ := H N 1 M Q (by rw [mul_one]) hQ
  rw [pow_one] at D
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  have hu : (∑ j, c j • phaseRow Q N (h j) (μ j) t v) ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change U.mkQ _ = 0
    simpa only [map_sum, _root_.map_smul] using hc
  obtain ⟨R⟩ := reduce_row hQ hv ht ha c h μ hh hhN hinj hμ U hu D.turn D.fixed D.action i hi
  have : NeZero ((h i : ℚ) / N).den := ⟨Rat.den_ne_zero _⟩
  exact no_reduced hd ht H R

/-- Fourier combination over the N lifts of a single phase, indexed from
any one chosen lift η. -/
def row (N h : ℕ) [NeZero N] (η t : ℂ) (v : ℂ → V) : V :=
  ∑ j : ZMod N, ((η * stdAddChar j) ^ h)⁻¹ • v (1 - t * (η * stdAddChar j))

/-- The full-group formula is exactly the direct sum over the chosen fiber. -/
theorem phaseRow_eq (hQ : Q = N * M) (h : ℕ) {μ : ℂ} (hμ : μ ^ M = 1)
    (hη : η ^ N = μ) (t : ℂ) (v : ℂ → V) :
    phaseRow Q N h μ t v = row N h η t v := by
  have hη' : η ^ Q = 1 := by rw [hQ, pow_mul, hη, hμ]
  obtain ⟨b, hb, _⟩ := phase_unique hη'
  have hl : label N b = μ := by rw [label, hb, hη]
  let f := orbitPoint (e := N) M b
  have ho (i : ZMod Q) (_ : i ∈ univ) (hi : i ∉ univ.image f) :
      phaseWeight N h μ i • v (1 - t * stdAddChar i) = 0 := by
    have hn : label N i ≠ μ := by
      intro he
      obtain ⟨j, rfl⟩ := (same_label hQ b i).mp (he.trans hl.symm)
      exact hi (mem_image_of_mem f (mem_univ j))
    rw [phaseWeight, ite_eq_right hn, zero_smul]
  rw [phaseRow, ← sum_subset (subset_univ _) ho, sum_image (orbit_injective hQ b).injOn, row]
  refine sum_congr rfl fun j _ => ?_
  have he : label N (orbitPoint M b j) = μ :=
    ((same_label hQ b _).mpr ⟨j, rfl⟩).trans hl
  rw [phaseWeight, ite_eq_left he, orbit_phase hQ, hb]

omit [NeZero Q] in
/-- Rank of rows formed directly on their fibers. A common finite phase
denominator can always be supplied as the product of the individual orders. -/
theorem row_rank (hd : 0 < d) (hv : IsBracket v) (ht : Radical t)
    (ha : t ∈ algebraicClosure ℚ ℂ) (H : Levels d N A t v U)
    (h : I → ℕ) (μ η : I → ℂ) (hh : ∀ i, 0 < h i) (hhN : ∀ i, h i ≤ N)
    (hinj : Function.Injective (fun i => (h i, μ i)))
    (hμ : ∀ i, ∃ m : ℕ, 0 < m ∧ μ i ^ m = 1) (hη : ∀ i, η i ^ N = μ i) :
    LinearIndependent ℂ (fun i => U.mkQ (row N (h i) (η i) t v)) := by
  choose n hn hpow using hμ
  let m := ∏ i, n i
  have hm : 0 < m := prod_pos fun i _ => hn i
  have : NeZero (N * m) := ⟨(Nat.mul_pos (NeZero.pos _) hm).ne'⟩
  have hmem (i) : μ i ^ m = 1 := by
    obtain ⟨k, hk⟩ := show n i ∣ m from dvd_prod_of_mem n (mem_univ i)
    rw [hk, pow_mul, hpow, one_pow]
  have hr := phase_rows_rank hd hv ht ha H (show N * m = N * m from rfl) h μ hh hhN hinj hmem
  have he (i) := phaseRow_eq (show N * m = N * m from rfl) (h i) (hmem i) (hη i) t v
  simpa only [he] using hr


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
