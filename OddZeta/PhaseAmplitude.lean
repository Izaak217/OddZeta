module

import Batteries.Tactic.Lint
public import OddZeta.PhaseScales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseAmplitude · v0.3.1

Bounds on the rational coefficients as functions of the dyadic level.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray SingleRow
open scoped Topology


private theorem abs_cost {f : ℕ → ℕ → ℝ} (h : WindowErr 1 8 0 f) :
    WindowErr 1 8 0 (fun n e => |f n e|) := by
  obtain ⟨b,T,hT,hf⟩ := h
  refine ⟨b,T,hT,?_⟩
  simpa only [abs_abs] using hf

private def sumCost (n e : ℕ) : ℝ :=
  ∑ j : Fin 5, (|(avg5 (centre n) e 0 j:ℝ)| + |(avg5 (centre n) e 1 j:ℝ)|)

private theorem poly : WindowErr 1 8 0 sumCost :=
  WindowErr.sum univ _ fun j _ =>
    (abs_cost (average_poly 8 0 j)).plus (abs_cost (average_poly 8 1 j))

private theorem dyadic_bound :
    ∃ K b : ℕ, ∀ᶠ j : ℕ in atTop, ∀ e ≤ j,
      ∀ i : Fin 5, ∀ a : ℕ, a ≤ 1 →
      |avg5 (rationalCenter (4*j)) e a i| ≤ ((K*(j+1)^b:ℕ):ℚ) := by
  obtain ⟨C,b,h⟩ := poly.bound
  have hu : Tendsto (fun j : ℕ => 2^j : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine ⟨⌈C⌉₊,b,?_⟩
  filter_upwards [hu.eventually h,hu.eventually (eventually_ge_atTop (2:ℕ))] with j hh hj
  intro e he i a ha
  have hc : E (2^j) = j := Nat.clog_pow 2 j (by decide)
  have ht := hh e (included hj (by rwa [hc]))
  rw [pow_zero,mul_one] at ht
  have hm : |(avg5 (centre (2^j)) e a i:ℝ)| ≤ sumCost (2^j) e := by
    unfold sumCost
    refine LE.le.trans ?_ (single_le_sum (f:=fun t : Fin 5 =>
      (|(avg5 (centre (2^j)) e 0 t:ℝ)| + |(avg5 (centre (2^j)) e 1 t:ℝ)|))
        (fun _ _ => by positivity) (mem_univ i))
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have hb : |(avg5 (centre (2^j)) e a i:ℝ)| ≤ ((⌈C⌉₊*((j+1)^b):ℕ):ℝ) := by
    refine hm.trans ((le_abs_self _).trans (ht.trans ?_))
    push_cast
    rw [add_comm (1:ℝ)]
    exact mul_le_mul (Nat.le_ceil C) (by gcongr) (by positivity) (by positivity)
  rw [centre,hc] at hb
  exact_mod_cast hb

private theorem coefficient {p q H : ℚ} (hp : |p| ≤ H) (hq : |q| ≤ H) :
    |(3/2*p-q)/720| ≤ H := by
  have hz := (abs_nonneg _).trans hp
  rw [abs_le] at hp hq ⊢
  constructor <;> linarith

/-- All five coefficients are polynomially bounded on the same block. -/
theorem amplitude :
    ∃ K b : ℕ, ∀ᶠ j : ℕ in atTop, ∀ e ≤ j,
      let g := signal j e
      let R := ((K*(j+1)^b:ℕ):ℚ)
      |g.α| ≤ R ∧ |g.β| ≤ R ∧ |g.γ| ≤ R ∧ |g.d| ≤ R ∧ |g.e| ≤ R := by
  obtain ⟨K,b,h⟩ := dyadic_bound
  refine ⟨K,b,?_⟩
  filter_upwards [h] with j hj
  intro e he
  have t := hj e he
  refine ⟨?_,coefficient (t 1 0 (by decide)) (t 0 1 le_rfl),
    coefficient (t 2 0 (by decide)) (t 1 1 le_rfl),
    coefficient (t 3 0 (by decide)) (t 2 1 le_rfl),
    coefficient (t 4 0 (by decide)) (t 3 1 le_rfl)⟩
  simpa only [sub_zero,signal,combine] using coefficient (t 0 0 (by decide))
    (q:=0) (by rw [abs_zero]; positivity)

end OddZeta.Search.Phase
end

#lint+ docBlameThm
