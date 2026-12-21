module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixMachine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixRefinement · v3.0.0

Executable refinement of convergent rational interval evaluations.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Bracket

/-- A rational center and radius for a requested intermediate precision.
An invalid step gives no assertion. -/
structure Step where
  /-- Rational trial value. -/
  center : ℚ
  /-- Certified absolute error when the step is valid. -/
  radius : ℚ
  /-- An inverse is allowed only once its input interval avoids zero. -/
  valid : Bool

/-- A sequence of rational interval calculations. -/
abbrev Stream := ℕ → Step

/-- The convergence and validity properties needed for exhaustive search. -/
structure Converges (f : Stream) (x : ℝ) : Prop where
  /-- The true value is covered whenever validity is reported. -/
  bound : ∀ n, (f n).valid → |x - ((f n).center:ℝ)| ≤ ((f n).radius:ℝ)
  /-- Eventually the validity checks succeed at every step. -/
  good : ∀ᶠ n in atTop, (f n).valid
  /-- Rational centers converge to the value. -/
  center : Tendsto (fun n => ((f n).center:ℝ)) atTop (𝓝 x)
  /-- Error radii tend to zero. -/
  radius : Tendsto (fun n => ((f n).radius:ℝ)) atTop (𝓝 0)

/-- Increasing precision for an available enclosure oracle. -/
def read (e : Enclosure) : Stream := fun n =>
  ⟨(e (n+1)).1,1/((n:ℚ)+1),true⟩

/-- An exact rational constant can be used at every precision. -/
def rat (q : ℚ) : Stream := fun _ => ⟨q,0,true⟩

/-- Componentwise interval addition. -/
def add (f g : Stream) : Stream := fun n =>
  ⟨(f n).center + (g n).center,(f n).radius + (g n).radius,
    (f n).valid && (g n).valid⟩

/-- Negate each center and preserve each radius. -/
def neg (f : Stream) : Stream := fun n =>
  ⟨-(f n).center,(f n).radius,(f n).valid⟩

/-- The three error terms of a product. -/
def mul (f g : Stream) : Stream := fun n =>
  ⟨(f n).center * (g n).center,
    (f n).radius * (g n).radius + (f n).radius * |(g n).center| +
      |(f n).center| * (g n).radius,(f n).valid && (g n).valid⟩

/-- A reciprocal is certified only upon strict separation from zero. -/
def inv (f : Stream) : Stream := fun n =>
  let z := f n
  ⟨z.center⁻¹,z.radius / ((|z.center| - z.radius)*|z.center|),
    z.valid && decide (z.radius < |z.center|)⟩

/-- A valid bracket of width at most the requested reciprocal precision. -/
abbrev Ready (f : Stream) (d n : ℕ) : Prop :=
  (f n).valid ∧ 2*(f n).radius ≤ 1/(d:ℚ)

/-- Existence of a terminating step at every positive requested precision. -/
def Terminates (f : Stream) : Prop :=
  ∀ d, 0 < d → ∃ n, Ready f d n

/-- Search with rational arithmetic for the first valid interval narrow
enough for the target precision. The termination argument is erased. -/
def refine (f : Stream) (ht : Terminates f) : Enclosure := fun d =>
  if hd : 0 < d then
    let z := f (Nat.find (ht d hd))
    (z.center - z.radius,z.center + z.radius)
  else (0,0)

variable {f : Stream} {x : ℝ}

/-- Every convergent input eventually passes the rational search test. -/
theorem Converges.terminates (h : Converges f x) : Terminates f := by
  intro d hd
  have ht : Tendsto (fun n => 2*((f n).radius:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.radius.const_mul 2
  obtain ⟨n,hg,hr⟩ := (h.good.and (ht.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/d)))).exists
  refine ⟨n,hg,?_⟩
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hr.le

/-- The returned rational endpoints meet the exact bracket contract. -/
theorem Converges.brackets (h : Converges f x) : Brackets x (refine f h.terminates) := by
  intro d hd
  rw [refine,dite_eq_left hd]
  let n := Nat.find (h.terminates d hd)
  have hr : Ready f d n := Nat.find_spec (h.terminates d hd)
  obtain ⟨hl,hu⟩ := abs_le.mp (h.bound n hr.1)
  change (((f n).center - (f n).radius:ℚ):ℝ) ≤ x ∧
    x ≤ (((f n).center + (f n).radius:ℚ):ℝ) ∧
    (f n).center + (f n).radius - ((f n).center - (f n).radius) ≤ 1/(d:ℚ)
  push_cast
  exact ⟨by linarith only [hl],by linarith only [hu],by linarith only [hr.2]⟩

end Bracket

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
