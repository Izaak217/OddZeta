module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveProgression
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds at selected residues without maximizing over the full group · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {e L Q g : ℕ} [NeZero L] [NeZero e] [NeZero Q] {q : Nat.Primes}

/-- Residues obtained by multiplication by a unit have the same
divisibility by every factor of the modulus. -/
def SameFactors (v : ZMod L) (k : ℕ) : Prop := ∀ d, d ∣ L → (d ∣ v.val ↔ d ∣ k)

namespace Chart.Solution

variable {C : Chart e L Q} (S : C.Solution q)

/-- Bound a chosen coefficient using a rational estimate and congruence
bounds for each pair of reflected coefficients. -/
theorem estimate {a d : ℕ} {r s Y K : ℝ} {cap : ℕ → ℝ}
    (v : ZMod L) (hg : v.val.gcd L = g) (hd : 0 < d)
    (hB : 2 ≤ (d : ℝ) / a) (he : d * g ≤ a * e)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hq : 1 ≤ q.val * r ^ 2)
    (hs : 0 ≤ s) (hp : r ^ (d - 2 * a) ≤ s ^ d)
    (hY : 0 ≤ Y) (h : Majorant ((d : ℝ) / a) r s cap K)
    (hu : ∀ j k, 0 < j → (k = e * j + g ∨ k = e * j - g) →
      ∀ w : ZMod L, SameFactors w k → ‖S.V w‖ ≤ Y * cap j) :
    ‖S.V v‖ ≤ Y * K := by
  have ha : 0 < a := by
    by_contra! hn
    rw [show a = 0 by omega, Nat.cast_zero, div_zero] at hB
    norm_num at hB
  have he' : (d : ℝ) / a * g ≤ e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < a), mul_comm (e : ℝ)]
    exact_mod_cast he
  have hg' : 0 < g := hg ▸ Nat.gcd_pos_of_pos_right _ (NeZero.pos L)
  have hle : 2 * g ≤ e := by exact_mod_cast (show (2 : ℝ) * g ≤ e by nlinarith)
  obtain ⟨u,t,hg₀,hv,ht,hl⟩ := S.progression v hg (by omega)
  have hrt := radius_bound q ht hr hq
  have hst := reflected (NeZero.pos e) hd he hrt hr' hs hp
  rw [hv]
  exact lead_bound hB hg₀ he' hrt hst (root_norm q e t ht).2.2
    (fun k => S.V (u.val * k)) (fun k => S.V ((-u).val * k)) hY
    (fun j hj => hu j _ hj (.inl rfl) _ (fun _ => unit_dvd u _))
    (fun j hj => hu j _ hj (.inr rfl) _ (fun _ => unit_dvd (-u) _)) h hl

end Chart.Solution

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
