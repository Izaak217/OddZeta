module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingClose
public import OddZeta.V3.LerchDampingSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact exponent of an orbit factor at a chosen primitive place · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {p e m Q : ℕ} {x y t : ℂ}

/-- The chosen radical is nonzero and has no positive power equal to one. -/
def Radical (t : ℂ) : Prop := t ≠ 0 ∧ ∀ n : ℕ, 0 < n → t ^ n ≠ 1

/-- Positive powers of the radical have the same properties. -/
theorem Radical.pow (ht : Radical t) (he : 0 < e) : Radical (t ^ e) :=
  ⟨pow_ne_zero _ ht.1, fun n hn => by rw [← pow_mul]; exact ht.2 _ (Nat.mul_pos he hn)⟩

/-- Twisting the radical by a root of unity never gives one. -/
theorem Radical.mul_ne (ht : Radical t) (hm : 0 < m) (hx : x ^ m = 1) : t * x ≠ 1 := by
  intro h
  have he := congrArg (fun y : ℂ => y ^ m) h
  rw [mul_pow, hx, mul_one, one_pow] at he
  exact ht.2 _ hm he

/-- A root of positive order is nonzero. -/
theorem root_nonzero (hm : 0 < m) (hx : x ^ m = 1) : x ≠ 0 := by
  intro h
  rw [h, zero_pow hm.ne'] at hx
  exact zero_ne_one hx

namespace Adic

variable (D : Adic p)

/-- On a prime-to-p orbit, at most one complementary factor reduces to zero. -/
theorem unique_close (ht : t ≠ 0) (hu : D.v t = 0) (hm : 0 < m) (hp : ¬p ∣ m)
    (hx : x ^ m = 1) (hy : y ^ m = 1) (h : D.Close (t * x)) (h' : D.Close (t * y)) :
    x = y := by
  have hy0 := root_nonzero hm hy
  have hty := mul_ne_zero ht hy0
  have hv : D.v (t * y) = 0 := by rw [D.mul ht hy0, hu, D.root hm hy, zero_add]
  have hr := D.close_mul (mul_ne_zero ht (root_nonzero hm hx))
    (by rw [D.mul ht (root_nonzero hm hx), hu, D.root hm hx, zero_add]) h
    (D.close_inv hty hv h')
  rw [← div_eq_mul_inv, mul_div_mul_left _ _ ht] at hr
  exact (div_eq_one_iff_eq hy0).mp
    (D.close_root hm hp (by rw [div_pow, hx, hy, div_one]) hr)

/-- The full orbit product has exactly the valuation of the selected factor,
since t is a local unit and distinct m-th roots reduce distinctly. -/
theorem orbit_exponent (ht : Radical t) (hu : D.v t = 0) (hm : 0 < m) (hp : ¬p ∣ m)
    (O : Finset ℂ) (hO : ∀ z ∈ O, z ^ m = 1) (hx : x ∈ O) (h : D.Close (t * x)) :
    D.v (∏ z ∈ O, (t⁻¹ - z)) = D.v (1 - t * x) := by
  have he (z : ℂ) : t⁻¹ - z = t⁻¹ * (1 - t * z) := by
    rw [mul_sub, mul_one, inv_mul_cancel_left₀ ht.1]
  have hn (z : ℂ) (hz : z ∈ O) : 1 - t * z ≠ 0 := sub_ne_zero.mpr (ht.mul_ne hm (hO z hz)).symm
  have hv (z : ℂ) (hz : z ∈ O) : D.v (t⁻¹ - z) = D.v (1 - t * z) := by
    rw [he, D.mul (inv_ne_zero ht.1) (hn z hz), D.inv ht.1, hu, neg_zero, zero_add]
  rw [D.prod O _ (fun z hz => by rw [he]; exact mul_ne_zero (inv_ne_zero ht.1) (hn z hz)),
    sum_eq_single_of_mem x hx, hv x hx]
  intro y hy hne
  rw [hv y hy]
  by_contra hne'
  have hy0 := root_nonzero hm (hO y hy)
  have hc := D.close_of_nonzero (mul_ne_zero ht.1 hy0)
    (by rw [D.mul ht.1 hy0, hu, D.root hm (hO y hy), zero_add]) hne'
  exact hne (D.unique_close ht.1 hu hm hp (hO y hy) (hO x hx) hc h)

/-- A nonzero coefficient at a second contributing label would force its
order to be a multiple of the first, hence equal by maximality. -/
theorem isolate_label [NeZero Q] (ht : t ≠ 0) (hu : D.v t = 0)
    (hm : 0 < m) (hp : ¬p ∣ m) (w : ZMod Q → ℂ) (b : ZMod Q)
    (hb : labelOrder e b = m) (h : D.Close (t * label e b))
    (hmax : ∀ i, w i ≠ 0 → m ∣ labelOrder e i → labelOrder e i = m)
    {i : ZMod Q} (hi : w i ≠ 0) (h' : D.Close (t * label e i)) :
    label e i = label e b := by
  have hl : label e i ^ Q = 1 := by
    rw [label, ← pow_mul, Nat.mul_comm, pow_mul, phase_pow_period, one_pow]
  have hs := root_nonzero (NeZero.pos _) hl
  have he := D.close_pow (mul_ne_zero ht hs)
    (by rw [D.mul ht hs, hu, D.root (NeZero.pos _) hl, zero_add]) h' (labelOrder e i)
  rw [mul_pow, labelOrder, pow_orderOf_eq_one, mul_one] at he
  have hd := D.order_divides ht hu hm hp hb h he
  exact D.unique_close ht hu hm hp
    (by rw [← hmax i hi hd]; exact pow_orderOf_eq_one _) (by rw [← hb]; exact pow_orderOf_eq_one _)
    h' h

end Adic


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
