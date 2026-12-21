module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreValuation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreInvariant · v3.0.0

The j-invariant has a genuine pole at its own odd prime and is
integral at every larger prime. These statements involve the model
itself and serve as the arithmetic inputs to the usual CM and isogeny tests.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


/-- Positivity of the numerator factor. -/
theorem numerator_pos (hp : 1 < p) : 0 < (p:ℚ)^2-p+1 := by
  have h : 1 < (p:ℚ) := by exact_mod_cast hp
  rw [show (p:ℚ)^2-p+1 = (p:ℚ)*(p-1) + 1 by ring]
  have := sub_pos.mpr h
  positivity

/-- Valuation of j at every prime strictly larger than two. -/
theorem val_invariant (hp : 1 < p) (hq : q.Prime) (hq' : 2 < q) :
    padicValRat q (invariant p) =
      3 * padicValRat q ((p:ℚ)^2-p+1) -
        (2 * padicValRat q p + 2 * padicValRat q ((p:ℚ)-1)) := by
  let : Fact q.Prime := ⟨hq⟩
  have h : 1 < (p:ℚ) := by exact_mod_cast hp
  have hd := sub_pos.mpr h
  have hn := numerator_pos hp
  have h₂ : padicValRat q 2 = 0 := by exact_mod_cast val_small (by decide) hq'
  rw [invariant,padicValRat.div (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity),
    show (256:ℚ) = 2^8 by norm_num]
  simp only [padicValRat.pow,h₂]
  norm_num

/-- The valuation of the numerator factor is zero at p. -/
theorem val_numerator (hp : p.Prime) : padicValRat p ((p:ℚ)^2-p+1) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h : 1 < (p:ℚ) := by exact_mod_cast hp.one_lt
  have hd := sub_pos.mpr h
  rw [show (p:ℚ)^2-p+1 = 1+(p:ℚ)*(p-1) by ring]
  rw [padicValRat.add_eq_of_lt (by positivity) one_ne_zero (by positivity),
    padicValRat.one]
  rw [padicValRat.mul (by positivity) hd.ne',padicValRat.self hp.one_lt,
    val_small_sub hp.one_lt le_rfl,padicValRat.one]
  decide

/-- The pole is exactly double. -/
theorem invariant_pole (hp : p.Prime) (hp' : 2 < p) :
    padicValRat p (invariant p) = -2 := by
  rw [val_invariant hp.one_lt hp hp',val_numerator hp,padicValRat.self hp.one_lt,
    val_small_sub hp.one_lt le_rfl]
  norm_num

/-- The invariant of a smaller parameter is integral at q. -/
theorem invariant_integral (hp : 1 < p) (hq : q.Prime) (hpq : p < q) :
    0 ≤ padicValRat q (invariant p) := by
  rw [val_invariant hp hq (by omega),val_small (by omega) hpq,
    val_small_sub hp hpq.le]
  have he : (p:ℚ)^2-p+1 = ((p*(p-1)+1:ℕ):ℚ) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp.le,Nat.cast_one]
    ring
  rw [he]
  have := zero_le_padicValRat_of_nat (p := q) (p*(p-1)+1)
  omega

/-- In the actual model the valuation obstruction to CM is present. -/
theorem j_pole (hp : p.Prime) (hp' : 2 < p) :
    letI := elliptic hp.one_lt
    padicValRat p (curve p).j = -2 := by
  let := elliptic hp.one_lt
  rw [j_eq hp.one_lt,invariant_pole hp hp']

/-- The larger prime distinguishes the two sets of places of integral j. -/
theorem j_separated (hp : 1 < p) (hq : q.Prime) (hpq : p < q) :
    letI := elliptic hp
    letI := elliptic hq.one_lt
    0 ≤ padicValRat q (curve p).j ∧ padicValRat q (curve q).j < 0 := by
  let := elliptic hp
  let := elliptic hq.one_lt
  refine ⟨?_,?_⟩
  · rw [j_eq hp]
    exact invariant_integral hp hq hpq
  rw [j_pole hq (by omega)]
  decide


end OddZeta.V3.Legendre

#lint+ docBlameThm
