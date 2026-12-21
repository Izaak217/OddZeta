module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreRows
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreFields · v3.0.0

Algebraic scalars and exact field-level changes between the actual
comparison coordinates and the retained complete and incomplete entries.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


variable {L : IntermediateField ℚ ℂ}

/-- The positive ordinate satisfies the cubic over the reals. -/
theorem y_sq (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    y m t ^ 2 = poly m t :=
  sq_sqrt (mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)) (one_sub_pos hm ht.2.le).le)

/-- The square root of the algebraic cubic value is algebraic. -/
theorem y_mem (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : (m:ℂ) ∈ algebraicClosure ℚ ℂ) (hb : (t:ℂ) ∈ algebraicClosure ℚ ℂ) :
    (y m t:ℂ) ∈ algebraicClosure ℚ ℂ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [← Complex.ofReal_pow,y_sq hm ht,poly]
  push_cast
  let F := algebraicClosure ℚ ℂ
  exact mem_algebraicClosure_iff.mp
    (F.mul_mem (F.mul_mem hb (F.sub_mem F.one_mem hb)) (F.sub_mem F.one_mem (F.mul_mem ha hb)))

/-- The scalar which occurs in the mixed derivative identity lies in
the algebraic coefficient field. -/
theorem A_mem (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : (m:ℂ) ∈ algebraicClosure ℚ ℂ) (hb : (t:ℂ) ∈ algebraicClosure ℚ ℂ) :
    (A m t:ℂ) ∈ algebraicClosure ℚ ℂ := by
  rw [A,Complex.ofReal_div]
  exact (algebraicClosure ℚ ℂ).div_mem (y_mem hm ht ha hb) hb

/-- The imaginary unit is algebraic. -/
theorem I_mem : Complex.I ∈ algebraicClosure ℚ ℂ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [Complex.I_sq]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).neg_mem
    (algebraicClosure ℚ ℂ).one_mem)

/-- The Tate period and the algebraic scalars give π/2. -/
theorem half_pi_mem (hL : algebraicClosure ℚ ℂ ≤ L)
    (hT : 2*(π:ℂ)*Complex.I ∈ L) : (π:ℂ)/2 ∈ L := by
  have hc : (π:ℂ)/2 = 2*(π:ℂ)*Complex.I / (4*Complex.I) := by
    have hi := Complex.I_ne_zero
    field_simp
    norm_num
  rw [hc]
  exact L.div_mem hT (L.mul_mem (by exact_mod_cast L.natCast_mem 4) (hL I_mem))

/-- The complementary second-kind value is in the field of the three
retained complete entries and the Tate period. -/
theorem complementary_E_mem (hm : m ∈ Ioo (0:ℝ) 1)
    (hL : algebraicClosure ℚ ℂ ≤ L) (hT : 2*(π:ℂ)*Complex.I ∈ L)
    (hk : (K m:ℂ) ∈ L) (he : (E m:ℂ) ∈ L) (hc : (K (1-m):ℂ) ∈ L) :
    (E (1-m):ℂ) ∈ L := by
  rw [complementary_E hm]
  push_cast
  exact L.div_mem (L.add_mem (half_pi_mem hL hT) (L.mul_mem (L.sub_mem hk he) hc)) hk

/-- The literal matrix entries are equivalent to adjoining the three
specified complete periods. -/
theorem matrix_iff (hm : m ∈ Ioo (0:ℝ) 1)
    (hL : algebraicClosure ℚ ℂ ≤ L) (hT : 2*(π:ℂ)*Complex.I ∈ L) :
    ((periodMatrix m).1.1 ∈ L ∧ (periodMatrix m).1.2 ∈ L ∧
       (periodMatrix m).2.1 ∈ L ∧ (periodMatrix m).2.2 ∈ L) ↔
    ((K m:ℂ) ∈ L ∧ (E m:ℂ) ∈ L ∧ (K (1-m):ℂ) ∈ L) := by
  rw [periodMatrix_eq hm]
  constructor
  · rintro ⟨hk,hc,he,_⟩
    refine ⟨hk,he,?_⟩
    change Complex.I * (K (1-m):ℂ) ∈ L at hc
    simpa only [mul_div_cancel_left₀ _ Complex.I_ne_zero] using L.div_mem hc (hL I_mem)
  rintro ⟨hk,he,hc⟩
  exact ⟨hk,L.mul_mem (hL I_mem) hc,he,
    L.mul_mem (hL I_mem) (L.sub_mem hc (complementary_E_mem hm hL hT hk he hc))⟩

/-- Exact equivalence of the normalized comparison coordinate and the
unnormalized third-kind path value under adjoining to any extension. -/
theorem normalized_mem_iff (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (ha : (A m t:ℂ) ∈ L) :
    (normalized m s t:ℂ) ∈ L ↔ (P m s t:ℂ) ∈ L := by
  rw [(normalized_eq hm hs ⟨ht.1.le,ht.2.le⟩).2]
  push_cast
  have hc := L.mul_mem (show (2:ℂ) ∈ L by exact_mod_cast L.natCast_mem 2) ha
  have hn : 2*(A m t:ℂ) ≠ 0 := mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr (A_pos hm ht).ne')
  exact ⟨fun h => by simpa only [mul_div_cancel_left₀ _ hn] using L.div_mem h hc,L.mul_mem hc⟩


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
