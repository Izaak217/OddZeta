module

import Batteries.Tactic.Lint
public import OddZeta.GraphSievePrefix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSievePack · v0.3.1

Partition arbitrary translated windows into cells. After subtracting
an anchor, each cell is counted by one homogeneous prefix.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Filter
open scoped Topology

variable {ι : Type} {D : ℕ} {P : ι → ℕ} {h α : ι → ℝ} {S : Finset Nat.Primes}
    {T : Finset (Option ι → ℤ)} {a X Y : ℝ}

/-- The index and the homogeneous error forms of a signed row. -/
def linear (α : ι → ℝ) (z : Option ι → ℤ) (l : Option ι) : ℝ :=
  l.elim (z none:ℝ) (fun i => α i*z none - z (some i))

/-- All row forms respect differences. -/
theorem linear_sub (α : ι → ℝ) (x z : Option ι → ℤ) (l : Option ι) :
    linear α (x-z) l = linear α x l - linear α z l := by
  cases l <;> simp [linear]; ring

/-- All row forms respect sums. -/
theorem linear_add (α : ι → ℝ) (x z : Option ι → ℤ) (l : Option ι) :
    linear α (x+z) l = linear α x l + linear α z l := by
  cases l <;> simp [linear]; ring

/-- Membership of a row in the rectangular lattice. -/
def dividesRow (D : ℕ) (P : ι → ℕ) (z : Option ι → ℤ) : Prop :=
  ∀ l : Option ι, (↑(l.elim D P):ℤ) ∣ z l

/-- An anisotropic cell code in the linear coordinates. -/
def key (α : ι → ℝ) (Y : ℝ) (h : ι → ℝ) (b : Option ι → ℝ)
    (z : Option ι → ℤ) (l : Option ι) : ℤ :=
  ⌊(linear α z l - b l) / l.elim Y h⌋

/-- Sharing a cell puts the difference in the strict homogeneous box. -/
theorem same_key {b : Option ι → ℝ} {x z : Option ι → ℤ}
    (hk : key α Y h b x = key α Y h b z)
    (l : Option ι) (hl : 0 < l.elim Y h) :
    |linear α (x-z) l| < l.elim Y h := by
  have he := congrFun hk l
  unfold key at he
  have h₁ := Int.floor_le ((linear α x l - b l) / l.elim Y h)
  have h₂ := Int.lt_floor_add_one ((linear α x l - b l) / l.elim Y h)
  rw [he] at h₁ h₂
  rw [linear_sub,abs_lt]
  obtain ⟨h₃,h₄⟩ := And.intro (Int.floor_le ((linear α z l - b l) / l.elim Y h))
    (Int.lt_floor_add_one ((linear α z l - b l) / l.elim Y h))
  constructor <;> linarith only [(le_div_iff₀ hl).mp h₁,(div_lt_iff₀ hl).mp h₂,
    (le_div_iff₀ hl).mp h₃,(div_lt_iff₀ hl).mp h₄]

variable [Fintype ι]

/-- Translate one cell by an element of minimal index. All differences
have nonnegative index and are determined by this index. -/
theorem cell_bound (hy : 0 < Y) (hh : ∀ i, 0 < h i ∧ h i ≤ 1/2)
    (hd : ∀ z ∈ T, dividesRow D P z) {b : Option ι → ℝ} {k : Option ι → ℤ}
    (hk : ∀ z ∈ T, key α Y h b z = k) :
    T.card ≤ (prefixRows α Y D P h).card := by
  classical
  by_cases ht : T.Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image T (fun z => z none) ht
    let n := fun z : Option ι → ℤ => ((z - x) none).natAbs
    have he (z) (hz : z ∈ T) : (n z:ℤ) = (z-x) none := by
      rw [show (n z:ℤ) = |(z-x) none| from Int.natCast_natAbs _]
      exact abs_of_nonneg (sub_nonneg.mpr (hmin z hz))
    have hr (z) (hz : z ∈ T) (i : ι) :
        |α i*n z - (z-x) (some i)| < h i ∧ round (α i*n z) = (z-x) (some i) := by
      have h₁ : (n z:ℝ) = (z-x) none := by exact_mod_cast he z hz
      have h₂ : |α i*n z - (z-x) (some i)| < h i := by
        rw [h₁]
        exact same_key ((hk z hz).trans (hk x hx).symm) (some i) (hh i).1
      refine ⟨h₂,?_⟩
      rw [round_eq_iff,Set.mem_Ico]
      obtain ⟨h₃,h₄⟩ := abs_lt.mp h₂
      constructor <;> linarith only [h₃,h₄,(hh i).2]
    refine card_le_card_of_injOn n ?_ ?_
    · intro z hz
      have h₁ := same_key ((hk z hz).trans (hk x hx).symm) none hy
      have h₂ : (n z:ℝ) = (z-x) none := by exact_mod_cast he z hz
      refine mem_prefixRows.mpr ⟨⟨?_,?_⟩,fun i => ?_⟩
      · rw [h₂]
        exact (le_abs_self _).trans_lt h₁
      · rw [he z hz,Int.modEq_zero_iff_dvd]
        exact dvd_sub (hd z hz none) (hd x hx none)
      · rw [distZ,(hr z hz i).2,Int.modEq_zero_iff_dvd]
        exact ⟨(hr z hz i).1,dvd_sub (hd z hz (some i)) (hd x hx (some i))⟩
    · intro z hz y hy' hzy
      suffices z - x = y - x from sub_left_inj.mp this
      ext l
      cases l with
      | none => rw [← he z hz,← he y hy',hzy]
      | some i => rw [← (hr z hz i).2,← (hr y hy' i).2,hzy]
  · rw [not_nonempty_iff_eq_empty.mp ht,card_empty]
    exact Nat.zero_le _

/-- Side parameters on the index and the error coordinates. -/
def widths (X : ℝ) (h : ι → ℝ) (l : Option ι) : ℝ := l.elim X h

/-- Volume with separately varying scales for the two types of axes. -/
def boxVolume (D : ℕ) (P : ι → ℕ) (r : Option ι → ℝ) : ℝ :=
  r none / D * ∏ i, 2*r (some i)/P i

/-- A translated integral region with prescribed anisotropic radii. -/
def Within (α : ι → ℝ) (r b : Option ι → ℝ) (z : Option ι → ℤ) : Prop :=
  ∀ l, |linear α z l - b l| ≤ 8*r l

/-- Uniform packing in an arbitrary translated window. All constants
are independent of the moduli, center, and the individual widths. -/
theorem pack (hr : ResidueDiscrepancy S (fun n i => α i*n)) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
      ∀ r b : Option ι → ℝ, (∀ l, 0 < r l) → r none ≤ X → (∀ i, r (some i) ≤ 1/2) →
      ∀ T : Finset (Option ι → ℤ), (∀ z ∈ T, dividesRow D P z) →
      (∀ z ∈ T, Within α r b z) →
      (T.card:ℝ) ≤ C * (boxVolume D P r + X^a) := by
  classical
  obtain ⟨B,hB,hb⟩ := prefix_bound hr ha
  let W : Finset (Option ι → ℤ) := Fintype.piFinset fun _ => Icc (-8:ℤ) 8
  have hw : 0 < W.card := card_pos.mpr ⟨0,by simp [W]⟩
  refine ⟨(1+2*B)*W.card,by positivity,?_⟩
  intro X hx D hD P hP r b rh hr' rh' T hd ht
  let h := fun i => r (some i)
  let Y := r none
  have hy : 0 < Y := rh none
  have hh : ∀ i, 0 < h i ∧ h i ≤ 1/2 := fun i => ⟨rh _,rh' i⟩
  have hk z (hz : z ∈ T) : key α Y h b z ∈ W := by
    unfold W
    rw [Fintype.mem_piFinset]
    intro l
    have h₀ : l.elim Y h = r l := by cases l <;> rfl
    have h₁ := abs_le.mp (ht z hz l)
    unfold key
    rw [h₀,mem_Icc,Int.le_floor]
    constructor
    · rw [le_div_iff₀ (rh l)]
      push_cast
      linarith
    · apply Int.lt_add_one_iff.mp
      rw [Int.floor_lt,div_lt_iff₀ (rh l)]
      push_cast
      linarith [rh l]
  have h₁ : T.card ≤ (prefixRows α Y D P h).card * W.card := by
    apply card_le_mul_card_image_of_maps_to hk
    intro k _
    exact cell_bound hy hh (fun _ hz => hd _ (mem_filter.mp hz).1)
      (fun _ hz => (mem_filter.mp hz).2)
  have h₂ : (T.card:ℝ) ≤ ((prefixRows α Y D P h).card:ℝ) * W.card := by exact_mod_cast h₁
  have h₃ : ((prefixRows α Y D P h).card:ℝ) ≤ boxVolume D P r + B*(1+Y^a) :=
    hb Y hy.le D hD P hP h hh
  have h₄ : 0 ≤ boxVolume D P r := mul_nonneg (div_nonneg hy.le (Nat.cast_nonneg _))
    (prod_nonneg fun i _ => div_nonneg (mul_nonneg (by norm_num) (rh (some i)).le)
      (Nat.cast_nonneg _))
  have h₅ := add_le_add (Real.one_le_rpow hx ha.le)
    (Real.rpow_le_rpow hy.le hr' ha.le)
  refine h₂.trans ?_
  rw [mul_right_comm (1+2*B)]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith only [h₃,mul_le_mul_of_nonneg_left h₅ hB.le,mul_nonneg hB.le h₄,
    Real.rpow_nonneg (zero_le_one.trans hx) a]

end OddZeta.GraphSieve
end

#lint+ docBlameThm
