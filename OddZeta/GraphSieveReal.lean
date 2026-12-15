module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveFixed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveReal · v0.3.1

The dyadic graph theorem with literal real endpoints.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Witness Filter
open scoped Topology

variable {ι : Type} {D n N : ℕ} {P : ι → ℕ} {S : Finset Nat.Primes}
    {h α β : ι → ℝ} {u : ℕ → ι → ℝ} {G : Finset (Option ι × Option ι)} {X : ℝ}

/-- Signed graph conditions on a dyadic block with real endpoints. -/
def realRows (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (u : ℕ → ι → ℝ) (X : ℝ) (D : ℕ) (P : ι → ℕ) (h : ι → ℝ) : Finset ℕ := by
  classical
  exact (exactRows S u X D P h).filter fun n =>
    coprimeOn G n (fun i => (round (u n i)).natAbs)

/-- The conditions on an individual natural index. -/
theorem mem_realRows : n ∈ realRows G S u X D P h ↔ X ≤ n ∧ (n:ℝ) < 2*X ∧
    sPart S n = D ∧ (∀ i, distZ (u n i) < h i ∧ sPart S (round (u n i)).natAbs = P i) ∧
    coprimeOn G n (fun i => (round (u n i)).natAbs) := by
  classical
  simp only [realRows,mem_filter,mem_exactRows,and_assoc]

/-- Replacing the left endpoint by its integer part changes the count
by at most two, uniformly in all the other data. -/
theorem endpoint_count (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (u : ℕ → ι → ℝ) (D : ℕ) (P : ι → ℕ) (h : ι → ℝ)
    (hl : (N:ℝ) ≤ X) (hr : X < N + 1) :
    |((realRows G S u X D P h).card:ℝ) - (graphRows G S u N D P h).card| ≤ 2 := by
  let T := realRows G S u X D P h
  let U := graphRows G S u N D P h
  have h₁ : U ⊆ insert N T := by
    intro n hn
    obtain ⟨hi,hd,hp,hc⟩ := mem_graphRows.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    by_cases he : n = N
    · exact mem_insert.mpr (Or.inl he)
    have h₃ : (N:ℝ)+1 ≤ n := by exact_mod_cast (show N+1 ≤ n by omega)
    have h₄ : (n:ℝ) < 2*N := by exact_mod_cast h₂
    exact mem_insert.mpr (Or.inr (mem_realRows.mpr ⟨hr.le.trans h₃,
      by linarith,hd,hp,hc⟩))
  have h₂ : T ⊆ insert (2*N) (insert (2*N+1) U) := by
    intro n hn
    obtain ⟨h₁,h₂,hd,hp,hc⟩ := mem_realRows.mp hn
    have h₃ : N ≤ n := Nat.cast_le.mp (hl.trans h₁)
    have h₄ : n < 2*N+2 := by
      have h' : (n:ℝ) < 2*N+2 := by linarith
      exact_mod_cast h'
    rcases lt_or_ge n (2*N) with hlt | hge
    · exact mem_insert_of_mem (mem_insert_of_mem
        (mem_graphRows.mpr ⟨mem_Ico.mpr ⟨h₃,hlt⟩,hd,hp,hc⟩))
    · simp only [mem_insert]
      omega
  have h₃ : U.card ≤ T.card + 1 :=
    (card_le_card h₁).trans (card_insert_le _ _)
  have h₄ : T.card ≤ U.card + 2 := by
    refine (card_le_card h₂).trans ((card_insert_le _ _).trans ?_)
    have h := card_insert_le (2*N+1) U
    omega
  change |(T.card:ℝ) - U.card| ≤ 2
  have h₅ : (U.card:ℝ) ≤ T.card + 1 := by exact_mod_cast h₃
  have h₆ : (T.card:ℝ) ≤ U.card + 2 := by exact_mod_cast h₄
  exact abs_le.mpr (by constructor <;> linarith)

variable [Fintype ι]

/-- The main term before applying the density factors. -/
def realVolume (X : ℝ) (D : ℕ) (P : ι → ℕ) (h : ι → ℝ) : ℝ :=
  X/D * ∏ i, 2*h i/P i

/-- The volume has slope between zero and one, uniformly in the widths. -/
theorem endpoint_volume (hl : (N:ℝ) ≤ X) (hr : X < N + 1) (hD : sPart S D = D)
    (hP : ∀ i, sPart S (P i) = P i) (hh : ∀ i, 0 < h i ∧ h i ≤ 1/2) :
    volume N D P h ≤ realVolume X D P h ∧
      realVolume X D P h ≤ volume N D P h + 1 := by
  have h₀ := (volume_limits 1 hD hP hh).1
  have h₁ : volume 1 D P h ≤ 1 := by simpa using (volume_limits 1 hD hP hh).2.1
  have he : realVolume X D P h - volume N D P h = (X-N)*volume 1 D P h := by
    unfold realVolume volume
    rw [Nat.cast_one]
    ring
  have hn := mul_nonneg (sub_nonneg.mpr hl) h₀
  have hu := (mul_le_of_le_one_left h₀ (show X - N ≤ 1 by linarith)).trans h₁
  constructor <;> linarith only [he,hn,hu]

/-- Uniform real-endpoint discrepancy for a specified leading coefficient. -/
def RealCount (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (u : ℕ → ι → ℝ) (ω : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
    coprimeOn G D P → ∀ h : ι → ℝ, (∀ i, 0 < h i ∧ h i ≤ 1/2) →
      |((realRows G S u X D P h).card:ℝ) - ω * realVolume X D P h| ≤
        C * X^ε * (1 + (realVolume X D P h)^(1 - 1/((Fintype.card ι:ℝ)+1)))

variable [Nonempty ι] [DecidableEq ι]

/-- The fixed-prime case of Theorem 8.3 with real dyadic endpoints. -/
theorem fixed_real (H : CoordinateSubspace) (S : Finset Nat.Primes)
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n + β i)))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) :
    RealCount G S u (partDensity S ^ (Fintype.card ι + 1) * graphFactor G S) := by
  intro ε hε
  let ω := partDensity S ^ (Fintype.card ι + 1) * graphFactor G S
  have hw : 0 < ω := mul_pos (pow_pos (partDensity_pos S) _) (graphFactor_bounds hG S).1
  let b := 1 - 1/((Fintype.card ι:ℝ)+1)
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one (by positivity :
    (0:ℝ) < Fintype.card ι+1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  obtain ⟨C,hC,hc⟩ := fixed H S hF hi hu hG ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  refine ⟨C+2+ω,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N:ℝ),eventually_ge_atTop (1:ℝ)] with X hX hx
  intro D hD P hP hG' h hh
  let n := ⌊X⌋₊
  have hl : (n:ℝ) ≤ X := Nat.floor_le (zero_le_one.trans hx)
  have hr : X < n + 1 := Nat.lt_floor_add_one _
  have h₁ := endpoint_count G S u D P h hl hr
  obtain ⟨h₂,h₃⟩ := endpoint_volume hl hr hD hP hh
  have h₄ := (volume_limits n hD hP hh).1
  have h₅ := hN n (Nat.le_floor hX) D hD P hP hG' h hh
  let M := X^ε * (1 + (realVolume X D P h)^b)
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx hε.le)
    (le_add_of_nonneg_right (Real.rpow_nonneg (h₄.trans h₂) b))
  have ht : |((graphRows G S u n D P h).card:ℝ) - ω * volume n D P h| ≤ C*M := by
    refine h₅.trans ?_
    unfold M b
    rw [← mul_assoc]
    have hx₀ := h₄.trans h₂
    gcongr
  have he : |((realRows G S u X D P h).card:ℝ) - ω * realVolume X D P h| ≤ C*M+2+ω := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp ht,
      mul_le_mul_of_nonneg_left h₂ hw.le,mul_le_mul_of_nonneg_left h₃ hw.le,hw]
  refine he.trans ?_
  change C*M+2+ω ≤ (C+2+ω)*X^ε*(1+(realVolume X D P h)^b)
  rw [mul_assoc]
  change C*M+2+ω ≤ (C+2+ω)*M
  linarith only [hm,le_mul_of_one_le_right hw.le hm]

end OddZeta.GraphSieve
end

#lint+ docBlameThm
