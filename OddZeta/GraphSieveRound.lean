module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveHits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveRound · v0.3.1

Return to the actual phases and prove simultaneous nearest-integer
rounding at a strict interior point. The graph applies to any distinct
vertices, including the common index.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Approx Witness Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [Nonempty ι]
    {α β γ : ι → ℝ} {δ κ : ℝ} {S : Finset Nat.Primes} {u : ℕ → ι → ℝ}
    {G : Finset (Option ι × Option ι)}

/-- An elementary lower bound for the common diameter that keeps the
positive exponent. -/
theorem width_power {d : ℕ} (hd : d ≠ 0) {M X : ℝ} (hM : 1 ≤ M)
    (hx : 1 ≤ X) (hk : κ ≤ 1) : X^κ ≤ X * width d M X κ := by
  have hx' := zero_lt_one.trans_le hx
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  have h₁ : X^κ / X ≤ 1 := (div_le_one hx').mpr
    ((Real.rpow_le_rpow_of_exponent_le hx hk).trans_eq (Real.rpow_one _))
  have h₂ : X^κ / X ≤ M / X * X^κ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hM) hx'.le
  rw [mul_comm,← div_le_iff₀ hx']
  exact (Real.self_le_rpow_of_le_one (by positivity) h₁
    ((div_le_one (zero_lt_one.trans_le hd')).mpr hd')).trans
    (Real.rpow_le_rpow (by positivity) h₂ (by positivity))

omit [Nonempty ι] in
/-- The phase perturbations are smaller than one eighth of any retained
width, throughout every sufficiently large block. -/
theorem move_error (h : ∀ i, PhaseData (fun n => u n i) (α i) (β i) (γ i))
    (hκ : 0 < κ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → ∀ w : ℝ, 0 < w → (X:ℝ)^κ ≤ X*w →
      ∀ i, |u n i - (α i*n + β i)| ≤ w/8 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr fun i => (h i).expansion.bound)
  have h₁ : ∀ᶠ X : ℝ in atTop, ∀ i, 8*(1+|γ i|) ≤ X^κ :=
    eventually_all.mpr fun i => (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h₁,
    eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with X hx hN' hp
  intro n hn w hw hw' i
  have h₀ := hN n (hN'.trans hn) i
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr (hp.trans_le hn)
  rw [abs_mul,abs_of_pos hn'] at h₀
  apply le_of_mul_le_mul_left _ hn'
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hw.le
  linarith only [h₀,hm,hx i,hw']

omit [Fintype ι] [Nonempty ι] in
/-- Convert signed integral coordinates back to one natural row, retaining
the strict windows on the true phases, exact local parts and all edges. -/
theorem row_hit {X D : ℕ} {P : ι → ℕ} {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    {z : Option ι → ℤ} {Z : Finset ℕ} (hl : (X:ℝ) ≤ z none) (hr : (z none:ℝ) < 2*X)
    (hout : z none ∉ Z.image (fun n : ℕ => (n:ℤ))) (hn : Near α β (w/4) z)
    (hd : ∀ i, sPart S (z i).natAbs = i.elim D P)
    (hc : ∀ e ∈ G, Nat.Coprime (z e.1).natAbs (z e.2).natAbs)
    (he : ∀ n : ℕ, X ≤ n → ∀ i, |u n i - (α i*n + β i)| ≤ w/8) :
    ∃ n ∈ graphRows G S u X D P (fun _ => w/2), n ∉ Z := by
  let n := (z none).natAbs
  have hp : 0 ≤ z none := by
    have h₀ : (0:ℝ) ≤ z none := (Nat.cast_nonneg _).trans hl
    exact_mod_cast h₀
  have heq : (n:ℤ) = z none := (Int.natCast_natAbs _).trans (abs_of_nonneg hp)
  have heq' : (n:ℝ) = z none := by exact_mod_cast heq
  rw [← heq'] at hl hr
  have hl' : X ≤ n := by exact_mod_cast hl
  have h₁ (i : ι) : |u n i - z (some i)| < w/2 := by
    have hb := hn i
    rw [← heq'] at hb
    have h₂ := abs_sub_le (u n i) (α i*n + β i) (z (some i):ℝ)
    linarith only [h₂,he n hl' i,hb,hw]
  have h₂ (i : ι) : round (u n i) = z (some i) := by
    rw [round_eq_iff,Set.mem_Ico]
    obtain ⟨ha,hb⟩ := abs_lt.mp (h₁ i)
    constructor <;> linarith only [ha,hb,hw']
  have h₃ (l : Option ι) :
      l.elim n (fun i => (round (u n i)).natAbs) = (z l).natAbs := by
    cases l with
    | none => rfl
    | some i => exact congrArg Int.natAbs (h₂ i)
  refine ⟨n,mem_graphRows.mpr ⟨mem_Ico.mpr ⟨hl',by exact_mod_cast hr⟩,
    hd none,fun i => ?_,?_⟩,fun h => hout (mem_image.mpr ⟨n,h,heq⟩)⟩
  · rw [distZ,h₂]
    exact ⟨h₁ i,hd (some i)⟩
  · intro e hg
    rw [h₃,h₃]
    exact hc e hg

/-- Polynomial windows contain more graph-admissible rows than any
fixed multiple of log to the fourth. This does not use a graph-count
asymptotic. -/
theorem abundant (C : CoordinateSubspace)
    (h : ∀ i, PhaseData (fun n => u n i) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (S : Finset Nat.Primes) {δ κ : ℝ} (hκ : 0 < κ)
    (hk : κ ≤ δ) (hk' : κ ≤ 1) (K : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) →
        K * (Real.log X)^4 <
          ((graphRows G S u X D P
            (fun _ => width (Fintype.card ι) (localMass D P) X κ/2)).card:ℝ) := by
  classical
  have ha := affine_hit C (fun i => (h i).slope) hi β S hG hκ hk hk' K
  filter_upwards [ha,move_error h hκ,eventually_gt_atTop (0:ℕ)] with X hx he hX
  intro D hD P hP hc hM
  let w := width (Fintype.card ι) (localMass D P) X κ
  let Z := graphRows G S u X D P (fun _ => w/2)
  by_contra! hbad
  have hZ : ((Z.image (fun n : ℕ => (n:ℤ))).card:ℝ) ≤ K * (Real.log X)^4 :=
    (Nat.cast_le.mpr card_image_le).trans hbad
  obtain ⟨z,hl,hr,hout,hn,hd,hc'⟩ := hx D hD P hP hc hM _ hZ
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hw : 0 < w ∧ w ≤ 1 := width_bounds (one_le_mass hD hP) hx' hk hM
  have hw' : (X:ℝ)^κ ≤ X*w := width_power Fintype.card_ne_zero (one_le_mass hD hP) hx' hk'
  obtain ⟨n,h₁,h₂⟩ := row_hit hw.1 hw.2 hl hr hout hn hd hc'
    (fun n hn' => he n hn' w hw.1 hw')
  exact h₂ h₁

variable {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ}

/-- All binary tests survive on the same graph-admissible row. -/
theorem survivor (C : CoordinateSubspace)
    (h : ∀ i, PhaseData (fun n => u n i) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (S : Finset Nat.Primes) (hs : Sparse u q W)
    {δ κ : ℝ} (hκ : 0 < κ) (hk : κ ≤ δ) (hk' : κ ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) →
        ∃ n ∈ graphRows G S u X D P
          (fun _ => width (Fintype.card ι) (localMass D P) X κ/2),
          ∀ i, band X (q n i (round (u n i))) (W n i) := by
  obtain ⟨K,hK⟩ := hs.union
  filter_upwards [abundant C h hi hG S hκ hk hk' K, hK] with X ha hb
  intro D hD P hP hc hM
  obtain ⟨n,hn,hout⟩ := exists_mem_notMem_of_card_lt_card
    (Nat.cast_lt.mp (hb.trans_lt (ha D hD P hP hc hM)))
  refine ⟨n,hn,fun i => ?_⟩
  by_contra he
  exact hout (mem_biUnion.mpr ⟨i,mem_univ i,
    mem_filter.mpr ⟨(mem_graphRows.mp hn).1, he⟩⟩)


end OddZeta.GraphSieve
end

#lint+ docBlameThm
