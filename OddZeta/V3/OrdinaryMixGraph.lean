module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveRound
public import OddZeta.V3.OrdinaryMixBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixGraph · v3.0.0

Simultaneous graph sieve with only field membership, initial independence
and a two-term bound on the remainder.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open GraphSieve Real

variable {ι : Type} [Fintype ι] [Nonempty ι]
    {α β γ : ι → ℝ} {δ κ : ℝ} {u : ℕ → ι → ℝ}
    {G : Finset (Option ι × Option ι)}

omit [Nonempty ι] in
/-- The phase perturbations are smaller than one eighth of any retained
width, throughout every sufficiently large block. -/
theorem move_error (h : ∀ i, Expansion (fun n => u n i) (α i) (β i) (γ i))
    (hκ : 0 < κ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → ∀ w : ℝ, 0 < w → (X:ℝ)^κ ≤ X*w →
      ∀ i, |u n i - (α i*n + β i)| ≤ w/8 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr fun i => (h i).bound)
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

/-- Polynomial windows contain more graph-admissible rows than any
fixed multiple of log to the fourth. This does not use a graph-count
asymptotic. -/
theorem abundant (C : CoordinateSubspace)
    (h : ∀ i, Expansion (fun n => u n i) (α i) (β i) (γ i))
    (hα : ∀ i, (α i : ℂ) ∈ curvePeriodField)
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
  have ha := affine_hit C hα hi β S hG hκ hk hk' K
  filter_upwards [ha,OrdinaryMix.move_error h hκ,eventually_gt_atTop (0:ℕ)] with X hx he hX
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

/-- The graph sieve allows the usual sparse exceptional set plus the
last row of the integer block. This is uniform in all prescriptions. -/
theorem interior_survivor (C : CoordinateSubspace)
    (h : ∀ i, Expansion (fun n => u n i) (α i) (β i) (γ i))
    (hα : ∀ i, (α i : ℂ) ∈ curvePeriodField)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (S : Finset Nat.Primes) (hs : Sparse u q W)
    (hκ : 0 < κ) (hk : κ ≤ δ) (hk' : κ ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ (X:ℝ)^(1-δ) →
        ∃ n ∈ graphRows G S u X D P
          (fun _ => width (Fintype.card ι) (localMass D P) X κ/2),
          n ≠ 2*X-1 ∧ ∀ i, Witness.band X (q n i (round (u n i))) (W n i) := by
  classical
  obtain ⟨K,hK⟩ := hs.union
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [OrdinaryMix.abundant C h hα hi hG S hκ hk hk' (K+1), hK,
    ht.eventually (eventually_ge_atTop 1)] with X ha hb hx
  intro D hD P hP hc hM
  let Z := univ.biUnion (rejected u q W X)
  have hZ : ((insert (2*X-1) Z).card:ℝ) ≤ (K+1)*log X^4 := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr (card_insert_le _ _)).trans
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add hb (one_le_pow₀ hx)
  obtain ⟨n,hn,hout⟩ := exists_mem_notMem_of_card_lt_card
    (Nat.cast_lt.mp (hZ.trans_lt (ha D hD P hP hc hM)))
  have hb' : n ≠ 2*X-1 ∧ n ∉ Z := by simpa only [mem_insert,not_or] using hout
  refine ⟨n,hn,hb'.1,fun i => ?_⟩
  by_contra he
  exact hb'.2 (mem_biUnion.mpr ⟨i,mem_univ i,
    mem_filter.mpr ⟨(mem_graphRows.mp hn).1, he⟩⟩)

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
