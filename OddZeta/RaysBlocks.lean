module

import Batteries.Tactic.Lint
public import OddZeta.RaysExtrema
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysBlocks · v0.3.1

Passage to real block endpoints with an exact extra exclusion at the right edge.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness Approx Kernel PrimeLogs Real

variable {ι : Type} [Fintype ι] {G : Finset (Option ι × Option ι)}
    {S : Finset Nat.Primes} {u : ℕ → ι → ℝ} {y : ℕ → ι → ℕ → ℝ}
    {q : ℕ → ι → ℤ → ℕ} {W : ℕ → ι → ℕ} {α β γ : ι → ℝ} {δ κ ε : ℝ}

/-- The pointwise lower bound works on every real dyadic block. -/
theorem block_lower (h : FreeProduct S y) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) (P : ι → ℕ) (n : ℕ), X ≤ n → (n:ℝ) < 2*X →
      ∀ (e : ι → ℕ) (a : ι → ℤ), (∀ i, a i ≠ 0) → sPart S n = D →
      (∀ i, sPart S (a i).natAbs = P i) →
        localMass D P/X * X^(-ε) < ∏ i, |y n i (e i) - a i| := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h (ε/3) (by positivity))
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (N:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < ε/3)).eventually (eventually_ge_atTop 2)]
      with X hx hN' ht
  intro D P n hl hu e a hz hd hp
  have hx₀ : 0 < X := by linarith
  have hn' : (0:ℝ) < n := hx₀.trans_le hl
  have hv := hN n (Nat.cast_le.mp (hN'.trans hl)) e a hz
  rw [show -1-ε/3 = -(ε/3)-1 by ring,Real.rpow_sub_one hn'.ne',hd,mul_assoc] at hv
  simp only [hp] at hv
  have ha := dyadic_loss he hx ht hn' hu.le
  have hnX : (n:ℝ)/X ≤ 2 := (div_le_iff₀ hx₀).mpr hu.le
  refine lt_of_le_of_lt ?_ hv
  rw [div_mul_eq_mul_div _ _ ((D:ℝ)*∏ i, (P i:ℝ)), le_div_iff₀ hn']
  calc
    _ = ((n:ℝ)/X * X^(-ε)) * localMass D P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hnX (by positivity)).trans ha) (localMass_nonneg D P)

/-- Ceiling a positive real parameter still tends to infinity. -/
theorem ceil_top : Tendsto (fun X : ℝ => ⌈X⌉₊) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (N:ℝ)] with X hx
  exact Nat.cast_le.mp (hx.trans (Nat.le_ceil _))

/-- The upper mass constraint follows at the rounded index after replacing
delta by its minimum with one. -/
theorem mass_ceil {X M : ℝ} (hx : 1 ≤ X) (hm : M ≤ X^(1-δ)) :
    M ≤ (⌈X⌉₊:ℝ)^(1-min δ 1) :=
  hm.trans ((rpow_le_rpow_of_exponent_le hx
    (sub_le_sub_left (min_le_left _ _) _)).trans (rpow_le_rpow (zero_le_one.trans hx)
      (Nat.le_ceil _) (sub_nonneg.mpr (min_le_right _ _))))

/-- Rounding upwards only decreases the small box for exponents at most one. -/
theorem width_antitone {X M : ℝ} (hx : 0 < X) (hm : 0 ≤ M) (hk : κ ≤ 1) (d : ℕ) :
    width d M (⌈X⌉₊:ℝ) κ ≤ width d M X κ := by
  have hv := Nat.le_ceil X
  have hp := hx.trans_le hv
  unfold width
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc M]
  rw [← Real.rpow_sub_one hp.ne',← Real.rpow_sub_one hx.ne']
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx hv (sub_nonpos.mpr hk)) hm

/-- Omitting the final integer of the rounded block guarantees membership
in the genuine real half-open block. -/
theorem interior_mem {X : ℝ} (hx : 0 ≤ X) {n : ℕ}
    (hn : n ∈ Ico ⌈X⌉₊ (2*⌈X⌉₊)) (hb : n ≠ 2*⌈X⌉₊-1) :
    X ≤ n ∧ (n:ℝ) < 2*X := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have h : (n:ℝ)+2 ≤ 2*(⌈X⌉₊:ℝ) := by exact_mod_cast (by omega : n+2 ≤ 2*⌈X⌉₊)
  exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr hl),by linarith [Nat.ceil_lt_add_one hx]⟩

variable [Nonempty ι]

/-- The graph sieve allows the usual sparse exceptional set plus the
last row of the integer block. This is uniform in all prescriptions. -/
theorem interior_survivor (C : CoordinateSubspace)
    (h : ∀ i, PhaseData (fun n => u n i) (α i) (β i) (γ i))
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
  filter_upwards [GraphSieve.abundant C h hi hG S hκ hk hk' (K+1), hK,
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

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
