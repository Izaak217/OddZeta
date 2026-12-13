module

import Batteries.Tactic.Lint
public import OddZeta.Prescribed
public import OddZeta.Counting
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.Minima · v0.2.0 -/

@[expose] public section

/-! ## Existence of a uniformly close row in each supported class (§§7, 9) -/

noncomputable section
namespace OddZeta.Asym

open Curve Filter Finset

variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
/-- Volume lower bound for a product of centered arcs with twice the target radius. -/
theorem centered_volume (θ : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hl : 0 ≤ 2*t) (hh : 2*t ≤ 1) :
    t^(Fintype.card ι) ≤ boxVol (fun i => centeredArc (θ i) (2*t) hl hh) := by
  simp only [boxVol, centeredArc,prod_const,card_univ]
  exact pow_le_pow_left₀ ht (by linarith) _

/-- An error allowance smaller than the expected number of hits ensures a
simultaneous approximation. In the large-radius case any row suffices. -/
theorem hit_of_box_bound (θ : ι → ℝ) (u : ℕ → ι → ℝ) {X : ℝ} {D : ℕ} (a : ℤ)
    (hD : 0 < D) (hd : (D : ℝ) ≤ X) {E : ℝ} (hE : 0 < E)
    (h : ∀ I : ι → Arc, |(boxCount (block X D a) u I : ℝ) - X/D * boxVol I| < E) :
    ∃ n ∈ block X D a, ∀ i,
      distZ (u n i - θ i) ≤ ((D/X) * E)^(1 / (Fintype.card ι : ℝ)) := by
  have hp : 0 < (D : ℝ) := by exact_mod_cast hD
  have hx := hp.trans_le hd
  let t := ((D : ℝ)/X * E)^(1 / (Fintype.card ι : ℝ))
  have ht : 0 < t := by unfold t; positivity
  by_cases hl : 1/2 ≤ t
  · obtain ⟨n,hn⟩ := block_nonempty hD hd a
    exact ⟨n,hn,fun i => (distZ_bounds _).2.trans hl⟩
  have h0 : 0 ≤ 2*t := by positivity
  have h1 : 2*t ≤ 1 := by linarith
  let I := fun i => centeredArc (θ i) (2*t) h0 h1
  have he : t^(Fintype.card ι) = (D : ℝ)/X * E := by
    unfold t
    rw [one_div,Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]
  have hv : E ≤ X/D * boxVol I := by
    calc
      _ = X/D * t^(Fintype.card ι) := by rw [he]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (centered_volume θ ht.le h0 h1) (by positivity)
  have hn : 0 < (boxCount (block X D a) u I : ℝ) := by linarith [(abs_lt.mp (h I)).1]
  obtain ⟨n,hn,hi⟩ := boxCount_pos (Nat.cast_pos.mp hn)
  refine ⟨n,hn,fun i => ?_⟩
  have hb : distZ (u n i - θ i) < 2*t/2 := hi i
  exact hb.le.trans_eq (by change 2*t/2 = t; ring)

/-- Uniform upper bound for arbitrary target, modulus and class. -/
theorem minimum_upper {S : Finset Nat.Primes} {u : ℕ → ι → ℝ} (hd : Discrepancy S u)
    (θ : ι → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D → (D : ℝ) ≤ X → ∀ a : ℤ,
      ∃ n ∈ block X D a, ∀ i,
        distZ (u n i - θ i) ≤ ((D/X) * X^ε)^(1 / (Fintype.card ι : ℝ)) := by
  obtain ⟨C,_,hC⟩ := hd (ε/2) (by positivity)
  filter_upwards [hC, (tendsto_rpow_atTop (by positivity : 0 < ε/2)).eventually
    (eventually_gt_atTop C)] with X hX hh
  intro D hs hD a
  have hp : 0 < D := hs ▸ sPart_pos S D
  have hx : 0 < X := lt_of_lt_of_le (by exact_mod_cast hp) hD
  refine hit_of_box_bound θ u a hp hD (by positivity) (fun I => (hX D hs hD a I).trans_lt ?_)
  calc
    _ < X^(ε/2) * X^(ε/2) := mul_lt_mul_of_pos_right hh (by positivity)
    _ = X^ε := by rw [← Real.rpow_add hx,add_halves]

end OddZeta.Asym
end

/-! ## Uniform lower bound on all multiples in a dyadic interval (§§7, 9) -/

noncomputable section
namespace OddZeta.Asym

open Curve Filter Finset

/-- The prescribed part of any nonzero multiple contains the whole given modulus. -/
theorem part_multiple {S : Finset Nat.Primes} {D n : ℕ}
    (hD : sPart S D = D) (hn : 0 < n) (hd : D ∣ n) :
    D ≤ sPart S n := by
  have he := sPart_dvd_sPart S hd hn.ne'
  rw [hD] at he
  exact Nat.le_of_dvd (sPart_pos S n) he

/-- Converting n to X uses a third of the exponent to absorb the factor two. -/
theorem dyadic_loss {ε X : ℝ} (he : 0 < ε) (hx : 2 ≤ X) (ht : 2 ≤ X^(ε/3))
    {n : ℝ} (hn : 0 < n) (hu : n ≤ 2*X) : 2 * X^(-ε) ≤ n^(-(ε/3)) := by
  have hp : 0 < X := by linarith
  have hs : n ≤ X^2 := by nlinarith
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ X^(-ε))).trans ?_
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos hn hs
    (by linarith : -(ε/3) ≤ 0))
  rw [← Real.rpow_add hp, ← Real.rpow_natCast_mul hp.le 2]
  congr 1
  push_cast
  ring

variable {ι : Type} [Fintype ι] {S : Finset Nat.Primes} {u : ℕ → ι → ℝ} {θ : ι → ℝ}

/-- Every multiple has the required product lower bound. The strict inequality
is convenient when extracting a large coordinate. -/
theorem minimum_lower (hp : ProductLower S u θ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D → (D : ℝ) ≤ X →
      ∀ n ∈ block X D 0, (D/X) * X^(-ε) < ∏ i, distZ (u n i - θ i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp (ε/3) (by positivity))
  filter_upwards [eventually_ge_atTop (2 : ℝ),eventually_ge_atTop (N : ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < ε/3)).eventually (eventually_ge_atTop 2)]
    with X hx hN' ht
  intro D hs _ n hn
  obtain ⟨hl,hu,hd⟩ := mem_block_zero.mp hn
  have hx' : 0 < X := by linarith
  have hn' := hx'.trans_le hl
  have hv := hN n (Nat.cast_le.mp (hN'.trans hl))
  have ha := dyadic_loss he hx ht hn' hu.le
  have hd' : (D : ℝ) ≤ sPart S n := Nat.cast_le.mpr
    (part_multiple hs (Nat.cast_pos.mp hn') hd)
  have hq : 0 < (sPart S n : ℝ) := by exact_mod_cast sPart_pos S n
  refine lt_of_le_of_lt ?_ hv
  rw [le_div_iff₀ (div_pos hn' hq)]
  calc
    _ = ((D : ℝ) / sPart S n) * ((n : ℝ) / X) * X^(-ε) := by ring
    _ ≤ 1 * 2 * X^(-ε) := by
      have h1 := (div_le_one hq).mpr hd'
      have h2 := (div_le_iff₀ hx').mpr hu.le
      gcongr
    _ ≤ _ := by simpa using ha

end OddZeta.Asym
end

/-! ## Product and maximum minima on every supported progression (§§7, 9) -/

noncomputable section
namespace OddZeta.Asym

open Curve Filter Finset

variable {ι : Type} [Fintype ι] {S : Finset Nat.Primes} {u : ℕ → ι → ℝ} {θ : ι → ℝ}

/-- Compare the product with a power of any common coordinate bound. -/
theorem prod_dist_le_pow {x : ι → ℝ} {t : ℝ} (h : ∀ i, distZ (x i) ≤ t) :
    (∏ i, distZ (x i)) ≤ t ^ Fintype.card ι := by
  have ht := prod_le_prod₀ (s := univ) (f := fun i => distZ (x i)) (g := fun _ => t)
    (fun _ _ => (distZ_bounds _).1) (fun i _ => h i)
  simpa only [prod_const,card_univ] using ht

variable [Nonempty ι]

/-- Passing to the d-th root weakens a positive loss and also weakens a negative gain. -/
theorem dim_root {d : ℕ} (hd : d ≠ 0) {A X ε : ℝ} (ha : 0 ≤ A)
    (hx : 1 ≤ X) (he : 0 < ε) :
    (A * X^ε)^(1 / (d : ℝ)) ≤ A^(1 / (d : ℝ)) * X^ε ∧
    (A^(1 / (d : ℝ)) * X^(-ε))^d ≤ A * X^(-ε) := by
  have hp := zero_lt_one.trans_le hx
  have h1 : 1 ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  constructor
  · rw [Real.mul_rpow ha (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le
      (Real.one_le_rpow hx he.le) ((div_le_one (by linarith : 0 < (d : ℝ))).mpr h1)) (Real.rpow_nonneg ha _)
  · rw [mul_pow,one_div,Real.rpow_inv_natCast_pow ha hd,← Real.rpow_mul_natCast hp.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)) ha

/-- Uniform product and maximum estimates on dyadic blocks of multiples of
arbitrary supported moduli. -/
theorem minima (hd : Discrepancy S u) (hp : ProductLower S u θ) :
    ProductMin S u θ ∧ MaxMin S u θ := by
  constructor
  · intro ε he
    filter_upwards [minimum_lower hp he,minimum_upper hd θ he] with X hl hu
    intro D hs hD
    obtain ⟨n,hn,hn'⟩ := hu D hs hD 0
    refine ⟨fun m hm => (hl D hs hD m hm).le,n,hn,?_⟩
    have hpD : 0 < D := hs ▸ sPart_pos S D
    have hx : 0 < X := lt_of_lt_of_le (by exact_mod_cast hpD) hD
    refine (prod_dist_le_pow (x := fun i => u n i - θ i) hn').trans_eq ?_
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]
  · intro ε he
    filter_upwards [eventually_ge_atTop (1 : ℝ),minimum_lower hp he,minimum_upper hd θ he]
      with X hx hl hu
    intro D hs hD
    have hx' := zero_lt_one.trans_le hx
    have ht := dim_root (Fintype.card_ne_zero (α := ι))
      (show 0 ≤ (D : ℝ)/X by positivity) hx he
    obtain ⟨n,hn,hn'⟩ := hu D hs hD 0
    refine ⟨?_,n,hn,fun i => (hn' i).trans ht.1⟩
    intro m hm
    by_contra! h
    have hc := prod_dist_le_pow (x := fun i => u m i - θ i) (fun i => (h i).le)
    exact (not_lt_of_ge (hc.trans ht.2)) (hl D hs hD m hm)

end OddZeta.Asym
end

#lint+ docBlameThm
