module

import Batteries.Tactic.Lint
public import OddZeta.Equidistribution
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import OddZeta.Congruences
public import OddZeta.GridPhase
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
public import OddZeta.Expansion
public import OddZeta.Arithmetic

/-! # OddZeta.Gap · v0.2.0 -/

@[expose] public section

/-! ## Simultaneous density one for two asymptotically affine phases

Separate integer returns are sparse for each irrational slope. This
does not require rational independence of the two slopes, which in
this application differ by a rational factor.
-/

namespace OddZeta.Kernel.Den
open Filter Finset Topology

/-- The phase differs by o(1) from an affine function with irrational slope. -/
def AffineLimit (f : ℕ → ℝ) : Prop :=
  ∃ a b : ℝ, Irrational a ∧ Tendsto (fun n : ℕ => f n - (a*n+b)) atTop (𝓝 0)

/-- The phase stays at least 1/n away from every integer. -/
def Safe (f : ℕ → ℝ) (n : ℕ) : Prop := 1 / (n : ℝ) ≤ distZ (f n)

/-- The order on the reals decides this predicate classically. -/
noncomputable instance safeDecidable (f : ℕ → ℝ) : DecidablePred (Safe f) :=
  fun n => by unfold Safe; infer_instance

/-- Unsuccessful indices in [0,N). -/
noncomputable def bad (f : ℕ → ℝ) (N : ℕ) : Finset ℕ :=
  (range N).filter fun n => ¬Safe f n

/-- Number of simultaneous successes in [0,N). -/
noncomputable def bothCount (f g : ℕ → ℝ) (N : ℕ) : ℕ :=
  ((range N).filter fun n => Safe f n ∧ Safe g n).card

/-- Given any nonzero distance d, two failures at distance d
are impossible sufficiently far along the sequence. -/
theorem return_separated {f : ℕ → ℝ} (hf : AffineLimit f) (d : ℕ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ¬Safe f n → Safe f (n+d) := by
  obtain ⟨a,b,ha,he⟩ := hf
  let E := fun n : ℕ => |f n - (a*n+b)| + 1/(n : ℝ)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [abs_zero, zero_add] using he.abs.add tendsto_one_div_atTop_nhds_zero_nat
  have near (n : ℕ) (hn : ¬Safe f n) : |a*n + b - (round (f n) : ℤ)| ≤ E n := by
    refine (abs_sub_le _ (f n) _).trans ?_
    rw [abs_sub_comm (a*n+b)]
    exact add_le_add le_rfl (le_of_not_ge hn)
  have hp : 0 < distZ (d*a) :=
    abs_pos.mpr (sub_ne_zero.mpr ((ha.natCast_mul hd.ne').ne_int _))
  have hlim := (hE.comp (tendsto_add_atTop_nat d)).add hE
  rw [zero_add] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hp)] with n hn
  intro hn₀
  by_contra hn₁
  have hb : E (n+d) + E n < distZ (d*a) := hn
  apply not_le.mpr hb
  refine (distZ_le _ (round (f (n+d)) - round (f n))).trans ?_
  rw [Int.cast_sub,
    show (d : ℝ)*a - ((round (f (n+d)) : ℝ) - (round (f n) : ℝ)) =
      (a*↑(n+d) + b - (round (f (n+d)) : ℤ)) -
      (a*n + b - (round (f n) : ℤ)) by push_cast; ring]
  exact (abs_sub _ _).trans (add_le_add (near _ hn₁) (near _ hn₀))

/-- Every fixed-length late interval contains at most one exception. -/
theorem late_separated {f : ℕ → ℝ} (hf : AffineLimit f) (q : ℕ) :
    ∃ M : ℕ, ∀ i j : ℕ, M ≤ i → i < j → j < i+q → ¬Safe f i → Safe f j := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ d ∈ range q, 0 < d → ¬Safe f n → Safe f (n+d) := by
    apply (eventually_all_finset _).mpr
    intro d _
    by_cases hd : 0 < d
    · exact (return_separated hf d hd).mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ h' => (hd h').elim
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  refine ⟨M,fun i j hi hij hj ht => ?_⟩
  simpa only [Nat.add_sub_of_le hij.le] using hM i hi (j-i)
    (mem_range.mpr (by omega)) (by omega) ht

/-- A fixed initial segment plus at most one exception per quotient class. -/
theorem bad_bound {f : ℕ → ℝ} (hf : AffineLimit f) {q : ℕ} (hq : 0 < q) :
    ∃ M : ℕ, ∀ N : ℕ, (bad f N).card ≤ M + N/q + 1 := by
  obtain ⟨M,hM⟩ := late_separated hf q
  refine ⟨M,fun N => ?_⟩
  let r := fun j : ℕ => if j < M then j else M+j/q
  have hi : ∀ i ∈ bad f N, ∀ j ∈ bad f N, i < j → r i ≠ r j := by
    intro i hi j hj hij he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    by_cases hmi : i < M
    · have hn : 0 ≤ j/q := Nat.zero_le _
      unfold r at he
      split_ifs at he <;> omega
    have hmj : ¬j < M := by omega
    simp only [r, ite_eq_right hmi, ite_eq_right hmj, Nat.add_right_inj] at he
    have hd := Nat.div_add_mod i q
    rw [he] at hd
    have hd' := Nat.div_add_mod j q
    have h' := Nat.mod_lt j hq
    exact hj' (hM i j (by omega) hij (by omega) hi')
  apply le_trans _ (card_range (M+N/q+1)).le
  refine card_le_card_of_injOn r ?_ ?_
  · intro i hi
    have hn := Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le (c := q)
    have hn' : 0 ≤ N/q := Nat.zero_le _
    apply mem_range.mpr
    unfold r
    split <;> omega
  · intro i hi' j hj he
    exact le_antisymm (le_of_not_gt (fun h' => hi j hj i hi' h' he.symm))
      (le_of_not_gt (fun h' => hi i hi' j hj h' he))

/-- The exceptions for either sequence are bounded by the sum of their two counts. -/
theorem both_bound (f g : ℕ → ℝ) (N : ℕ) :
    N ≤ bothCount f g N + ((bad f N).card + (bad g N).card) := by
  let B := (range N).filter fun i => ¬(Safe f i ∧ Safe g i)
  have ht : B ⊆ bad f N ∪ bad g N := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    by_cases hf : Safe f i
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,fun hg => h ⟨hf,hg⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hf⟩)
  have hb := (card_le_card ht).trans (card_union_le _ _)
  have he : bothCount f g N + B.card = N := by
    unfold bothCount B
    rw [card_filter_add_card_filter_not, card_range]
  exact he.ge.trans (Nat.add_le_add_left hb _)

/-- Natural density one of rows where both phases avoid the shrinking target. -/
theorem both_density {f g : ℕ → ℝ} (hf : AffineLimit f) (hg : AffineLimit g) :
    Tendsto (fun N : ℕ => (bothCount f g N : ℝ) / N) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨q,hq,hq'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < δ/4)))).exists
  obtain ⟨M,hM⟩ := bad_bound hf hq
  obtain ⟨K,hK⟩ := bad_bound hg hq
  have he := ht.const_mul ((M:ℝ)+K+2)
  rw [mul_zero] at he
  refine eventually_atTop.mp ?_
  filter_upwards [he.eventually (gt_mem_nhds (by positivity : (0:ℝ) < δ/2)),
    eventually_gt_atTop (0:ℕ)] with N hn hn'
  have hs : (bothCount f g N:ℝ) ≤ N := by
    have hle : bothCount f g N ≤ N := (card_filter_le _ _).trans_eq (card_range _)
    exact_mod_cast hle
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn'
  have hl : (N:ℝ) ≤ bothCount f g N + ((M:ℝ)+K+2+2*↑(N/q)) := by
    have h : N ≤ bothCount f g N + (M+K+2+2*(N/q)) := by
      have h₁ := hM N
      have h₂ := hK N
      have h₃ := both_bound f g N
      omega
    exact_mod_cast h
  have hd := Nat.cast_div_le (α := ℝ) (m := N) (n := q)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg
    (sub_nonneg.mpr ((div_le_one hp).mpr hs))]
  calc
    _ ≤ ((M:ℝ)+K+2)*(1/N) + 2*(1/(q:ℝ)) := by
      have hb : (N:ℝ) - bothCount f g N ≤ (M:ℝ)+K+2+2*((N:ℝ)/q) := by linarith
      have hz := div_le_div_of_nonneg_right hb hp.le
      rw [sub_div, div_self hp.ne', add_div, mul_div_assoc, div_right_comm,
        div_self hp.ne'] at hz
      rwa [mul_one_div]
    _ < _ := by linarith

end OddZeta.Kernel.Den

/-! ## The primitive gap on two adjacent corrected rows (§5)

This argument separates the unconditional denominator estimate from
the required estimate on the distance to an integer in each row.
-/

namespace OddZeta.Kernel.Den
open Filter Real Topology

/-- The actual phase of the grid at order seven. This definition unfolds
to the order-seven instance of gridPhase, without using the mean identity. -/
noncomputable abbrev phase7 (e n : ℕ) : ℝ := gridPhase 4 e n

/-- The quantity on the left of the primitive-gap inequality, for one row. -/
noncomputable def defect (n e : ℕ) (m : ℤ) : ℝ :=
  (point n e m).den * |zetaReal 7 - (point n e m : ℝ)|

/-- The exponent in the two-row primitive bound. -/
noncomputable def primitiveRate : ℝ := 14 - 15*log 2

/-- This exponent is strictly positive. -/
theorem primitiveRate_pos : 0 < primitiveRate := by
  unfold primitiveRate
  linarith [Real.log_two_lt_d9]

/-- Upper bound for the logarithm of the grid, with an explicit logarithmic loss. -/
theorem log_grid_upper {n : ℕ} (hn : 0 < n) :
    log (gridSize n) ≤ 4*log n + 10*(n : ℝ)*log 2 := by
  have hb := Nat.centralBinom_pos n
  rw [gridSize_real, log_mul (by positivity) (by positivity),
    log_div (by positivity) (by norm_num), log_pow, log_pow]
  norm_num
  linarith only [log_central_le n, log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Convert a phase displacement by an integer to the actual approximation error. -/
theorem phase_distance {n : ℕ} (hn : 0 < n) (e : ℕ) (m : ℤ) :
    |phase7 e n - (((-1 : ℤ)^n*m : ℤ) : ℝ)| =
      (gridSize n : ℝ) * |zetaReal 7 - (point n e m : ℝ)| := by
  have hq := gridSize_pos hn
  have hr : (gridSize n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have he : phase7 e n - (((-1 : ℤ)^n*m : ℤ) : ℝ) =
      (-1 : ℝ)^n * ((gridSize n : ℝ) * (zetaReal 7 - (point n e m : ℝ))) := by
    rw [phase7, gridPhase, point]
    norm_num
    field_simp
    ring
  rw [he, abs_mul, abs_neg_one_pow, one_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Put the logarithmic error terms into the desired arbitrarily small loss. -/
theorem primitive_scale {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      log (exp ((primitiveRate-ε)*n) * gridSize n * (n : ℝ)^2) ≤ (rate-ε)*n/2 := by
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hl.eventually (gt_mem_nhds (show 0 < ε/12 by positivity))] with n hn hlog
  have ht := (div_lt_iff₀ (show 0 < (n : ℝ) by positivity)).mp hlog
  have hq := gridSize_pos hn
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_pow, Nat.cast_ofNat]
  unfold primitiveRate rate
  linarith only [log_grid_upper hn,ht]

/-- A sufficiently large denominator and an n⁻² bound on the phase
force the exponential primitive gap in that row. -/
theorem gap_one {n e : ℕ} (hn : 0 < n) (m : ℤ) (B : ℝ) (hB : 0 < B)
    (hd : log (B * gridSize n * (n : ℝ)^2) ≤ log (point n e m).den)
    (hp : 1 / (n : ℝ)^2 ≤ |phase7 e n - (((-1 : ℤ)^n*m : ℤ) : ℝ)|) :
    B ≤ defect n e m := by
  have hq := gridSize_pos hn
  have hp' := (point n e m).den_pos
  have hle := (log_le_log_iff (by positivity) (by positivity)).mp hd
  rw [phase_distance hn] at hp
  have hs := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (point n e m).den)
  rw [mul_one_div, mul_left_comm _ (gridSize n : ℝ)] at hs
  rw [mul_comm B] at hle
  have aux := (le_div_iff₀ (show 0 < (n : ℝ)^2 by positivity)).mpr hle
  exact (mul_le_mul_iff_right₀ (show 0 < (gridSize n : ℝ) by positivity)).mp (aux.trans hs)

/-- Uniform two-row gap for any corrections whose scaled displacements
each exceed the threshold. The threshold is checked before choosing a row. -/
theorem gap_pair {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℤ,
      1/(n : ℝ)^2 ≤ |phase7 0 n - (((-1 : ℤ)^n*i : ℤ) : ℝ)| →
      1/(n : ℝ)^2 ≤ |phase7 1 n - (((-1 : ℤ)^n*j : ℤ) : ℝ)| →
      exp ((primitiveRate-ε)*n) ≤ max (defect n 0 i) (defect n 1 j) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), primitive_scale hε,
    denominator_growth hε] with n hn hs hd
  intro i j hi hj
  have h := hd i j
  have h₀ := (point n 0 i).den_pos
  have h₁ := (point n 1 j).den_pos
  rw [productDen, Nat.cast_mul, log_mul (by positivity) (by positivity)] at h
  rcases le_total (log (point n 0 i).den) (log (point n 1 j).den) with he | he
  · refine le_max_of_le_right (gap_one hn j _ (exp_pos _) ?_ hj)
    linarith only [hs, he, h]
  · refine le_max_of_le_left (gap_one hn i _ (exp_pos _) ?_ hi)
    linarith only [hs, he, h]

/-- A pair of lower bounds on distance to the integer lattice suffices
simultaneously for all corrections. -/
theorem gap_distances {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1/(n : ℝ)^2 ≤ distZ (phase7 0 n) →
      1/(n : ℝ)^2 ≤ distZ (phase7 1 n) →
      ∀ i j : ℤ, exp ((primitiveRate-ε)*n) ≤ max (defect n 0 i) (defect n 1 j) := by
  filter_upwards [gap_pair hε] with n hn
  intro h₀ h₁ i j
  exact hn i j (h₀.trans (distZ_le _ _)) (h₁.trans (distZ_le _ _))

/-- The shrinking threshold 1/n also suffices. -/
theorem gap_safe {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Safe (phase7 0) n → Safe (phase7 1) n →
      ∀ i j : ℤ, exp ((primitiveRate-ε)*n) ≤ max (defect n 0 i) (defect n 1 j) := by
  filter_upwards [gap_distances hε, eventually_gt_atTop (0 : ℕ)] with n hn hp
  have ht : (1 : ℝ)/(n : ℝ)^2 ≤ 1/n :=
    one_div_le_one_div_of_le (by positivity)
      (le_self_pow₀ (Nat.one_le_cast.mpr hp) (by decide : 2 ≠ 0))
  intro h₀ h₁
  exact hn (ht.trans h₀) (ht.trans h₁)

/-- Density-one form. No independence relation between the two slopes is imposed. -/
theorem gap_density (h₀ : AffineLimit (phase7 0)) (h₁ : AffineLimit (phase7 1)) :
    Tendsto (fun N : ℕ => (bothCount (phase7 0) (phase7 1) N : ℝ) / N) atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Safe (phase7 0) n → Safe (phase7 1) n →
      ∀ i j : ℤ, exp ((primitiveRate-ε)*n) ≤ max (defect n 0 i) (defect n 1 j) :=
  ⟨both_density h₀ h₁,fun _ he => gap_safe he⟩

/-- Without a correction it already suffices that both absolute phases tend to infinity. -/
theorem gap_uncorrected (h₀ : Tendsto (phase7 0) atTop atTop)
    (h₁ : Tendsto (phase7 1) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp ((primitiveRate-ε)*n) ≤ max (defect n 0 0) (defect n 1 0) := by
  filter_upwards [gap_pair hε, h₀.eventually (eventually_ge_atTop 1),
    h₁.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0 : ℕ)] with n hn ha hb hp
  have ht : (1 : ℝ)/(n : ℝ)^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (Nat.one_le_cast.mpr hp))
  apply hn 0 0
  · simp only [mul_zero, Int.cast_zero, sub_zero]
    exact ht.trans (ha.trans (le_abs_self _))
  · simp only [mul_zero, Int.cast_zero, sub_zero]
    exact ht.trans (hb.trans (le_abs_self _))

/-- Conditional extension to all sufficiently large n once the two
distances have the required eventual lower bounds. -/
theorem gap_eventual (h : ∀ e ≤ 1, ∀ᶠ n : ℕ in atTop, 1/(n : ℝ)^2 ≤ distZ (phase7 e n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℤ,
      exp ((primitiveRate-ε)*n) ≤ max (defect n 0 i) (defect n 1 j) := by
  filter_upwards [gap_distances hε, h 0 (by decide), h 1 (by decide)] with n hn ha hb
  exact hn ha hb

end OddZeta.Kernel.Den

/-! ## Applying the primitive gap to actual phases (§5) -/

namespace OddZeta.Kernel.Den
open Filter Real Topology

/-- Removing the inverse-linear term leaves an asymptotically affine sequence. -/
theorem affine_limit {f : ℕ → ℝ} {a b c : ℝ}
    (h : Asym.Err 2 (fun n => f n - (a*n+b+c/n))) :
    Tendsto (fun n : ℕ => f n - (a*n+b)) atTop (𝓝 0) := by
  have he := (h.weaken (by decide : 1 ≤ 2)).limit.add
    (tendsto_const_div_atTop_nhds_zero_nat c)
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards with n
  ring

/-- Positive slope forces divergence, regardless of either lower-order coefficient. -/
theorem diverges {f : ℕ → ℝ} {a b c : ℝ} (ha : 0 < a)
    (h : Asym.Err 2 (fun n => f n - (a*n+b+c/n))) : Tendsto f atTop atTop := by
  have he : Tendsto (fun n : ℕ => a*n+b) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_add tendsto_const_nhds
  refine (he.atTop_add (affine_limit h)).congr' ?_
  filter_upwards with n
  ring

/-- Density one with a single analytic input for the translated row.
The expansion of the diagonal row has already been proved. -/
theorem from_translated {b c : ℝ} (ht : Transcendental ℚ (log 2))
    (h : Asym.Err 2 (fun n => phase7 1 n - (Asym.kappa 4/16*n+b+c/n))) :
    Tendsto (fun N : ℕ => (bothCount (phase7 0) (phase7 1) N : ℝ) / N) atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Safe (phase7 0) n → Safe (phase7 1) n →
      ∀ i j : ℤ, exp ((primitiveRate-ε)*n) ≤ max (defect n 0 i) (defect n 1 j) := by
  have hi := (Asym.slope_transcendental ht (by decide : 0 < 4)).irrational
  have hi' : Irrational (Asym.kappa 4 / 16) := by
    simpa using hi.div_natCast (by decide : (16:ℕ) ≠ 0)
  exact gap_density ⟨_,_,hi,affine_limit (phase_expansion (by decide : 0 < 4))⟩
    ⟨_,_,hi',affine_limit h⟩

/-- For uncorrected rows the slope only needs to be positive. -/
theorem uncorrected_of_translated {b c : ℝ}
    (h : Asym.Err 2 (fun n => phase7 1 n - (Asym.kappa 4/16*n+b+c/n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp ((primitiveRate-ε)*n) ≤ max (defect n 0 0) (defect n 1 0) := by
  have hk : 0 < Asym.kappa 4 := by
    rw [Asym.kappa_eq]
    exact div_pos (mul_pos (by norm_num) (pow_pos Asym.center_pos _))
      (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  exact gap_uncorrected (diverges hk (phase_expansion (by decide : 0 < 4)))
    (diverges (div_pos hk (by norm_num)) h) hε

end OddZeta.Kernel.Den

/-! ## Three terms for the first translated row from a finite horizontal step (§5)

The subtraction of the two weights removes the geometric denominator.
Only the third and fourth raw moments remain. This bypasses a second
Taylor theorem for the tilted integrand.
-/

namespace OddZeta.Kernel.Den
open Finset PowerSeries
open Asym (eps Err)

/-- k-th raw moment, expressed as a Taylor coefficient. -/
noncomputable def raw (k n : ℕ) : ℝ :=
  k.factorial * ((coeff k (F n n) : ℚ) : ℝ) / massF n n

/-- Centering gives a finite triangular convolution. -/
theorem triangular {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Asym.moment density n k = ∑ i ∈ range (k+1),
      (k.choose i : ℝ) * (-Asym.center)^i * raw (k-i) n := by
  rw [density_moment hn, shifted, eg_mul, sum_div]
  apply sum_congr rfl
  intro i _
  rw [eg, eg, scalarExp_coeff, lift_coeff, raw,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]
  ring

/-- The horizontal step has two Taylor coefficients. -/
theorem centered_step (n : ℕ) :
    coeff 4 (G n n) = 3*(n:ℚ)*coeff 4 (F n n) - 2 * coeff 3 (F n n) := by
  have h : G n n = C (3 * (n : ℚ)) * F n n - C 2 * (X * F n n) := by
    rw [G, D, map_mul, map_ofNat, map_ofNat, map_natCast]
    ring
  rw [h, map_sub, coeff_C_mul, coeff_C_mul, mul_comm X, coeff_succ_mul_X 3]

/-- The difference of the phases is a polynomial moment. -/
theorem phase_step {n : ℕ} (hn : 0 < n) :
    phase7 0 n - phase7 1 n = (3/2 * n * raw 4 n - 4 * raw 3 n) / 720 := by
  have he := horizontal_eq hn n
  rw [horizontal, centered_step] at he
  have hz := Rat.cast_ne_zero (α := ℝ) |>.mpr (Z_ne n)
  have hm := (massF_pos n hn).ne'
  rw [phase7, phase7, gridPhase, gridPhase, Nat.add_zero n, ← grid_equation hn, ← mul_sub,
    sub_sub_sub_cancel_left, ← Rat.cast_sub, he]
  norm_num [raw, Nat.factorial]
  field_simp
  ring

/-- Invert the centering relation to the two required orders. -/
theorem raw_identity {n : ℕ} (hn : 0 < n) :
    raw 3 n = Asym.center^3 + 3*Asym.center^2*Asym.moment density n 1 +
      3*Asym.center*Asym.moment density n 2 + Asym.moment density n 3 ∧
    raw 4 n = Asym.center^4 + 4*Asym.center^3*Asym.moment density n 1 +
      6*Asym.center^2*Asym.moment density n 2 + 4*Asym.center*Asym.moment density n 3 + Asym.moment density n 4 := by
  have h₀ := triangular hn 0
  have h₁ := triangular hn 1
  have h₂ := triangular hn 2
  have h₃ := triangular hn 3
  have h₄ := triangular hn 4
  norm_num [sum_range_succ, Nat.choose, density_mass hn] at h₀ h₁ h₂ h₃ h₄
  constructor
  · linear_combination - Asym.center^3*h₀ - 3*Asym.center^2*h₁ - 3*Asym.center*h₂ - h₃
  · linear_combination - Asym.center^4*h₀ - 4*Asym.center^3*h₁ - 6*Asym.center^2*h₂ - 4*Asym.center*h₃ - h₄

/-- The translated intercept differs from the diagonal one by a cubic. -/
noncomputable def translatedB : ℝ :=
  Asym.lambda 4 - (14*Asym.center^3 + 18*Asym.center^2)/720

/-- The reciprocal correction is again a polynomial at the same logarithmic center. -/
noncomputable def translatedC : ℝ :=
  Asym.rho 4 - (3*Asym.center^3 + 135*Asym.center^2 + 204*Asym.center + 36)/1440

/-- The fourth raw moment with an error of order three. -/
theorem fourth_expansion :
    Err 3 (fun n => raw 4 n - (Asym.center^4 +
      (12*Asym.center^3 + 12*Asym.center^2) * eps n +
      (Asym.center^3 + 69*Asym.center^2 + 84*Asym.center + 12) * eps n^2)) := by
  let M := density_moments
  refine ((((M.first.error.scale (4*Asym.center^3)).plus
    (M.second.error.scale (6*Asym.center^2))).plus
    (M.third.error.scale (4*Asym.center))).plus M.fourth.error).eq ?_
  intro n hn
  rw [(raw_identity hn).2]
  ring

/-- The third raw moment is only needed to the first correction. -/
theorem third_expansion :
    Err 2 (fun n => raw 3 n - (Asym.center^3 +
      (9*Asym.center^2 + 6*Asym.center) * eps n)) := by
  let M := density_moments
  refine (((M.first.leading.scale (3*Asym.center^2)).plus
    (M.second.leading.scale (3*Asym.center))).plus M.third.leading).eq ?_
  intro n hn
  rw [(raw_identity hn).1]
  ring

/-- The complete shifted expansion using the unshifted theorem and the exact step. -/
theorem translated_expansion :
    Err 2 (fun n => phase7 1 n - (Asym.kappa 4/16*n + translatedB + translatedC/n)) := by
  have h := (((fourth_expansion.mul_n).scale (3/2)).minus
    (third_expansion.scale 4)).scale (1/720)
  refine ((phase_expansion (by decide : 0 < 4)).minus h).eq ?_
  intro n hn
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he := phase_step hn
  change phase7 0 n - phase7 1 n = _ at he
  rw [show phase7 1 n = phase7 0 n - (3/2 * n * raw 4 n - 4 * raw 3 n) / 720 by
        linarith only [he], phase7, translatedB, translatedC, eps,
      Asym.kappa_eq, show (4+2:ℕ).factorial = 720 by decide, Nat.cast_ofNat]
  field_simp
  ring

/-- On one fixed set of density one the two-row primitive estimate
holds for all pairs of integer corrections. The logarithm hypothesis is discharged
in Approx.density_one by LogTwo.transcendental. -/
theorem primitive_density (ht : Transcendental ℚ (Real.log 2)) :
    Filter.Tendsto (fun N : ℕ => (bothCount (phase7 0) (phase7 1) N : ℝ) / N)
      Filter.atTop (nhds 1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, Safe (phase7 0) n → Safe (phase7 1) n →
      ∀ i j : ℤ, Real.exp ((primitiveRate-ε)*n) ≤ max (defect n 0 i) (defect n 1 j) :=
  from_translated ht translated_expansion

/-- In the absence of corrections the primitive estimate is unconditional
for all sufficiently large indices. -/
theorem primitive_uncorrected {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp ((primitiveRate-ε)*n) ≤ max (defect n 0 0) (defect n 1 0) :=
  uncorrected_of_translated translated_expansion hε

end OddZeta.Kernel.Den

#lint+ docBlameThm
