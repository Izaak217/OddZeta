module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.GraphSieve · v0.3.1

Local factors and the large-divisor elimination in Theorem 8.3.
Edges are ordered once each, with arbitrary orientation.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Vectors modulo p forced to vanish at both endpoints of e. -/
def cylinder (p : Nat.Primes) (e : ι × ι) : Finset (ι → ZMod p.val) :=
  have : NeZero p.val := ⟨p.2.ne_zero⟩
  Fintype.piFinset fun i => if i ∈ ({e.1, e.2} : Finset ι) then {0} else univ

/-- Membership is exactly simultaneous vanishing. -/
theorem mem_cylinder (p : Nat.Primes) (e : ι × ι) (x : ι → ZMod p.val) :
    x ∈ cylinder p e ↔ x e.1 = 0 ∧ x e.2 = 0 := by
  have : NeZero p.val := ⟨p.2.ne_zero⟩
  simp only [cylinder, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨by simpa using h e.1, by simpa using h e.2⟩
  · rintro ⟨hi,hj⟩ k
    split_ifs with hk
    · simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact mem_singleton.mpr hi
      · exact mem_singleton.mpr hj
    · exact mem_univ _

/-- The two independent zero coordinates cost exactly a factor of p squared. -/
theorem card_cylinder (p : Nat.Primes) (e : ι × ι) (he : e.1 ≠ e.2) :
    (cylinder p e).card * p.val ^ 2 = p.val ^ Fintype.card ι := by
  have : NeZero p.val := ⟨p.2.ne_zero⟩
  let t : Finset ι := {e.1,e.2}
  have ht : t.card = 2 := by simp [t, he]
  have hprod : p.val ^ 2 = ∏ i : ι, if i ∈ t then p.val else 1 := by
    rw [← prod_filter, show univ.filter (· ∈ t) = t by ext; simp, prod_const, ht]
  rw [hprod, cylinder, Fintype.card_piFinset, ← prod_mul_distrib]
  calc
    _ = ∏ _ : ι, p.val := by
      refine prod_congr rfl fun i _ => ?_
      unfold t
      split_ifs <;> simp [ZMod.card]
    _ = _ := by simp

/-- Union of the forbidden edge classes in row coordinates. -/
def bad (G : Finset (ι × ι)) (p : Nat.Primes) : Finset (ι → ZMod p.val) :=
  G.biUnion (cylinder p)

/-- Failure of one edge suffices. -/
theorem mem_bad (G : Finset (ι × ι)) (p : Nat.Primes) (x : ι → ZMod p.val) :
    x ∈ bad G p ↔ ∃ e ∈ G, x e.1 = 0 ∧ x e.2 = 0 := by
  simp only [bad, mem_biUnion, mem_cylinder]

/-- The local failure probability in the article. -/
def delta (G : Finset (ι × ι)) (p : Nat.Primes) : ℝ :=
  ((bad G p).card : ℝ) / (p.val : ℝ) ^ Fintype.card ι

/-- A failure probability is nonnegative. -/
theorem delta_nonneg (G : Finset (ι × ι)) (p : Nat.Primes) : 0 ≤ delta G p := by
  unfold delta
  positivity

/-- The all-ones vector simultaneously avoids all edges. -/
theorem delta_lt_one (G : Finset (ι × ι)) (p : Nat.Primes) : delta G p < 1 := by
  have : Fact p.val.Prime := ⟨p.2⟩
  have h : bad G p ⊂ univ := by
    refine ⟨subset_univ _, fun h => ?_⟩
    obtain ⟨e, _, hi, _⟩ := (mem_bad G p _).mp (h (mem_univ (fun _ => 1)))
    exact one_ne_zero hi
  have ht := card_lt_card h
  rw [card_univ, Fintype.card_fun, ZMod.card] at ht
  have hp := p.2.pos
  rw [delta, div_lt_one (by positivity)]
  exact_mod_cast ht

/-- Union bound with a constant given by the actual number of edges. -/
theorem delta_le {G : Finset (ι × ι)} (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (p : Nat.Primes) : delta G p ≤ G.card / (p.val : ℝ) ^ 2 := by
  have hp := p.2.pos
  have h : (bad G p).card * p.val ^ 2 ≤ G.card * p.val ^ Fintype.card ι := by
    calc
      _ ≤ (∑ e ∈ G, (cylinder p e).card) * p.val ^ 2 :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ _ ∈ G, p.val ^ Fintype.card ι := by
        rw [sum_mul]
        exact sum_congr rfl fun e he => card_cylinder p e (hG e he)
      _ = _ := by simp
  rw [delta, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

/-- Summability holds before deleting any set of prescribed primes. -/
theorem delta_summable {G : Finset (ι × ι)} (hG : ∀ e ∈ G, e.1 ≠ e.2) :
    Summable (delta G) := by
  have h := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective
    Nat.Primes.coe_nat_injective
  apply (h.mul_left (G.card : ℝ)).of_nonneg_of_le (delta_nonneg G)
  intro p
  change delta G p ≤ (G.card : ℝ) * (1 / (p.val : ℝ)^2)
  rw [mul_one_div]
  exact delta_le hG p

/-- The Euler product is convergent and strictly positive, even after an arbitrary
restriction of the index set of primes. -/
theorem euler_product {G : Finset (ι × ι)} (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (P : Set Nat.Primes) :
    Multipliable (fun p : P => 1 - delta G p.val) ∧
      0 < ∏' p : P, (1 - delta G p.val) := by
  have hpos (p : P) : 0 < 1 - delta G p.val := sub_pos.mpr (delta_lt_one _ _)
  have hs : Summable (fun p : P => Real.log (1 - delta G p.val)) := by
    have hs0 : Summable (fun p : P => delta G p.val) :=
      (delta_summable hG).comp_injective (show Function.Injective (fun p : P => p.val) from
        Subtype.val_injective)
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs0.neg
  refine ⟨Real.multipliable_of_summable_log hpos hs, ?_⟩
  rw [← Real.rexp_tsum_eq_tprod hpos hs]
  exact Real.exp_pos _

/-- Upper bound for a product of local failure probabilities at distinct primes. -/
theorem delta_prod_le {G : Finset (ι × ι)} (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (P : Finset Nat.Primes) :
    (∏ p ∈ P, delta G p) ≤ (G.card : ℝ) ^ P.card / ((∏ p ∈ P, p.val : ℕ) : ℝ) ^ 2 := by
  apply le_trans (prod_le_prod₀ (fun p _ => delta_nonneg G p) (fun p _ => delta_le hG p))
  rw [prod_div_distrib, prod_const, prod_pow, Nat.cast_prod]

/-- A product of distinct primes divides a signed integer if each prime does. -/
theorem primes_dvd (P : Finset Nat.Primes) (a : ℤ)
    (ha : ∀ p ∈ P, (p.val : ℤ) ∣ a) : ((∏ p ∈ P, p.val : ℕ) : ℤ) ∣ a := by
  rw [Int.natCast_dvd]
  have hi : Function.Injective (fun p : Nat.Primes => p.val) := Nat.Primes.coe_nat_injective
  have h := prod_image (s := P) (f := id) hi.injOn
  simp only [id_eq] at h
  rw [← h]
  apply prod_primes_dvd
  · intro m hm
    obtain ⟨p, _, rfl⟩ := mem_image.mp hm
    exact Nat.prime_iff.mp p.2
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    exact Int.natCast_dvd.mp (ha p hp)

section Lines

omit [Fintype ι] [DecidableEq ι]

/-- For z = t w + z', A and B denote the vectors Uw and Uz'. -/
def line (A B : ι → ℤ) (t : ℤ) (i : ι) : ℤ := A i * t + B i

/-- The determinant eliminates t along a line. -/
def det (A B : ι → ℤ) (e : ι × ι) : ℤ :=
  A e.1 * B e.2 - A e.2 * B e.1

/-- The relevant edges do not depend on the parameter t or the prime. -/
def active (G : Finset (ι × ι)) (A : ι → ℤ) : Finset (ι × ι) :=
  G.filter fun e => A e.1 ≠ 0 ∨ A e.2 ≠ 0

/-- A designated bad edge with at least one usable endpoint. -/
def hit (G : Finset (ι × ι)) (A B : ι → ℤ) (t : ℤ)
    (p : Nat.Primes) (e : ι × ι) : Prop :=
  e ∈ G ∧ (¬ (p.val : ℤ) ∣ A e.1 ∨ ¬ (p.val : ℤ) ∣ A e.2) ∧
    (p.val : ℤ) ∣ line A B t e.1 ∧ (p.val : ℤ) ∣ line A B t e.2

/-- Every prime with a usable bad edge divides its determinant. -/
theorem hit_det {G : Finset (ι × ι)} {A B : ι → ℤ} {t : ℤ}
    {p : Nat.Primes} {e : ι × ι} (h : hit G A B t p e) :
    e ∈ active G A ∧ (p.val : ℤ) ∣ det A B e := by
  obtain ⟨he,hu,hi,hj⟩ := h
  constructor
  · refine mem_filter.mpr ⟨he, ?_⟩
    exact hu.imp (fun h hz => h (hz ▸ dvd_zero _)) (fun h hz => h (hz ▸ dvd_zero _))
  · rw [show det A B e = A e.1 * line A B t e.2 - A e.2 * line A B t e.1 by
      unfold det line
      ring]
    exact dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_right hi _)

/-- The entire squarefree modulus divides one product independent of t and of the
choice of bad edges. Each prime can use a different edge. -/
theorem elimination {G : Finset (ι × ι)} {A B : ι → ℤ} {t : ℤ}
    {P : Finset Nat.Primes} (h : ∀ p ∈ P, ∃ e, hit G A B t p e) :
    ((∏ p ∈ P, p.val : ℕ) : ℤ) ∣ ∏ e ∈ active G A, det A B e := by
  apply primes_dvd
  intro p hp
  obtain ⟨e,he⟩ := h p hp
  obtain ⟨ha,hd⟩ := hit_det he
  exact hd.trans (dvd_prod_of_mem _ ha)

/-- A usable endpoint fixes the line parameter modulo its prime. -/
theorem endpoint_dvd {A B : ι → ℤ} {t u : ℤ} {p : Nat.Primes} {i : ι}
    (ha : ¬ (p.val : ℤ) ∣ A i) (ht : (p.val : ℤ) ∣ line A B t i)
    (hu : (p.val : ℤ) ∣ line A B u i) : (p.val : ℤ) ∣ t - u := by
  have hd : (p.val : ℤ) ∣ A i * (t - u) := by
    rw [mul_sub, ← add_sub_add_right_eq_sub (A i * t) (A i * u) (B i)]
    exact dvd_sub ht hu
  rw [Int.natCast_dvd, Int.natAbs_mul, p.2.dvd_mul] at hd
  exact Int.natCast_dvd.mpr (hd.resolve_left (fun h => ha (Int.natCast_dvd.mpr h)))

/-- For fixed designated edges all admissible parameters lie in one class
modulo the full squarefree modulus. -/
theorem parameter_dvd {G : Finset (ι × ι)} {A B : ι → ℤ} {t u : ℤ}
    {P : Finset Nat.Primes} {E : Nat.Primes → ι × ι}
    (ht : ∀ p ∈ P, hit G A B t p (E p)) (hu : ∀ p ∈ P, hit G A B u p (E p)) :
    ((∏ p ∈ P, p.val : ℕ) : ℤ) ∣ t - u := by
  apply primes_dvd
  intro p hp
  obtain ⟨_, h, hi, hj⟩ := ht p hp
  obtain ⟨_, _, hi', hj'⟩ := hu p hp
  rcases h with h | h
  · exact endpoint_dvd h hi hi'
  · exact endpoint_dvd h hj hj'

/-- A window of diameter smaller than the squarefree modulus contains at most one
parameter realizing a given designation. -/
theorem small_window {G : Finset (ι × ι)} {A B : ι → ℤ} {T : Finset ℤ}
    {P : Finset Nat.Primes} {E : Nat.Primes → ι × ι}
    (hw : ∀ t ∈ T, ∀ u ∈ T, (t - u).natAbs < ∏ p ∈ P, p.val)
    (hh : ∀ t ∈ T, ∀ p ∈ P, hit G A B t p (E p)) : T.card ≤ 1 := by
  refine card_le_one.mpr fun t ht u hu => sub_eq_zero.mp ?_
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (parameter_dvd (hh t ht) (hh u hu))
  rw [Int.natAbs_natCast]
  exact hw t ht u hu

end Lines

end OddZeta.GraphSieve
end

#lint+ docBlameThm
