module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Proposition 7.6: counting exceptional rational tuples · v3.0.8

Complete self-contained proof of Proposition 7.6 (eq. (7.9)) in Section 7.6:
for fixed Fermat levels `q_1, ..., q_h ≥ 3`, among all ordered `h`-tuples of
reduced fractions `t_i = c_i / d_i` with `1 ≤ c_i < d_i ≤ H`, the number of
tuples failing the sufficient two-prime isolation conditions of Corollary 7.5
is `O_{q_1,...,q_h}(H^{2h - 1/2})`.

The proof follows `beta.tex` lines 214–231 using completely elementary bounds:
1. Powerful (squarefull) decomposition `m = a^2 b^3` (`b` squarefree) and
   telescoping bound `∑_{b=1}^B b^{-3/2} ≤ 3` giving `#{powerful m ≤ Y} ≤ 3 √Y`.
2. Multiplicative divisor sum `f(M) = ∏_{p ∣ M} (1 + 1 / √p)` giving
   `#{1 ≤ n ≤ H : no unit prime outside M} ≤ 3 √H f(M)` for `M ≠ 0`.
3. Squarefree Euler expansion `∑_{n=1}^H f(n)^3 ≤ exp(21) H`.
4. Three-term AM-GM `xyz ≤ (x^3 + y^3 + z^3)/3` giving
   `∑_{1 ≤ c < d ≤ H} f(c) f(d) f(d - c) ≤ exp(21) H^2`.
5. Union bound over `i = 1, ..., h` yielding the explicit `O(H^{2h - 1/2})` bound.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.FermatCounting

open Finset Real
open scoped Classical

section RealProdHelpers

/-- Product of real numbers each `≥ 1` is `≥ 1`. -/
theorem real_one_le_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    nlinarith

/-- Monotonicity of finite products of nonnegative real numbers. -/
theorem real_prod_le_prod {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hf_i := hf i (Finset.mem_insert_self i s)
    have hfg_i := hfg i (Finset.mem_insert_self i s)
    have hprod_f : 0 ≤ ∏ j ∈ s, f j :=
      Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hprod_le := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hfg j (Finset.mem_insert_of_mem hj))
    exact mul_le_mul hfg_i hprod_le hprod_f (hf_i.trans hfg_i)

/-- Distribution of a product of sums over `Fintype.piFinset` without requiring
`Fintype` on the ambient target type. -/
theorem sum_piFinset_prod {ι α : Type} [Fintype ι] (t : ι → Finset α) (g : ι → α → ℝ) :
    ∑ f ∈ Fintype.piFinset t, ∏ i : ι, g i (f i) = ∏ i : ι, ∑ x ∈ t i, g i x := by
  have h1 := Finset.prod_sum (s := (Finset.univ : Finset ι)) (t := t) (f := g)
  rw [h1]
  refine Finset.sum_bij (fun f hf => fun i _ => f i) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_pi]
    intro i _
    exact Fintype.mem_piFinset.mp hf i
  · intro f₁ _ f₂ _ heq
    funext i
    exact congrFun (congrFun heq i) (Finset.mem_univ i)
  · intro p hp
    refine ⟨fun i => p i (Finset.mem_univ i), ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_pi.mp hp i (Finset.mem_univ i)
  · intro f _
    exact (Finset.prod_attach Finset.univ (fun i => g i (f i))).symm

/-- Prime factorization of a product of distinct primes evaluates to `1` on the
set and `0` outside. -/
theorem factorization_prod_primes (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hq_prime : Nat.Prime q := hS q (Finset.mem_insert_self q s)
    have hs_prime : ∀ r ∈ s, Nat.Prime r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hs_pos : 0 < ∏ r ∈ s, r := Finset.prod_pos fun r hr => (hs_prime r hr).pos
    rw [Finset.prod_insert hq, Nat.factorization_mul hq_prime.ne_zero hs_pos.ne',
      Finsupp.add_apply, hq_prime.factorization, Finsupp.single_apply, ih hs_prime]
    by_cases hpq : q = p
    · subst hpq
      simp [hq]
    · have hpq' : p ≠ q := Ne.symm hpq
      simp [hpq, hpq']

/-- Product of powers of distinct primes dividing `m` divides `m`. -/
theorem prod_pow_dvd_of_primes {S : Finset ℕ} {k m : ℕ}
    (hprime : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ^ k ∣ m) :
    (∏ p ∈ S, p ^ k) ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime := hprime p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ k) (∏ q ∈ s, q ^ k) := by
      have hcop_prod : ∀ t : Finset ℕ, (∀ q ∈ t, Nat.Prime q ∧ p ≠ q) →
          Nat.Coprime (p ^ k) (∏ q ∈ t, q ^ k) := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | @insert q t hqt iht =>
          rw [Finset.prod_insert hqt]
          have hq := ht q (Finset.mem_insert_self q t)
          exact (((Nat.coprime_primes hp_prime hq.1).mpr hq.2).pow k k).mul_right
            (iht fun r hr => ht r (Finset.mem_insert_of_mem hr))
      exact hcop_prod s fun q hq => ⟨hs_prime q hq, fun h => hp (h ▸ hq)⟩
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
      (ih hs_prime fun q hq => hdvd q (Finset.mem_insert_of_mem hq))

end RealProdHelpers

section ElementaryTelescoping

/-- Elementary telescoping inequality: for every integer `b ≥ 2`,
`1 / (b * √b) ≤ 2 * (1 / √(b - 1) - 1 / √b)`. -/
theorem inv_mul_sqrt_le_telescoping {b : ℕ} (hb : 2 ≤ b) :
    1 / ((b : ℝ) * √(b : ℝ)) ≤ 2 * (1 / √((b - 1 : ℕ) : ℝ) - 1 / √(b : ℝ)) := by
  have hb1 : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by
    have : 1 ≤ b - 1 := by omega
    positivity
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  have hs1 : 0 < √((b - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hb1
  have hs0 : 0 < √(b : ℝ) := Real.sqrt_pos.mpr hb0
  have hlt : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast Nat.sub_le b 1
  have hsq_le : √((b - 1 : ℕ) : ℝ) ≤ √(b : ℝ) := Real.sqrt_le_sqrt hlt
  have hsub : ((b : ℝ) - ((b - 1 : ℕ) : ℝ)) = 1 := by
    have : (b - 1) + 1 = b := by omega
    have hcast : (((b - 1 : ℕ) : ℝ) + 1) = (b : ℝ) := by exact_mod_cast this
    linarith
  have hdiff : √(b : ℝ) - √((b - 1 : ℕ) : ℝ) =
      1 / (√(b : ℝ) + √((b - 1 : ℕ) : ℝ)) := by
    have hpos : 0 < √(b : ℝ) + √((b - 1 : ℕ) : ℝ) := by positivity
    rw [eq_div_iff hpos.ne']
    have : (√(b : ℝ) - √((b - 1 : ℕ) : ℝ)) * (√(b : ℝ) + √((b - 1 : ℕ) : ℝ)) =
        √(b : ℝ) ^ 2 - √((b - 1 : ℕ) : ℝ) ^ 2 := by ring
    rw [this, Real.sq_sqrt hb0.le, Real.sq_sqrt hb1.le, hsub]
  have hrhs : 2 * (1 / √((b - 1 : ℕ) : ℝ) - 1 / √(b : ℝ)) =
      2 / (√((b - 1 : ℕ) : ℝ) * √(b : ℝ) * (√(b : ℝ) + √((b - 1 : ℕ) : ℝ))) := by
    have hpos : 0 < √(b : ℝ) + √((b - 1 : ℕ) : ℝ) := by positivity
    rw [div_sub_div _ _ hs1.ne' hs0.ne', one_mul, mul_one, hdiff]
    field_simp
  rw [hrhs]
  have hden_le : √((b - 1 : ℕ) : ℝ) * √(b : ℝ) * (√(b : ℝ) + √((b - 1 : ℕ) : ℝ)) ≤
      2 * ((b : ℝ) * √(b : ℝ)) := by
    have h1 : √((b - 1 : ℕ) : ℝ) * √(b : ℝ) ≤ (b : ℝ) := by
      calc √((b - 1 : ℕ) : ℝ) * √(b : ℝ) ≤ √(b : ℝ) * √(b : ℝ) := by gcongr
        _ = (b : ℝ) := Real.mul_self_sqrt hb0.le
    have h2 : √(b : ℝ) + √((b - 1 : ℕ) : ℝ) ≤ 2 * √(b : ℝ) := by linarith
    calc √((b - 1 : ℕ) : ℝ) * √(b : ℝ) * (√(b : ℝ) + √((b - 1 : ℕ) : ℝ))
        ≤ (b : ℝ) * (2 * √(b : ℝ)) := by
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * ((b : ℝ) * √(b : ℝ)) := by ring
  have hden_pos : 0 < √((b - 1 : ℕ) : ℝ) * √(b : ℝ) * (√(b : ℝ) + √((b - 1 : ℕ) : ℝ)) := by
    positivity
  have hmul : 1 / ((b : ℝ) * √(b : ℝ)) = 2 / (2 * ((b : ℝ) * √(b : ℝ))) := by
    field_simp
  rw [hmul]
  exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le

/-- Elementary upper bound `∑_{b=1}^B 1 / (b * √b) ≤ 3` by telescoping. -/
theorem sum_inv_mul_sqrt_le_three (B : ℕ) :
    ∑ b ∈ Finset.Icc 1 B, 1 / ((b : ℝ) * √(b : ℝ)) ≤ 3 := by
  by_cases hB : B = 0
  · subst hB; simp
  have h1 : 1 ≤ B := Nat.pos_of_ne_zero hB
  have hsub : ∀ k : ℕ, 1 ≤ k →
      ∑ b ∈ Finset.Icc 1 k, 1 / ((b : ℝ) * √(b : ℝ)) ≤ 3 - 2 / √(k : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih' =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep := inv_mul_sqrt_le_telescoping (b := m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      have hring : 2 * (1 / √(m : ℝ) - 1 / √((m + 1 : ℕ) : ℝ)) =
          2 / √(m : ℝ) - 2 / √((m + 1 : ℕ) : ℝ) := by ring
      linarith
  have hbound := hsub B h1
  have hpos : 0 ≤ 2 / √(B : ℝ) := by positivity
  linarith

end ElementaryTelescoping

section PowerfulNumbers

/-- A positive natural number is powerful (squarefull) if every prime dividing it
divides it to at least the second power. -/
def IsPowerful (m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → p ^ 2 ∣ m

/-- Every powerful positive integer admits a decomposition `m = a^2 * b^3` with
`a ≥ 1` and `b ≥ 1`. -/
theorem powerful_decomp {m : ℕ} (hm : IsPowerful m) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ m = a ^ 2 * b ^ 3 := by
  let S := m.primeFactors.filter (fun p => Odd (m.factorization p))
  have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  let b := ∏ p ∈ S, p
  have hb_pos : 1 ≤ b := by
    have : 0 < b := Finset.prod_pos fun p hp => (hS_prime p hp).pos
    omega
  have hb3_dvd : b ^ 3 ∣ m := by
    rw [← Finset.prod_pow]
    refine prod_pow_dvd_of_primes hS_prime fun p hp => ?_
    have hpm : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpm
    have hodd : Odd (m.factorization p) := (Finset.mem_filter.mp hp).2
    have hp2 : p ^ 2 ∣ m := hm.2 p hprime (Nat.dvd_of_mem_primeFactors hpm)
    have hge2 : 2 ≤ m.factorization p := by
      rw [hprime.pow_dvd_iff_le_factorization hm.1.ne'] at hp2
      exact hp2
    have hge3 : 3 ≤ m.factorization p := by
      rcases hodd with ⟨k, hk⟩
      omega
    exact (hprime.pow_dvd_iff_le_factorization hm.1.ne').mpr hge3
  obtain ⟨r, hr⟩ := hb3_dvd
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · rw [mul_zero] at hr
      exact absurd hr hm.1.ne'
    · exact hpos
  have heven : ∀ p : ℕ, Even (r.factorization p) := by
    intro p
    by_cases hp : Nat.Prime p
    · have hfac : m.factorization p = (b ^ 3).factorization p + r.factorization p := by
        rw [hr, Nat.factorization_mul (pow_pos hb_pos 3).ne' hr_pos.ne', Finsupp.add_apply]
      have hbfac : (b ^ 3).factorization p = 3 * b.factorization p := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hbp : b.factorization p = if p ∈ S then 1 else 0 :=
        factorization_prod_primes S hS_prime p
      by_cases hpS : p ∈ S
      · have hodd : Odd (m.factorization p) := (Finset.mem_filter.mp hpS).2
        rw [hbfac, hbp, ite_eq_left hpS] at hfac
        rcases hodd with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      · have hnotodd : ¬ Odd (m.factorization p) := by
          intro hodd
          have hpm : p ∈ m.primeFactors := by
            refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hm.1.ne'⟩
            have hnz : m.factorization p ≠ 0 := by
              rcases hodd with ⟨k, hk⟩; omega
            exact hp.dvd_iff_one_le_factorization hm.1.ne' |>.mpr (Nat.pos_of_ne_zero hnz)
          exact hpS (Finset.mem_filter.mpr ⟨hpm, hodd⟩)
        rw [hbfac, hbp, ite_eq_right hpS] at hfac
        have hev : Even (m.factorization p) := Nat.not_odd_iff_even.mp hnotodd
        rcases hev with ⟨k, hk⟩
        exact ⟨k, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_prime r hp]
      exact ⟨0, rfl⟩
  let a := ∏ p ∈ r.primeFactors, p ^ (r.factorization p / 2)
  have ha_pos : 1 ≤ a := by
    have : 0 < a := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    omega
  have ha2 : a ^ 2 = r := by
    unfold a
    rw [← Finset.prod_pow]
    have hprod : ∏ p ∈ r.primeFactors, (p ^ (r.factorization p / 2)) ^ 2 =
        ∏ p ∈ r.primeFactors, p ^ (r.factorization p) := by
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul]
      rcases heven p with ⟨k, hk⟩
      congr 1
      omega
    rw [hprod]
    exact (Nat.prod_factorization_eq_prod_primeFactors (fun p k => p ^ k)).symm.trans
      (Nat.prod_factorization_pow_eq_self hr_pos.ne')
  exact ⟨a, b, ha_pos, hb_pos, by rw [hr, ha2, mul_comm]⟩

/-- The finite set of powerful positive integers up to `N`. -/
def powerfulUpTo (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter IsPowerful

/-- The number of powerful integers up to `N` is at most `3 * √N`. -/
theorem card_powerfulUpTo_le (N : ℕ) :
    ((powerfulUpTo N).card : ℝ) ≤ 3 * √(N : ℝ) := by
  let S : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun ab => ab.1 ^ 2 * ab.2 ^ 3 ≤ N)
  have hsub : powerfulUpTo N ⊆ S.image (fun ab => ab.1 ^ 2 * ab.2 ^ 3) := by
    intro m hm
    rw [powerfulUpTo, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨a, b, ha, hb, rfl⟩ := powerful_decomp hm.2
    refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have haN : a ≤ N := by
      have h1 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
      have h2 : a ^ 2 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (pow_pos hb 3)
      omega
    have hbN : b ≤ N := by
      have h1 : b ≤ b ^ 3 := Nat.le_self_pow (by norm_num) b
      have h2 : b ^ 3 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_left _ (pow_pos ha 2)
      omega
    exact ⟨⟨⟨ha, haN⟩, ⟨hb, hbN⟩⟩, hm.1.2⟩
  have hcard1 : ((powerfulUpTo N).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hS : (S.card : ℝ) ≤
      ∑ b ∈ Finset.Icc 1 N, √(N : ℝ) / ((b : ℝ) * √(b : ℝ)) := by
    have hfib : S.card = ∑ b ∈ Finset.Icc 1 N,
        ((Finset.Icc 1 N).filter (fun a => a ^ 2 * b ^ 3 ≤ N)).card := by
      rw [show S = (Finset.Icc 1 N).biUnion (fun b =>
          ((Finset.Icc 1 N).filter (fun a => a ^ 2 * b ^ 3 ≤ N)).image (fun a => (a, b))) by
        ext ⟨a, b⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hle⟩
          exact ⟨b, hb, a, ⟨ha, hle⟩, rfl, rfl⟩
        · rintro ⟨b', hb', a', ⟨ha', hle⟩, rfl, rfl⟩
          exact ⟨⟨ha', hb'⟩, hle⟩]
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro b _
        exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨a₂, _, hEq⟩ := Finset.mem_image.mp hx2
        exact hne (Prod.mk.inj hEq).2.symm
    rw [hfib, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro b hb
    rw [Finset.mem_Icc] at hb
    let A := (Finset.Icc 1 N).filter (fun a => a ^ 2 * b ^ 3 ≤ N)
    by_cases hA : A.card = 0
    · change (A.card : ℝ) ≤ _
      rw [hA, Nat.cast_zero]; positivity
    · have hne : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hA)
      let amax := A.max' hne
      have hmem : amax ∈ A := Finset.max'_mem A hne
      have hcard_le : A.card ≤ amax := by
        have hsubA : A ⊆ Finset.Icc 1 amax := by
          intro a ha
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1,
            Finset.le_max' A a ha⟩
        have hc := Finset.card_le_card hsubA
        rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
        exact hc
      have hineq : amax ^ 2 * b ^ 3 ≤ N := (Finset.mem_filter.mp hmem).2
      have hineqR : ((amax : ℝ) * ((b : ℝ) * √(b : ℝ))) ^ 2 ≤ (N : ℝ) := by
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
        calc ((amax : ℝ) * ((b : ℝ) * √(b : ℝ))) ^ 2
            = (amax : ℝ) ^ 2 * ((b : ℝ) ^ 2 * (√(b : ℝ)) ^ 2) := by ring
          _ = (amax : ℝ) ^ 2 * ((b : ℝ) ^ 2 * (b : ℝ)) := by rw [Real.sq_sqrt hb0]
          _ = ((amax ^ 2 * b ^ 3 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (N : ℝ) := by exact_mod_cast hineq
      have hroot : (amax : ℝ) * ((b : ℝ) * √(b : ℝ)) ≤ √(N : ℝ) :=
        Real.le_sqrt_of_sq_le hineqR
      have hbpos : 0 < (b : ℝ) * √(b : ℝ) := by
        have : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        positivity
      have hdiv : (amax : ℝ) ≤ √(N : ℝ) / ((b : ℝ) * √(b : ℝ)) :=
        (le_div_iff₀ hbpos).mpr hroot
      exact (Nat.cast_le.mpr hcard_le).trans hdiv
  calc ((powerfulUpTo N).card : ℝ) ≤ (S.card : ℝ) := hcard1
    _ ≤ ∑ b ∈ Finset.Icc 1 N, √(N : ℝ) / ((b : ℝ) * √(b : ℝ)) := hS
    _ = √(N : ℝ) * ∑ b ∈ Finset.Icc 1 N, 1 / ((b : ℝ) * √(b : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ √(N : ℝ) * 3 := by
      exact mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three N) (Real.sqrt_nonneg _)
    _ = 3 * √(N : ℝ) := by ring

end PowerfulNumbers

section MultiplicativeF

/-- The multiplicative divisor factor `f(M) = ∏_{p ∣ M} (1 + 1 / √p)` of Proposition 7.6. -/
def fMult (M : ℕ) : ℝ :=
  ∏ p ∈ M.primeFactors, (1 + 1 / √(p : ℝ))

/-- `fMult M` is strictly positive for every `M : ℕ`. -/
theorem fMult_pos (M : ℕ) : 0 < fMult M :=
  Finset.prod_pos fun p _ => by positivity

/-- `fMult M` is at least `1`. -/
theorem one_le_fMult (M : ℕ) : 1 ≤ fMult M :=
  real_one_le_prod _ _ fun p _ => by
    have : 0 ≤ 1 / √(p : ℝ) := by positivity
    linarith

/-- Submultiplicativity `f(a * b) ≤ f(a) * f(b)` for positive `a, b`. -/
theorem fMult_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    fMult (a * b) ≤ fMult a * fMult b := by
  unfold fMult
  rw [Nat.primeFactors_mul ha hb]
  have h1 : ∀ p, 1 ≤ 1 + 1 / √(p : ℝ) := fun p => by
    have : 0 ≤ 1 / √(p : ℝ) := by positivity
    linarith
  have hunion :
      (∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 + 1 / √(p : ℝ))) *
        (∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 + 1 / √(p : ℝ))) =
      (∏ p ∈ a.primeFactors, (1 + 1 / √(p : ℝ))) *
        (∏ p ∈ b.primeFactors, (1 + 1 / √(p : ℝ))) :=
    Finset.prod_union_inter
  have hinter : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 + 1 / √(p : ℝ)) :=
    real_one_le_prod _ _ fun p _ => h1 p
  have hpos : 0 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 + 1 / √(p : ℝ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  nlinarith

/-- Submultiplicativity over a finite product of positive integers. -/
theorem fMult_finset_prod_le {ι : Type} (s : Finset ι) (g : ι → ℕ)
    (hg : ∀ i ∈ s, g i ≠ 0) :
    fMult (∏ i ∈ s, g i) ≤ ∏ i ∈ s, fMult (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [fMult]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hgi : g i ≠ 0 := hg i (Finset.mem_insert_self i s)
    have hgs : ∏ j ∈ s, g j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hg j (Finset.mem_insert_of_mem hj)
    calc fMult (g i * ∏ j ∈ s, g j)
        ≤ fMult (g i) * fMult (∏ j ∈ s, g j) := fMult_mul_le hgi hgs
      _ ≤ fMult (g i) * ∏ j ∈ s, fMult (g j) := by
        exact mul_le_mul_of_nonneg_left
          (ih fun j hj => hg j (Finset.mem_insert_of_mem hj)) (fMult_pos _).le

/-- Product of `1 / √p` over any finite set of natural numbers. -/
theorem prod_inv_sqrt (S : Finset ℕ) :
    ∏ p ∈ S, (1 / √(p : ℝ)) = 1 / √((∏ p ∈ S, p : ℕ) : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg p), ih]
    ring

/-- Expansion of `fMult M` over subsets of `M.primeFactors`. -/
theorem fMult_eq_sum_powerset (M : ℕ) :
    fMult M = ∑ S ∈ M.primeFactors.powerset, 1 / √((∏ p ∈ S, p : ℕ) : ℝ) := by
  unfold fMult
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro S _
  exact prod_inv_sqrt S

/-- Predicate: `n` has a prime factor `p` not dividing `M` with exact exponent `1`
(`p ∣ n` and `¬ p^2 ∣ n`). -/
def HasUnitPrimeOutside (M n : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ M ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n

/-- Key sieve step of Proposition 7.6: for any nonzero modulus `M`, the number of
integers `1 ≤ n ≤ H` having NO prime factor of exact exponent `1` outside `M`
is at most `3 * √H * f(M)`. -/
theorem card_noUnitPrimeOutside_le {M : ℕ} (hM : M ≠ 0) (H : ℕ) :
    (((Finset.Icc 1 H).filter (fun n => ¬ HasUnitPrimeOutside M n)).card : ℝ) ≤
      3 * √(H : ℝ) * fMult M := by
  let Bad := (Finset.Icc 1 H).filter (fun n => ¬ HasUnitPrimeOutside M n)
  let Fiber (S : Finset ℕ) : Finset ℕ :=
    (powerfulUpTo (H / (∏ p ∈ S, p))).image (fun m => (∏ p ∈ S, p) * m)
  have hsub : Bad ⊆ M.primeFactors.powerset.biUnion Fiber := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnH⟩, hno⟩
    let S := n.primeFactors.filter (fun p => n.factorization p = 1)
    have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hSsub : S ⊆ M.primeFactors := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp.1
      have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp.1
      have hnp2 : ¬ p ^ 2 ∣ n := by
        intro h2
        have := (hprime.pow_dvd_iff_le_factorization (by omega)).mp h2
        omega
      have hpM : p ∣ M := by
        by_contra hndvd
        exact hno ⟨p, hprime, hndvd, hpdvd, hnp2⟩
      exact Nat.mem_primeFactors.mpr ⟨hprime, hpM, hM⟩
    have hd_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS_prime p hp).pos
    have hd_dvd : (∏ p ∈ S, p) ∣ n := by
      have h1 := prod_pow_dvd_of_primes (S := S) (k := 1) (m := n) hS_prime fun p hp => by
        rw [pow_one]
        exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      simpa only [pow_one] using h1
    obtain ⟨m, hm⟩ := hd_dvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rw [mul_zero] at hm; omega
      · exact hpos
    have hm_pow : IsPowerful m := by
      refine ⟨hm_pos, fun p hprime hpm => ?_⟩
      have hpn : p ∣ n := hm ▸ dvd_mul_of_dvd_right hpm _
      have hp_fac_ge1 : 1 ≤ n.factorization p :=
        (hprime.dvd_iff_one_le_factorization (by omega)).mp hpn
      have hp_not_S : p ∉ S := by
        intro hpS
        have hp_fac_eq1 : n.factorization p = 1 := (Finset.mem_filter.mp hpS).2
        have hpd : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hpS
        have hp2 : p ^ 2 ∣ n := by
          rw [hm, sq]
          exact mul_dvd_mul hpd hpm
        have := (hprime.pow_dvd_iff_le_factorization (by omega)).mp hp2
        omega
      have hfac_ne1 : n.factorization p ≠ 1 := by
        intro h1
        exact hp_not_S (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hprime, hpn, by omega⟩, h1⟩)
      have hp_ndvd_d : ¬ p ∣ ∏ q ∈ S, q := by
        have haux : ∀ t : Finset ℕ, (∀ q ∈ t, Nat.Prime q) → p ∣ ∏ q ∈ t, q → p ∈ t := by
          intro t ht hdiv
          induction t using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty] at hdiv
            exact absurd (Nat.dvd_one.mp hdiv) hprime.ne_one
          | @insert q t hqt iht =>
            rw [Finset.prod_insert hqt] at hdiv
            rcases hprime.dvd_mul.mp hdiv with hpq | hpt
            · have hEq : p = q :=
                (Nat.prime_dvd_prime_iff_eq hprime (ht q (Finset.mem_insert_self q t))).mp hpq
              exact hEq ▸ Finset.mem_insert_self q t
            · exact Finset.mem_insert_of_mem
                (iht (fun r hr => ht r (Finset.mem_insert_of_mem hr)) hpt)
        exact fun hdiv => hp_not_S (haux S hS_prime hdiv)
      have hcop : Nat.Coprime (p ^ 2) (∏ q ∈ S, q) :=
        (hprime.coprime_iff_not_dvd.mpr hp_ndvd_d).pow_left 2
      have hp2n : p ^ 2 ∣ n :=
        (hprime.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      exact hcop.dvd_of_dvd_mul_left (hm ▸ hp2n)
    have hm_le : m ≤ H / (∏ p ∈ S, p) :=
      (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, ← hm]; exact hnH)
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powerset.mpr hSsub, ?_⟩
    refine Finset.mem_image.mpr ⟨m, ?_, hm.symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_pow⟩
  have h1 : (Bad.card : ℝ) ≤ ∑ S ∈ M.primeFactors.powerset, ((Fiber S).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (Bad.card : ℝ)
      ≤ ∑ S ∈ M.primeFactors.powerset, ((Fiber S).card : ℝ) := h1
    _ ≤ ∑ S ∈ M.primeFactors.powerset, 3 * √(H : ℝ) * (1 / √((∏ p ∈ S, p : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro S _
      have hcardF : ((Fiber S).card : ℝ) ≤ ((powerfulUpTo (H / ∏ p ∈ S, p)).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      have hle_pow := card_powerfulUpTo_le (H / ∏ p ∈ S, p)
      have hdiv_le : ((H / ∏ p ∈ S, p : ℕ) : ℝ) ≤ (H : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) :=
        Nat.cast_div_le
      have hsqrt_le : √((H / ∏ p ∈ S, p : ℕ) : ℝ) ≤
          √(H : ℝ) / √((∏ p ∈ S, p : ℕ) : ℝ) := by
        rw [← Real.sqrt_div (Nat.cast_nonneg H)]
        exact Real.sqrt_le_sqrt hdiv_le
      calc ((Fiber S).card : ℝ)
          ≤ ((powerfulUpTo (H / ∏ p ∈ S, p)).card : ℝ) := hcardF
        _ ≤ 3 * √((H / ∏ p ∈ S, p : ℕ) : ℝ) := hle_pow
        _ ≤ 3 * (√(H : ℝ) / √((∏ p ∈ S, p : ℕ) : ℝ)) := by gcongr
        _ = 3 * √(H : ℝ) * (1 / √((∏ p ∈ S, p : ℕ) : ℝ)) := by ring
    _ = 3 * √(H : ℝ) * ∑ S ∈ M.primeFactors.powerset, 1 / √((∏ p ∈ S, p : ℕ) : ℝ) := by
      rw [← Finset.mul_sum]
    _ = 3 * √(H : ℝ) * fMult M := by rw [← fMult_eq_sum_powerset]

/-- For every integer `p ≥ 1`, `(1 + 1 / √p)^3 - 1 ≤ 7 / √p`. -/
theorem cube_inc_le (p : ℕ) (hp : 1 ≤ p) :
    (1 + 1 / √(p : ℝ)) ^ 3 - 1 ≤ 7 / √(p : ℝ) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hs1 : (1 : ℝ) ≤ √(p : ℝ) := by
    simpa using Real.sqrt_le_sqrt hp1
  have hinv_le : 1 / √(p : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hs1
  have hinv_pos : 0 ≤ 1 / √(p : ℝ) := by positivity
  have hsq : (1 / √(p : ℝ)) ^ 2 ≤ 1 / √(p : ℝ) := by nlinarith
  have hcu : (1 / √(p : ℝ)) ^ 3 ≤ 1 / √(p : ℝ) := by nlinarith
  have hexp : (1 + 1 / √(p : ℝ)) ^ 3 - 1 =
      3 * (1 / √(p : ℝ)) + 3 * (1 / √(p : ℝ)) ^ 2 + (1 / √(p : ℝ)) ^ 3 := by ring
  rw [hexp]
  have : 7 / √(p : ℝ) = 7 * (1 / √(p : ℝ)) := by ring
  linarith

/-- Moment bound of Proposition 7.6: `∑_{n=1}^H f(n)^3 ≤ exp(21) * H`. -/
theorem sum_fMult_cube_le (H : ℕ) :
    ∑ n ∈ Finset.Icc 1 H, (fMult n) ^ 3 ≤ Real.exp 21 * (H : ℝ) := by
  let c : ℕ → ℝ := fun p => (1 + 1 / √(p : ℝ)) ^ 3 - 1
  have hc_nonneg : ∀ p, 0 ≤ c p := fun p => by
    have h1 : (1 : ℝ) ≤ 1 + 1 / √(p : ℝ) := by
      have : 0 ≤ 1 / √(p : ℝ) := by positivity
      linarith
    have : (1 : ℝ) ^ 3 ≤ (1 + 1 / √(p : ℝ)) ^ 3 := pow_le_pow_left₀ zero_le_one h1 3
    simp only [c]; linarith
  let P := (Finset.Icc 1 H).filter Nat.Prime
  have hfn : ∀ n ∈ Finset.Icc 1 H,
      (fMult n) ^ 3 = ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, c p := by
    intro n _
    unfold fMult
    rw [← Finset.prod_pow]
    have hrewrite : ∏ p ∈ n.primeFactors, (1 + 1 / √(p : ℝ)) ^ 3 =
        ∏ p ∈ n.primeFactors, (1 + c p) := by
      apply Finset.prod_congr rfl
      intro p _; simp only [c]; ring
    rw [hrewrite, Finset.prod_one_add]
  have hsum_swap :
      ∑ n ∈ Finset.Icc 1 H, (fMult n) ^ 3 ≤
        ∑ S ∈ P.powerset, (((Finset.Icc 1 H).filter (fun n => (∏ p ∈ S, p) ∣ n)).card : ℝ) *
          (∏ p ∈ S, c p) := by
    calc ∑ n ∈ Finset.Icc 1 H, (fMult n) ^ 3
        = ∑ n ∈ Finset.Icc 1 H, ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, c p :=
          Finset.sum_congr rfl hfn
      _ = ∑ n ∈ Finset.Icc 1 H,
            ∑ S ∈ P.powerset, if S ⊆ n.primeFactors then ∏ p ∈ S, c p else 0 := by
          apply Finset.sum_congr rfl
          intro n hn
          have hnP : n.primeFactors ⊆ P := by
            intro p hp
            rw [Finset.mem_filter, Finset.mem_Icc]
            have hprime := Nat.prime_of_mem_primeFactors hp
            have hdvd := Nat.dvd_of_mem_primeFactors hp
            have hnle := (Finset.mem_Icc.mp hn).2
            have hn1 := (Finset.mem_Icc.mp hn).1
            exact ⟨⟨hprime.one_le, (Nat.le_of_dvd (by omega) hdvd).trans hnle⟩, hprime⟩
          rw [← Finset.sum_filter]
          apply Finset.sum_congr
          · ext S
            simp only [Finset.mem_powerset, Finset.mem_filter]
            exact ⟨fun h => ⟨h.trans hnP, h⟩, fun h => h.2⟩
          · intro _ _; rfl
      _ = ∑ S ∈ P.powerset,
            ∑ n ∈ Finset.Icc 1 H, if S ⊆ n.primeFactors then ∏ p ∈ S, c p else 0 :=
          Finset.sum_comm
      _ ≤ ∑ S ∈ P.powerset,
            (((Finset.Icc 1 H).filter (fun n => (∏ p ∈ S, p) ∣ n)).card : ℝ) *
              (∏ p ∈ S, c p) := by
          apply Finset.sum_le_sum
          intro S hS
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ => hc_nonneg p)
          exact_mod_cast Finset.card_le_card fun n hn => by
            rw [Finset.mem_filter] at hn ⊢
            refine ⟨hn.1, ?_⟩
            have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp =>
              (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2
            have h1 := prod_pow_dvd_of_primes (S := S) (k := 1) (m := n) hS_prime fun p hp => by
              rw [pow_one]
              exact Nat.dvd_of_mem_primeFactors (hn.2 hp)
            simpa only [pow_one] using h1
  have hmult_count : ∀ S ∈ P.powerset,
      (((Finset.Icc 1 H).filter (fun n => (∏ p ∈ S, p) ∣ n)).card : ℝ) ≤
        (H : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
    intro S hS
    let d := ∏ p ∈ S, p
    have hd_pos : 0 < d := Finset.prod_pos fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2.pos
    have hsub : (Finset.Icc 1 H).filter (fun n => d ∣ n) ⊆
        (Finset.Icc 1 (H / d)).image (fun k => d * k) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨k, rfl⟩ := hn.2
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hn
        · exact hpos
      have hkH : k ≤ H / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hn.1.2)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkH⟩, rfl⟩
    have hcard : (((Finset.Icc 1 H).filter (fun n => d ∣ n)).card : ℝ) ≤ ((H / d : ℕ) : ℝ) := by
      have hc1 := (Finset.card_le_card hsub).trans Finset.card_image_le
      have hc2 : (Finset.Icc 1 (H / d)).card = H / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact_mod_cast hc1.trans_eq hc2
    exact hcard.trans Nat.cast_div_le
  have hprod_bound :
      ∏ p ∈ P, (1 + c p / (p : ℝ)) ≤ Real.exp 21 := by
    calc ∏ p ∈ P, (1 + c p / (p : ℝ))
        ≤ ∏ p ∈ P, Real.exp (c p / (p : ℝ)) := by
          apply real_prod_le_prod
          · intro p _
            have : 0 ≤ c p / (p : ℝ) := div_nonneg (hc_nonneg p) (Nat.cast_nonneg p)
            linarith
          · intro p _
            rw [add_comm]
            exact Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ P, c p / (p : ℝ)) := (Real.exp_sum P _).symm
      _ ≤ Real.exp 21 := by
          apply Real.exp_le_exp.mpr
          calc ∑ p ∈ P, c p / (p : ℝ)
              ≤ ∑ p ∈ P, 7 / ((p : ℝ) * √(p : ℝ)) := by
                apply Finset.sum_le_sum
                intro p hp
                have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
                have hc7 := cube_inc_le p hprime.one_le
                have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
                calc c p / (p : ℝ) ≤ (7 / √(p : ℝ)) / (p : ℝ) := by gcongr
                  _ = 7 / ((p : ℝ) * √(p : ℝ)) := by ring
            _ ≤ ∑ b ∈ Finset.Icc 1 H, 7 / ((b : ℝ) * √(b : ℝ)) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                intro b _ _; positivity
            _ = 7 * ∑ b ∈ Finset.Icc 1 H, 1 / ((b : ℝ) * √(b : ℝ)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro b _; ring
            _ ≤ 7 * 3 := by
                exact mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three H) (by norm_num)
            _ = 21 := by norm_num
  calc ∑ n ∈ Finset.Icc 1 H, (fMult n) ^ 3
      ≤ ∑ S ∈ P.powerset, (((Finset.Icc 1 H).filter (fun n => (∏ p ∈ S, p) ∣ n)).card : ℝ) *
          (∏ p ∈ S, c p) := hsum_swap
    _ ≤ ∑ S ∈ P.powerset, ((H : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) * (∏ p ∈ S, c p) := by
        apply Finset.sum_le_sum
        intro S hS
        exact mul_le_mul_of_nonneg_right (hmult_count S hS)
          (Finset.prod_nonneg fun p _ => hc_nonneg p)
    _ = (H : ℝ) * ∑ S ∈ P.powerset, ∏ p ∈ S, (c p / (p : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.prod_div_distrib, Nat.cast_prod]
        ring
    _ = (H : ℝ) * ∏ p ∈ P, (1 + c p / (p : ℝ)) := by rw [← Finset.prod_one_add]
    _ ≤ (H : ℝ) * Real.exp 21 := by
        exact mul_le_mul_of_nonneg_left hprod_bound (Nat.cast_nonneg H)
    _ = Real.exp 21 * (H : ℝ) := by ring

/-- Three-term AM-GM inequality `x * y * z ≤ (x^3 + y^3 + z^3) / 3` for `x, y, z ≥ 0`. -/
theorem am_gm_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  have h : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by positivity
  nlinarith

/-- Pair set `{(c, d) : 1 ≤ c < d ≤ H}` of positive ordered pairs. -/
def orderedPairs (H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun cd => cd.1 < cd.2)

/-- Key triple correlation bound of Proposition 7.6:
`∑_{1 ≤ c < d ≤ H} f(c) f(d) f(d - c) ≤ exp(21) * H^2`. -/
theorem sum_triple_fMult_le (H : ℕ) :
    ∑ cd ∈ orderedPairs H, fMult cd.1 * fMult cd.2 * fMult (cd.2 - cd.1) ≤
      Real.exp 21 * (H : ℝ) ^ 2 := by
  have h1 :
      ∑ cd ∈ orderedPairs H, fMult cd.1 * fMult cd.2 * fMult (cd.2 - cd.1) ≤
        ∑ cd ∈ orderedPairs H,
          ((fMult cd.1) ^ 3 + (fMult cd.2) ^ 3 + (fMult (cd.2 - cd.1)) ^ 3) / 3 := by
    apply Finset.sum_le_sum
    intro cd _
    exact am_gm_three (fMult_pos _).le (fMult_pos _).le (fMult_pos _).le
  have hsplit :
      ∑ cd ∈ orderedPairs H,
          ((fMult cd.1) ^ 3 + (fMult cd.2) ^ 3 + (fMult (cd.2 - cd.1)) ^ 3) / 3 =
        ((∑ cd ∈ orderedPairs H, (fMult cd.1) ^ 3) +
         (∑ cd ∈ orderedPairs H, (fMult cd.2) ^ 3) +
         (∑ cd ∈ orderedPairs H, (fMult (cd.2 - cd.1)) ^ 3)) / 3 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum_c : ∑ cd ∈ orderedPairs H, (fMult cd.1) ^ 3 ≤ Real.exp 21 * (H : ℝ) ^ 2 := by
    calc ∑ cd ∈ orderedPairs H, (fMult cd.1) ^ 3
        ≤ ∑ cd ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), (fMult cd.1) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => pow_nonneg (fMult_pos _).le 3
      _ = ∑ c ∈ Finset.Icc 1 H, ∑ _d ∈ Finset.Icc 1 H, (fMult c) ^ 3 := Finset.sum_product ..
      _ = (H : ℝ) * ∑ c ∈ Finset.Icc 1 H, (fMult c) ^ 3 := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            ← Finset.mul_sum]
      _ ≤ (H : ℝ) * (Real.exp 21 * (H : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (sum_fMult_cube_le H) (Nat.cast_nonneg H)
      _ = Real.exp 21 * (H : ℝ) ^ 2 := by ring
  have hsum_d : ∑ cd ∈ orderedPairs H, (fMult cd.2) ^ 3 ≤ Real.exp 21 * (H : ℝ) ^ 2 := by
    calc ∑ cd ∈ orderedPairs H, (fMult cd.2) ^ 3
        ≤ ∑ cd ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), (fMult cd.2) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => pow_nonneg (fMult_pos _).le 3
      _ = ∑ _c ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H, (fMult d) ^ 3 := Finset.sum_product ..
      _ = (H : ℝ) * ∑ d ∈ Finset.Icc 1 H, (fMult d) ^ 3 := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (Real.exp 21 * (H : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (sum_fMult_cube_le H) (Nat.cast_nonneg H)
      _ = Real.exp 21 * (H : ℝ) ^ 2 := by ring
  have hsum_diff :
      ∑ cd ∈ orderedPairs H, (fMult (cd.2 - cd.1)) ^ 3 ≤ Real.exp 21 * (H : ℝ) ^ 2 := by
    let emb : ℕ × ℕ → ℕ × ℕ := fun cd => (cd.1, cd.2 - cd.1)
    have hinj : Set.InjOn emb (orderedPairs H) := by
      intro x hx y hy hxy
      have hxlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
      have hylt : y.1 < y.2 := (Finset.mem_filter.mp hy).2
      have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
      have h2 : x.2 - x.1 = y.2 - y.1 := (Prod.mk.inj hxy).2
      exact Prod.ext h1 (by omega)
    have himg : (orderedPairs H).image emb ⊆ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H) := by
      intro p hp
      obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp hp
      rw [orderedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_Icc] at hcd
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only [emb]
      exact ⟨hcd.1.1, ⟨by omega, by omega⟩⟩
    calc ∑ cd ∈ orderedPairs H, (fMult (cd.2 - cd.1)) ^ 3
        = ∑ p ∈ (orderedPairs H).image emb, (fMult p.2) ^ 3 := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ p ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), (fMult p.2) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg himg
            fun _ _ _ => pow_nonneg (fMult_pos _).le 3
      _ = ∑ _c ∈ Finset.Icc 1 H, ∑ k ∈ Finset.Icc 1 H, (fMult k) ^ 3 := Finset.sum_product ..
      _ = (H : ℝ) * ∑ k ∈ Finset.Icc 1 H, (fMult k) ^ 3 := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (Real.exp 21 * (H : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (sum_fMult_cube_le H) (Nat.cast_nonneg H)
      _ = Real.exp 21 * (H : ℝ) ^ 2 := by ring
  linarith

end MultiplicativeF

section Proposition76

/-- Reduced rational fractions `c / d` with `1 ≤ c < d ≤ H` and `gcd(c, d) = 1`. -/
def reducedPairs (H : ℕ) : Finset (ℕ × ℕ) :=
  (orderedPairs H).filter (fun cd => Nat.Coprime cd.1 cd.2)

/-- Product of all primes `≤ 2 * q`, forcing any prime not dividing it to satisfy `ℓ > 2 * q`. -/
def smallPrimeProd (q : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 (2 * q)).filter Nat.Prime, p

/-- `smallPrimeProd q` is strictly positive. -/
theorem smallPrimeProd_pos (q : ℕ) : 0 < smallPrimeProd q :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

/-- Prefix bad modulus `M_i(tup)` for the `i`-th numerator `c_i` in Proposition 7.6:
all primes `≤ 2 q_i`, all earlier levels `q_j` (`j < i`), and all earlier
`c_j d_j (d_j - c_j)` (`j < i`). -/
def prefixModulus {h : ℕ} (q : Fin h → ℕ) (tup : Fin h → ℕ × ℕ) (i : Fin h) : ℕ :=
  smallPrimeProd (q i) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin h => j < i), q j) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin h => j < i),
      (tup j).1 * (tup j).2 * ((tup j).2 - (tup j).1))

/-- The two-prime sufficient condition of Corollary 7.5 for a tuple of reduced pairs
`tup : Fin h → ℕ × ℕ` at index `i : Fin h`:
1. `d_i - c_i` has a prime factor `r_i ∤ q_i` of exact exponent `1`,
2. `c_i` has a prime factor `ℓ_i ∤ prefixModulus q tup i` of exact exponent `1`. -/
def PassesAt {h : ℕ} (q : Fin h → ℕ) (tup : Fin h → ℕ × ℕ) (i : Fin h) : Prop :=
  HasUnitPrimeOutside (q i) ((tup i).2 - (tup i).1) ∧
    HasUnitPrimeOutside (prefixModulus q tup i) (tup i).1

/-- Full Corollary 7.5 sufficient test for the entire ordered `h`-tuple. -/
def PassesCor75 {h : ℕ} (q : Fin h → ℕ) (tup : Fin h → ℕ × ℕ) : Prop :=
  ∀ i : Fin h, PassesAt q tup i

/-- All ordered `h`-tuples of reduced fractions `c_i / d_i` with `1 ≤ c_i < d_i ≤ H`. -/
def allTuples (H h : ℕ) : Finset (Fin h → ℕ × ℕ) :=
  Fintype.piFinset (fun _ : Fin h => reducedPairs H)

/-- Every reduced pair `(c, d)` has `c * d * (d - c) ≠ 0`. -/
theorem triple_ne_zero_of_mem_reduced {H : ℕ} {cd : ℕ × ℕ} (h : cd ∈ reducedPairs H) :
    cd.1 * cd.2 * (cd.2 - cd.1) ≠ 0 := by
  rw [reducedPairs, orderedPairs, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc] at h
  have h1 : 0 < cd.1 := by omega
  have h2 : 0 < cd.2 := by omega
  have h3 : 0 < cd.2 - cd.1 := by omega
  positivity

/-- Cardinality of `reducedPairs H` is at most `H^2`. -/
theorem card_reducedPairs_le (H : ℕ) : ((reducedPairs H).card : ℝ) ≤ (H : ℝ) ^ 2 := by
  have hsub : reducedPairs H ⊆ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H) :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hle : (reducedPairs H).card ≤ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).card :=
    Finset.card_le_card hsub
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hle
  have hleR : ((reducedPairs H).card : ℝ) ≤ ((H * H : ℕ) : ℝ) := Nat.cast_le.mpr hle
  push_cast at hleR
  linarith [sq (H : ℝ)]

/-- Number of reduced pairs `(c, d) ∈ reducedPairs H` whose numerator `c` has no
unit prime outside a nonzero modulus `M` is at most `3 * H * √H * f(M)`. -/
theorem card_bad_num_le {M : ℕ} (hM : M ≠ 0) (H : ℕ) :
    (((reducedPairs H).filter (fun cd => ¬ HasUnitPrimeOutside M cd.1)).card : ℝ) ≤
      3 * (H : ℝ) * √(H : ℝ) * fMult M := by
  let BadC := (Finset.Icc 1 H).filter (fun c => ¬ HasUnitPrimeOutside M c)
  have hsub : (reducedPairs H).filter (fun cd => ¬ HasUnitPrimeOutside M cd.1) ⊆
      BadC ×ˢ (Finset.Icc 1 H) := by
    intro cd hcd
    rw [Finset.mem_filter, reducedPairs, orderedPairs, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_product] at hcd
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hcd.1.1.1.1, hcd.2⟩, hcd.1.1.1.2⟩
  have hcard : (((reducedPairs H).filter (fun cd => ¬ HasUnitPrimeOutside M cd.1)).card : ℝ) ≤
      (BadC.card : ℝ) * (H : ℝ) := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact_mod_cast hle
  calc (((reducedPairs H).filter (fun cd => ¬ HasUnitPrimeOutside M cd.1)).card : ℝ)
      ≤ (BadC.card : ℝ) * (H : ℝ) := hcard
    _ ≤ (3 * √(H : ℝ) * fMult M) * (H : ℝ) := by
        exact mul_le_mul_of_nonneg_right (card_noUnitPrimeOutside_le hM H) (Nat.cast_nonneg H)
    _ = 3 * (H : ℝ) * √(H : ℝ) * fMult M := by ring

/-- Number of reduced pairs `(c, d) ∈ reducedPairs H` whose difference `d - c` has no
unit prime outside a nonzero modulus `M` is at most `3 * H * √H * f(M)`. -/
theorem card_bad_diff_le {M : ℕ} (hM : M ≠ 0) (H : ℕ) :
    (((reducedPairs H).filter (fun cd => ¬ HasUnitPrimeOutside M (cd.2 - cd.1))).card : ℝ) ≤
      3 * (H : ℝ) * √(H : ℝ) * fMult M := by
  let BadK := (Finset.Icc 1 H).filter (fun k => ¬ HasUnitPrimeOutside M k)
  let emb : ℕ × ℕ → ℕ × ℕ := fun cd => (cd.2 - cd.1, cd.1)
  have hinj : Set.InjOn emb ((reducedPairs H).filter (fun cd => ¬ HasUnitPrimeOutside M (cd.2 - cd.1))) := by
    intro x hx y hy hxy
    have hxlt : x.1 < x.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2
    have hylt : y.1 < y.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).2
    have h1 : x.2 - x.1 = y.2 - y.1 := (Prod.mk.inj hxy).1
    have h2 : x.1 = y.1 := (Prod.mk.inj hxy).2
    exact Prod.ext h2 (by omega)
  have hsub : ((reducedPairs H).filter (fun cd => ¬ HasUnitPrimeOutside M (cd.2 - cd.1))).image emb ⊆
      BadK ×ˢ (Finset.Icc 1 H) := by
    intro p hp
    obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_filter, reducedPairs, orderedPairs, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hcd
    dsimp only [emb]
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hcd.2⟩,
      Finset.mem_Icc.mpr hcd.1.1.1.1⟩
    · omega
    · omega
  have hcard :
      (((reducedPairs H).filter (fun cd => ¬ HasUnitPrimeOutside M (cd.2 - cd.1))).card : ℝ) ≤
        (BadK.card : ℝ) * (H : ℝ) := by
    have hle := (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact_mod_cast hle
  calc (((reducedPairs H).filter (fun cd => ¬ HasUnitPrimeOutside M (cd.2 - cd.1))).card : ℝ)
      ≤ (BadK.card : ℝ) * (H : ℝ) := hcard
    _ ≤ (3 * √(H : ℝ) * fMult M) * (H : ℝ) := by
        exact mul_le_mul_of_nonneg_right (card_noUnitPrimeOutside_le hM H) (Nat.cast_nonneg H)
    _ = 3 * (H : ℝ) * √(H : ℝ) * fMult M := by ring

/-- Fixed-index level constant for the `i`-th coordinate in Proposition 7.6. -/
def levelConst {h : ℕ} (q : Fin h → ℕ) (i : Fin h) : ℝ :=
  3 * (fMult (q i) +
    fMult (smallPrimeProd (q i)) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin h => j < i), fMult (q j)) *
      (Real.exp 21) ^ i.val)

/-- Count of reduced tuples failing at coordinate `i` is bounded by
`levelConst q i * H^{2h - 1} * √H`. -/
theorem card_fail_at_le {h : ℕ} (q : Fin h → ℕ) (hq : ∀ j, 1 ≤ q j) (H : ℕ) (i : Fin h) :
    (((allTuples H h).filter (fun tup => ¬ PassesAt q tup i)).card : ℝ) ≤
      levelConst q i * (H : ℝ) ^ (2 * h - 1) * √(H : ℝ) := by
  by_cases hH : H = 0
  · subst hH
    have hempty : reducedPairs 0 = ∅ := by
      ext ⟨c, d⟩
      simp [reducedPairs, orderedPairs]
    have htup : allTuples 0 h = ∅ := by
      ext tup
      simp only [allTuples, Fintype.mem_piFinset, Finset.notMem_empty, iff_false, not_forall]
      exact ⟨i, by simp [hempty]⟩
    rw [htup, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    have hlc : 0 ≤ levelConst q i := by
      unfold levelConst
      have : 0 ≤ fMult (q i) := (fMult_pos _).le
      have : 0 ≤ fMult (smallPrimeProd (q i)) := (fMult_pos _).le
      have : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin h => j < i), fMult (q j) :=
        Finset.prod_nonneg fun _ _ => (fMult_pos _).le
      positivity
    positivity
  let Pre := Finset.univ.filter (fun j : Fin h => j < i)
  let Rest := Finset.univ.erase i
  let restTuples : Finset (Rest → ℕ × ℕ) :=
    Fintype.piFinset (fun _ : Rest => reducedPairs H)
  let reassemble (rest : Rest → ℕ × ℕ) (x : ℕ × ℕ) : Fin h → ℕ × ℕ :=
    fun j => if hj : j = i then x else rest ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
  have hprefix_eq : ∀ (rest : Rest → ℕ × ℕ) (x y : ℕ × ℕ),
      prefixModulus q (reassemble rest x) i = prefixModulus q (reassemble rest y) i := by
    intro rest x y
    unfold prefixModulus
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ i := ne_of_lt (Finset.mem_filter.mp hj).2
    simp only [reassemble, dite_eq_right hne]
  let badAt (rest : Rest → ℕ × ℕ) : Finset (ℕ × ℕ) :=
    (reducedPairs H).filter (fun x => ¬ PassesAt q (reassemble rest x) i)
  have hbij :
      ((allTuples H h).filter (fun tup => ¬ PassesAt q tup i)).card =
        ∑ rest ∈ restTuples, (badAt rest).card := by
    have heq :
        (allTuples H h).filter (fun tup => ¬ PassesAt q tup i) =
          restTuples.biUnion (fun rest => (badAt rest).image (reassemble rest)) := by
      ext tup
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, allTuples,
        restTuples, Fintype.mem_piFinset, badAt]
      constructor
      · rintro ⟨htup, hfail⟩
        refine ⟨fun j => tup j.val, fun j => htup j.val, tup i, ⟨htup i, ?_⟩, ?_⟩
        · convert hfail using 2
          funext j
          by_cases hj : j = i <;> simp [reassemble, hj]
        · funext j
          by_cases hj : j = i <;> simp [reassemble, hj]
      · rintro ⟨rest, hrest, x, ⟨hx, hfail⟩, rfl⟩
        refine ⟨fun j => ?_, hfail⟩
        by_cases hj : j = i
        · simp [reassemble, hj, hx]
        · simp [reassemble, hj, hrest ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩]
    rw [heq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro rest _
      exact Finset.card_image_of_injective _ (fun x y hxy => by
        have := congrFun hxy i
        simpa [reassemble] using this)
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro tup ht1 ht2
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp ht1
      obtain ⟨x₂, _, hEq⟩ := Finset.mem_image.mp ht2
      apply hne
      funext j
      have hj : j.val ≠ i := (Finset.mem_erase.mp j.property).1
      have h := congrFun hEq j.val
      simpa [reassemble, hj] using h.symm
  let prefixFactor (rest : Rest → ℕ × ℕ) : ℝ :=
    ∏ j : Rest,
      if j.val < i then
        fMult ((rest j).1 * (rest j).2 * ((rest j).2 - (rest j).1))
      else 1
  have hfibre_le : ∀ rest ∈ restTuples,
      ((badAt rest).card : ℝ) ≤
        3 * (H : ℝ) * √(H : ℝ) *
          (fMult (q i) +
            fMult (smallPrimeProd (q i)) *
              (∏ j ∈ Pre, fMult (q j)) * prefixFactor rest) := by
    intro rest hrest
    let M0 := prefixModulus q (reassemble rest (1, 2)) i
    have hsp : smallPrimeProd (q i) ≠ 0 := (smallPrimeProd_pos _).ne'
    have hqp : ∏ j ∈ Pre, q j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => Nat.ne_of_gt (hq j)
    have htp : ∏ j ∈ Pre, ((reassemble rest (1, 2) j).1 * (reassemble rest (1, 2) j).2 *
        ((reassemble rest (1, 2) j).2 - (reassemble rest (1, 2) j).1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hne : j ≠ i := ne_of_lt (Finset.mem_filter.mp hj).2
      simp only [reassemble, dite_eq_right hne]
      exact triple_ne_zero_of_mem_reduced
        (Fintype.mem_piFinset.mp hrest ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩⟩)
    have hM0_ne : M0 ≠ 0 := mul_ne_zero (mul_ne_zero hsp hqp) htp
    have hqi_ne : q i ≠ 0 := Nat.ne_of_gt (hq i)
    have hsub_bad : badAt rest ⊆
        ((reducedPairs H).filter (fun x => ¬ HasUnitPrimeOutside (q i) (x.2 - x.1))) ∪
        ((reducedPairs H).filter (fun x => ¬ HasUnitPrimeOutside M0 x.1)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have hM : prefixModulus q (reassemble rest x) i = M0 := hprefix_eq rest x (1, 2)
      unfold PassesAt at hx
      simp only [reassemble, dite_eq_left rfl, hM] at hx
      by_cases h1 : HasUnitPrimeOutside (q i) (x.2 - x.1)
      · exact Or.inr ⟨hx.1, fun h2 => hx.2 ⟨h1, h2⟩⟩
      · exact Or.inl ⟨hx.1, h1⟩
    have hcard_union : ((badAt rest).card : ℝ) ≤
        (((reducedPairs H).filter (fun x => ¬ HasUnitPrimeOutside (q i) (x.2 - x.1))).card : ℝ) +
        (((reducedPairs H).filter (fun x => ¬ HasUnitPrimeOutside M0 x.1)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_bad).trans (Finset.card_union_le _ _)
    have hM0_le : fMult M0 ≤
        fMult (smallPrimeProd (q i)) * (∏ j ∈ Pre, fMult (q j)) * prefixFactor rest := by
      unfold M0 prefixModulus
      have h1 := fMult_mul_le (mul_ne_zero hsp hqp) htp
      have h2 := fMult_mul_le hsp hqp
      have h3 := fMult_finset_prod_le Pre q (fun j _ => Nat.ne_of_gt (hq j))
      have h4 := fMult_finset_prod_le Pre
        (fun j => (reassemble rest (1, 2) j).1 * (reassemble rest (1, 2) j).2 *
          ((reassemble rest (1, 2) j).2 - (reassemble rest (1, 2) j).1))
        (fun j hj => by
          have hne : j ≠ i := ne_of_lt (Finset.mem_filter.mp hj).2
          simp only [reassemble, dite_eq_right hne]
          exact triple_ne_zero_of_mem_reduced
            (Fintype.mem_piFinset.mp hrest ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩⟩))
      have hpref_eq :
          (∏ j ∈ Pre, fMult ((reassemble rest (1, 2) j).1 * (reassemble rest (1, 2) j).2 *
            ((reassemble rest (1, 2) j).2 - (reassemble rest (1, 2) j).1))) =
          prefixFactor rest := by
        unfold prefixFactor
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_bij (fun j hj => ⟨j, Finset.mem_erase.mpr
          ⟨ne_of_lt (Finset.mem_filter.mp hj).2, Finset.mem_univ j⟩⟩) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
        · intro j hj
          exact ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
            Subtype.ext rfl⟩
        · intro j hj
          have hne : j ≠ i := ne_of_lt (Finset.mem_filter.mp hj).2
          simp only [reassemble, dite_eq_right hne]
      rw [hpref_eq] at h4
      have hnonneg1 : 0 ≤ fMult (smallPrimeProd (q i)) := (fMult_pos _).le
      have hnonneg2 : 0 ≤ ∏ j ∈ Pre, fMult (q j) := Finset.prod_nonneg fun _ _ => (fMult_pos _).le
      have hnonneg3 : 0 ≤ fMult (∏ j ∈ Pre, (reassemble rest (1, 2) j).1 *
          (reassemble rest (1, 2) j).2 *
          ((reassemble rest (1, 2) j).2 - (reassemble rest (1, 2) j).1)) := (fMult_pos _).le
      have hnonneg12 : 0 ≤ fMult (smallPrimeProd (q i)) * fMult (∏ j ∈ Pre, q j) :=
        mul_nonneg hnonneg1 (fMult_pos _).le
      have hp0 : 0 ≤ prefixFactor rest := Finset.prod_nonneg fun j _ => by
        split_ifs <;> [exact (fMult_pos _).le; exact zero_le_one]
      calc fMult (smallPrimeProd (q i) * (∏ j ∈ Pre, q j) *
              ∏ j ∈ Pre, (reassemble rest (1, 2) j).1 * (reassemble rest (1, 2) j).2 *
                ((reassemble rest (1, 2) j).2 - (reassemble rest (1, 2) j).1))
          ≤ fMult (smallPrimeProd (q i) * ∏ j ∈ Pre, q j) *
              fMult (∏ j ∈ Pre, (reassemble rest (1, 2) j).1 * (reassemble rest (1, 2) j).2 *
                ((reassemble rest (1, 2) j).2 - (reassemble rest (1, 2) j).1)) := h1
        _ ≤ (fMult (smallPrimeProd (q i)) * fMult (∏ j ∈ Pre, q j)) *
              prefixFactor rest := mul_le_mul h2 h4 hnonneg3 hnonneg12
        _ ≤ (fMult (smallPrimeProd (q i)) * ∏ j ∈ Pre, fMult (q j)) *
              prefixFactor rest := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h3 hnonneg1) hp0
    have hb1 := card_bad_diff_le hqi_ne H
    have hb2 := card_bad_num_le hM0_ne H
    calc ((badAt rest).card : ℝ)
        ≤ 3 * (H : ℝ) * √(H : ℝ) * fMult (q i) +
            3 * (H : ℝ) * √(H : ℝ) * fMult M0 := by linarith
      _ = 3 * (H : ℝ) * √(H : ℝ) * (fMult (q i) + fMult M0) := by ring
      _ ≤ 3 * (H : ℝ) * √(H : ℝ) *
            (fMult (q i) +
              fMult (smallPrimeProd (q i)) * (∏ j ∈ Pre, fMult (q j)) * prefixFactor rest) := by
          gcongr
  have hsum_const : (restTuples.card : ℝ) ≤ (H : ℝ) ^ (2 * (h - 1)) := by
    have hc : restTuples.card = (reducedPairs H).card ^ Fintype.card Rest := by
      simp [restTuples, Fintype.card_piFinset]
    have hcardR : Fintype.card Rest = h - 1 := by
      simp [Rest]
    rw [hc, hcardR, Nat.cast_pow]
    calc ((reducedPairs H).card : ℝ) ^ (h - 1)
        ≤ ((H : ℝ) ^ 2) ^ (h - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_reducedPairs_le H) _
      _ = (H : ℝ) ^ (2 * (h - 1)) := by rw [← pow_mul]
  have hsum_pref :
      ∑ rest ∈ restTuples, prefixFactor rest ≤
        (Real.exp 21) ^ i.val * (H : ℝ) ^ (2 * (h - 1)) := by
    have hfac :
        ∑ rest ∈ restTuples, prefixFactor rest =
          ∏ j : Rest, ∑ x ∈ reducedPairs H,
            (if j.val < i then fMult (x.1 * x.2 * (x.2 - x.1)) else 1) := by
      unfold restTuples prefixFactor
      convert sum_piFinset_prod (fun _ : Rest => reducedPairs H)
        (fun j x => if j.val < i then fMult (x.1 * x.2 * (x.2 - x.1)) else 1)
    rw [hfac]
    have hterm : ∀ j : Rest,
        ∑ x ∈ reducedPairs H, (if j.val < i then fMult (x.1 * x.2 * (x.2 - x.1)) else 1) ≤
          (if j.val < i then Real.exp 21 else 1) * (H : ℝ) ^ 2 := by
      intro j
      by_cases hj : j.val < i
      · simp only [ite_eq_left hj]
        calc ∑ x ∈ reducedPairs H, fMult (x.1 * x.2 * (x.2 - x.1))
            ≤ ∑ x ∈ reducedPairs H, fMult x.1 * fMult x.2 * fMult (x.2 - x.1) := by
              apply Finset.sum_le_sum
              intro x hx
              have hne := triple_ne_zero_of_mem_reduced hx
              have h1 : x.1 ≠ 0 := fun h0 => hne (by simp [h0])
              have h2 : x.2 ≠ 0 := fun h0 => hne (by simp [h0])
              have h3 : x.2 - x.1 ≠ 0 := fun h0 => hne (by simp [h0])
              exact (fMult_mul_le (mul_ne_zero h1 h2) h3).trans
                (mul_le_mul_of_nonneg_right (fMult_mul_le h1 h2) (fMult_pos _).le)
          _ ≤ ∑ x ∈ orderedPairs H, fMult x.1 * fMult x.2 * fMult (x.2 - x.1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => mul_nonneg (mul_nonneg (fMult_pos _).le (fMult_pos _).le) (fMult_pos _).le
          _ ≤ Real.exp 21 * (H : ℝ) ^ 2 := sum_triple_fMult_le H
      · simp only [ite_eq_right hj, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact card_reducedPairs_le H
    have hprod_le :
        ∏ j : Rest, ∑ x ∈ reducedPairs H,
            (if j.val < i then fMult (x.1 * x.2 * (x.2 - x.1)) else 1) ≤
          ∏ j : Rest, ((if j.val < i then Real.exp 21 else 1) * (H : ℝ) ^ 2) := by
      apply real_prod_le_prod
      · intro j _
        apply Finset.sum_nonneg
        intro x _; split_ifs <;> [exact (fMult_pos _).le; exact zero_le_one]
      · intro j _; exact hterm j
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hprod_le
    have hcardR : Fintype.card Rest = h - 1 := by simp [Rest]
    have hcount_lt : (Finset.univ.filter (fun j : Rest => j.val < i)).card = i.val := by
      have hbij2 : Finset.univ.filter (fun j : Rest => j.val < i) =
          (Finset.range i.val).attach.image (fun k =>
            ⟨⟨k.val, lt_trans (Finset.mem_range.mp k.property) i.isLt⟩,
              Finset.mem_erase.mpr ⟨Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Finset.mem_range.mp k.property)),
                Finset.mem_univ _⟩⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        constructor
        · intro hlt
          refine ⟨⟨j.val.val, Finset.mem_range.mpr hlt⟩, Subtype.ext (Fin.ext rfl)⟩
        · rintro ⟨k, hk⟩
          have hval : k.val = j.val.val := congrArg (fun z : Rest => z.val.val) hk
          change j.val.val < i.val
          rw [← hval]
          exact Finset.mem_range.mp k.property
      rw [hbij2, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Subtype.ext (congrArg (fun z : Rest => z.val.val) hab)
    have hexp_prod :
        ∏ j : Rest, (if j.val < i then Real.exp 21 else 1) = (Real.exp 21) ^ i.val := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcount_lt]
    rw [hexp_prod, hcardR, ← pow_mul] at hprod_le
    exact hprod_le
  have htotal_pow : (H : ℝ) * (H : ℝ) ^ (2 * (h - 1)) = (H : ℝ) ^ (2 * h - 1) := by
    have hh : 1 ≤ h := Nat.pos_of_ne_zero (Fin.pos i |>.ne')
    rw [← pow_succ']
    congr 1
    omega
  rw [hbij, Nat.cast_sum]
  have hnonneg_qi : 0 ≤ fMult (q i) := (fMult_pos _).le
  have hnonneg_c : 0 ≤ fMult (smallPrimeProd (q i)) * (∏ j ∈ Pre, fMult (q j)) :=
    mul_nonneg (fMult_pos _).le (Finset.prod_nonneg fun _ _ => (fMult_pos _).le)
  calc ∑ rest ∈ restTuples, ((badAt rest).card : ℝ)
      ≤ ∑ rest ∈ restTuples,
          3 * (H : ℝ) * √(H : ℝ) *
            (fMult (q i) +
              fMult (smallPrimeProd (q i)) * (∏ j ∈ Pre, fMult (q j)) * prefixFactor rest) :=
        Finset.sum_le_sum hfibre_le
    _ = 3 * (H : ℝ) * √(H : ℝ) *
          ((restTuples.card : ℝ) * fMult (q i) +
            fMult (smallPrimeProd (q i)) * (∏ j ∈ Pre, fMult (q j)) *
              ∑ rest ∈ restTuples, prefixFactor rest) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ ≤ 3 * (H : ℝ) * √(H : ℝ) *
          ((H : ℝ) ^ (2 * (h - 1)) * fMult (q i) +
            fMult (smallPrimeProd (q i)) * (∏ j ∈ Pre, fMult (q j)) *
              ((Real.exp 21) ^ i.val * (H : ℝ) ^ (2 * (h - 1)))) := by
        gcongr
    _ = levelConst q i * ((H : ℝ) * (H : ℝ) ^ (2 * (h - 1))) * √(H : ℝ) := by
        unfold levelConst; ring
    _ = levelConst q i * (H : ℝ) ^ (2 * h - 1) * √(H : ℝ) := by rw [htotal_pow]

/-- **Proposition 7.6 (eq. (7.9))**: For fixed levels `q_1, ..., q_h ≥ 3`,
there exists an explicit constant `C(q_1, ..., q_h) ≥ 0` such that for every
`H ≥ 1`, the number of ordered `h`-tuples of reduced fractions
`c_i / d_i` (`1 ≤ c_i < d_i ≤ H`) failing the Corollary 7.5 two-prime
criterion is at most `C * H^{2h - 1/2}`. -/
theorem proposition_7_6 {h : ℕ} (q : Fin h → ℕ) (hq : ∀ i, 3 ≤ q i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 1 ≤ H →
      (((allTuples H h).filter (fun tup => ¬ PassesCor75 q tup)).card : ℝ) ≤
        C * (H : ℝ) ^ ((2 * h : ℝ) - 1 / 2) := by
  refine ⟨∑ i : Fin h, levelConst q i, ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro i _
    unfold levelConst
    have h1 : 0 ≤ fMult (q i) := (fMult_pos _).le
    have h2 : 0 ≤ fMult (smallPrimeProd (q i)) := (fMult_pos _).le
    have h3 : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin h => j < i), fMult (q j) :=
      Finset.prod_nonneg fun _ _ => (fMult_pos _).le
    positivity
  · intro H hH
    by_cases hh : h = 0
    · subst hh
      have hpass : ∀ tup : Fin 0 → ℕ × ℕ, PassesCor75 q tup := fun _ i => Fin.elim0 i
      simp [hpass]
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hsub :
        (allTuples H h).filter (fun tup => ¬ PassesCor75 q tup) ⊆
          Finset.univ.biUnion (fun i : Fin h =>
            (allTuples H h).filter (fun tup => ¬ PassesAt q tup i)) := by
      intro tup htup
      rw [Finset.mem_filter] at htup
      have hex : ∃ i : Fin h, ¬ PassesAt q tup i := by
        by_contra hall
        push Not at hall
        exact htup.2 hall
      obtain ⟨i, hi⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨htup.1, hi⟩⟩
    have hunion :
        (((allTuples H h).filter (fun tup => ¬ PassesCor75 q tup)).card : ℝ) ≤
          ∑ i : Fin h, (((allTuples H h).filter (fun tup => ¬ PassesAt q tup i)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hpow : (H : ℝ) ^ (2 * h - 1) * √(H : ℝ) = (H : ℝ) ^ ((2 * h : ℝ) - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (H : ℝ) (2 * h - 1), ← Real.rpow_add hHpos]
      congr 1
      have h2h : 1 ≤ 2 * h := by omega
      rw [Nat.cast_sub h2h, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    calc (((allTuples H h).filter (fun tup => ¬ PassesCor75 q tup)).card : ℝ)
        ≤ ∑ i : Fin h, (((allTuples H h).filter (fun tup => ¬ PassesAt q tup i)).card : ℝ) :=
          hunion
      _ ≤ ∑ i : Fin h, levelConst q i * (H : ℝ) ^ (2 * h - 1) * √(H : ℝ) :=
          Finset.sum_le_sum fun i _ => card_fail_at_le q (fun j => by have := hq j; omega) H i
      _ = (∑ i : Fin h, levelConst q i) * ((H : ℝ) ^ (2 * h - 1) * √(H : ℝ)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _; ring
      _ = (∑ i : Fin h, levelConst q i) * (H : ℝ) ^ ((2 * h : ℝ) - 1 / 2) := by rw [hpow]

end Proposition76

end OddZeta.V3.FermatCounting

end

#lint+ docBlameThm
