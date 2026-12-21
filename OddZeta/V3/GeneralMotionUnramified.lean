module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsUnramified
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! # Unramified places in arbitrary finite fields of definition · v3.0.0

Use primes outside the discriminant of the entire current field.
The field may contain the earlier endpoints and an integral basis of
endomorphisms of the enlarged product.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Selection


open IsDedekindDomain Ideal NumberField WithZero

variable {p q : ℕ}

/-- The normalised discrete valuation at a rational prime outside the discriminant. -/
theorem unramified (K : Type) [Field K] [NumberField K]
    (hp : p.Prime) (hd : ¬(p : ℤ) ∣ discr K) :
    ∃ v : Valuation K ℤᵐ⁰, v p = exp (-1:ℤ) ∧
      ∀ n : ℕ, ¬p ∣ n → v n = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let I : Ideal ℤ := span {(p:ℤ)}
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hi : I ≠ ⊥ := by simpa [I] using hn
  let : I.IsPrime := (span_singleton_prime hn).mpr (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨P,hP,hL⟩ := (inferInstance : Nonempty (primesOver I (𝓞 K))).some
  let v : HeightOneSpectrum ℤ := ⟨I,inferInstance,hi⟩
  let w : HeightOneSpectrum (𝓞 K) := ⟨P,hP,ne_bot_of_liesOver_of_ne_bot hi P⟩
  let : w.asIdeal.LiesOver v.asIdeal := hL
  let : Algebra.IsUnramifiedAt ℤ w.asIdeal :=
    (not_dvd_discr_iff_forall_liesOver K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mp hd
      w.asIdeal w.isMaximal hL
  have hr : w.asIdeal.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one w.asIdeal ℤ
  have he (n : ℕ) : w.valuation K n = v.intValuation (n:ℤ) := by
    have hs := HeightOneSpectrum.intValuation_liesOver v w (n:ℤ)
    rw [hr,pow_one] at hs
    rw [hs,← HeightOneSpectrum.valuation_of_algebraMap w (K := K)]
    simp
  refine ⟨w.valuation K,(he p).trans (v.intValuation_singleton hn rfl),?_⟩
  intro n h
  rw [he,HeightOneSpectrum.intValuation_eq_one_iff]
  change (n:ℤ) ∉ span {(p:ℤ)}
  rw [mem_span_singleton]
  exact_mod_cast h

/-- A prime avoiding the discriminant, the level, and two simultaneously. -/
theorem choose_prime (K : Type) [Field K] [NumberField K] (hq : 0 < q) :
    ∃ r : ℕ, r.Prime ∧ 2 < r ∧ ¬r ∣ q ∧ ¬(r : ℤ) ∣ discr K := by
  obtain ⟨r,hr,hp⟩ := Nat.exists_infinite_primes (q + (discr K).natAbs + 3)
  refine ⟨r,hp,by omega,fun h => ?_,fun h => ?_⟩
  · have ht := Nat.le_of_dvd hq h
    omega
  · have hd : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
    have he : r ∣ (discr K).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
    have ht := Nat.le_of_dvd hd he
    omega

end Selection
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
