module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsValuation
public import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsExtension · v3.0.0

Valuation over the endpoint prime in a quadratic extension of the
rotation field. The square root forces exact ramification index two.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


open IsDedekindDomain Ideal NumberField WithZero Finset

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- A prime in an extension has ramification index at most the field
degree, by the ramification-inertia sum. -/
theorem index_bound (P : HeightOneSpectrum (𝓞 K)) (Q : HeightOneSpectrum (𝓞 L))
    [Q.asIdeal.LiesOver P.asIdeal] : Q.asIdeal.ramificationIdx (𝓞 K) ≤ Module.finrank K L := by
  classical
  let : Fintype (P.asIdeal.primesOver (𝓞 L)) := Fintype.ofFinite _
  let w : P.asIdeal.primesOver (𝓞 L) := ⟨Q.asIdeal,inferInstance,inferInstance⟩
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← sum_ramification_inertia_eq_finrank P.asIdeal (𝓞 L)]
  exact le_trans (Nat.le_mul_of_pos_right _ (Q.asIdeal.inertiaDeg_pos (𝓞 K)))
    (single_le_sum (f := fun q : P.asIdeal.primesOver (𝓞 L) =>
      q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K)) (fun _ _ => Nat.zero_le _) (mem_univ w))


/-- The positive ordinate creates exact quadratic ramification, and
all rational integers prime to p remain units. -/
theorem ramified (K : Type*) [Field K] [NumberField K] [Algebra K L]
    [NeZero d] [IsCyclotomicExtension {d} ℚ K] (hp : p.Prime) (hd : ¬p ∣ d)
    (hq : Odd q) (hL : Module.finrank K L ≤ 2) {y : L} (hy : y^2 = rad L q p) :
    ∃ v : Valuation L ℤᵐ⁰, v p = exp (-2:ℤ) ∧
      ∀ n : ℕ, ¬p ∣ n → v n = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hi : I ≠ ⊥ := by simpa [I] using hn
  let : I.IsPrime := (span_singleton_prime hn).mpr (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨P,hP,hP'⟩ := (inferInstance : Nonempty (primesOver I (𝓞 K))).some
  obtain ⟨Q,hQ,hQ'⟩ := (inferInstance : Nonempty (primesOver P (𝓞 L))).some
  let v : HeightOneSpectrum ℤ := ⟨I,inferInstance,hi⟩
  let w : HeightOneSpectrum (𝓞 K) := ⟨P,hP,ne_bot_of_liesOver_of_ne_bot hi P⟩
  let u : HeightOneSpectrum (𝓞 L) := ⟨Q,hQ,ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  let : w.asIdeal.LiesOver v.asIdeal := hP'
  let : u.asIdeal.LiesOver w.asIdeal := hQ'
  have hr : w.asIdeal.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K P hd
  let e := u.asIdeal.ramificationIdx (𝓞 K)
  have he (n : ℕ) : u.valuation L n = v.intValuation (n:ℤ) ^ e := by
    have hs := HeightOneSpectrum.intValuation_liesOver v w (n:ℤ)
    rw [hr,pow_one] at hs
    rw [hs,HeightOneSpectrum.intValuation_liesOver w u,
      ← HeightOneSpectrum.valuation_of_algebraMap u (K := L)]
    simp
  have hpv := he p
  rw [v.intValuation_singleton hn rfl] at hpv
  have hpos : 0 < e := u.asIdeal.ramificationIdx_pos _
  have hbd : e ≤ 2 := (index_bound w u).trans hL

  have hram : e = 2 := by
    by_contra hf
    have h1 : e = 1 := by omega
    rw [h1,pow_one] at hpv
    have hq' : 0 < q := by obtain ⟨m,hm⟩ := hq; omega
    exact nonsquare_of_val (u.valuation L) hq (val_fresh (u.valuation L) hpv hq')
      ⟨y,by rw [← sq,hy]⟩
  rw [hram,← exp_nsmul,Int.nsmul_eq_mul] at hpv
  refine ⟨u.valuation L,by simpa using hpv,?_⟩
  intro n h
  have hv : v.intValuation (n:ℤ) = 1 := by
    rw [HeightOneSpectrum.intValuation_eq_one_iff]
    change (n:ℤ) ∉ Ideal.span {(p:ℤ)}
    rw [Ideal.mem_span_singleton]
    exact_mod_cast h
  rw [he,hv,one_pow]

end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
