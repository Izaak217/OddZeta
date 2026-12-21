module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreInvariant
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreCriteria · v3.0.0

Arithmetic separation of the models. The two traditional geometric
inputs are isolated in Criteria and are not used for point independence.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


/-- The pole excludes integrality over the integers. -/
theorem invariant_not_integral (hp : p.Prime) (hp' : 2 < p) :
    ¬IsIntegral ℤ (invariant p) := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  intro hi
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hv := invariant_pole hp hp'
  change (n:ℚ) = invariant p at hn
  rw [← hn,padicValRat.of_int] at hv
  omega

/-- The j-invariant of the actual elliptic model is not integral. -/
theorem j_not_integral (hp : p.Prime) (hp' : 2 < p) :
    letI := elliptic hp.one_lt
    ¬IsIntegral ℤ (curve p).j := by
  let := elliptic hp.one_lt
  rw [j_eq hp.one_lt]
  exact invariant_not_integral hp hp'

/-- The set of primes at which the j-invariant is integral. -/
def integralPlaces (E : WeierstrassCurve ℚ) [E.IsElliptic] : Set ℕ :=
  {q | q.Prime ∧ 0 ≤ padicValRat q E.j}

/-- Different odd primes give different sets of places of integral j. -/
theorem integralPlaces_ne (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    letI := elliptic hp.one_lt
    letI := elliptic hq.one_lt
    integralPlaces (curve p) ≠ integralPlaces (curve q) := by
  let := elliptic hp.one_lt
  let := elliptic hq.one_lt
  intro he
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨ha,hb⟩ := j_separated hp.one_lt hq h
    have hc : q ∈ integralPlaces (curve p) := ⟨hq,ha⟩
    rw [he] at hc
    exact hb.not_ge hc.2
  obtain ⟨ha,hb⟩ := j_separated hq.one_lt hp h
  have hc : p ∈ integralPlaces (curve q) := ⟨hp,ha⟩
  rw [← he] at hc
  exact hb.not_ge hc.2

/-- The classical arithmetic inputs for geometric CM and geometric
isogeny on elliptic curves with rational Weierstrass models. -/
structure Criteria (CM : WeierstrassCurve ℚ → Prop)
    (Isogenous : WeierstrassCurve ℚ → WeierstrassCurve ℚ → Prop) : Prop where
  /-- Integrality of singular moduli. -/
  integral : ∀ E : WeierstrassCurve ℚ, ∀ [E.IsElliptic], CM E → IsIntegral ℤ E.j
  /-- Potentially good reduction agrees at every place of an isogenous pair.
  The characterization by local j-integrality is included in this input. -/
  places : ∀ E D : WeierstrassCurve ℚ, ∀ [E.IsElliptic] [D.IsElliptic],
    Isogenous E D → integralPlaces E = integralPlaces D

variable {CM : WeierstrassCurve ℚ → Prop}
  {Isogenous : WeierstrassCurve ℚ → WeierstrassCurve ℚ → Prop}

/-- Under the classical integrality criterion every member is non-CM. -/
theorem Criteria.nonCM (H : Criteria CM Isogenous) (hp : p.Prime) (hp' : 2 < p) :
    ¬CM (curve p) := by
  let := elliptic hp.one_lt
  exact fun hc => j_not_integral hp hp' (H.integral _ hc)

/-- Under the classical reduction criterion distinct members are
geometrically nonisogenous. -/
theorem Criteria.separate (H : Criteria CM Isogenous) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : ¬Isogenous (curve p) (curve q) := by
  let := elliptic hp.one_lt
  let := elliptic hq.one_lt
  exact fun hi => integralPlaces_ne hp hq hne (H.places _ _ hi)


end OddZeta.V3.Legendre

#lint+ docBlameThm
