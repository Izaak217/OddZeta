module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterSpectral
public import OddZeta.V3.CharacterDilation
import Mathlib.Tactic.Ring

/-! # Comparison of one marked motivic degree · v3.0.0

This file retains the external motivic comparison at the level of the
coefficient sequence and its actual realization. It then constructs the
integral source used by the arithmetic rank argument. Neither the
common denominator nor a dyadic retraction is part of the input.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Motivic

open IntegralExtension Finset

variable {H : Subgroup Gamma} {w a : ℕ} {B I X : Type} [AddCommGroup B]

/-- The coboundaries of the rationally twisted extension. -/
def coboundary (H : Subgroup Gamma) (w : ℕ) :
    ℚ_[2] →ₗ[ℚ_[2]] (H → ℚ_[2]) where
  toFun u g := (((chi g.val).val : ℚ_[2]) ^ w - 1) * u
  map_add' u v := by funext g; exact mul_add _ _ _
  map_smul' u v := by
    funext g
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Rational cochains modulo coboundaries. -/
abbrev ClassesQ (H : Subgroup Gamma) (w : ℕ) :=
  (H → ℚ_[2]) ⧸ (coboundary H w).range

/-- The actual rational class of the twisted arithmetic column. -/
def twisted (w : ℕ) (b : H → ℚ_[2]) : ClassesQ H w :=
  (coboundary H w).range.mkQ (fun g => ((chi g.val).val : ℚ_[2]) ^ w * b g)

/-- External comparison at one coefficient level. Only the injective
part of comparison in degree one is needed, followed by the inclusion
of cocycles modulo boundaries in all cochains modulo boundaries. -/
structure FiniteComparison (H : Subgroup Gamma) (w a : ℕ) (B : Type) [AddCommGroup B] where
  /-- The motivic group with coefficients modulo the dyadic power. -/
  finite : GroupData
  /-- Coefficient reduction. -/
  reduce : B →+ finite
  /-- Exactness at the integral H¹ in the coefficient sequence. -/
  exact : ∀ x, reduce x = 0 ↔ ∃ y, x = ((2 : ℤ) ^ a) • y
  /-- Realization on finite coefficients. -/
  realize : finite →+ Classes H w a
  /-- Finite-coefficient comparison in the indicated range. -/
  faithful : 0 < a → Function.Injective realize

namespace FiniteComparison

variable (D : FiniteComparison H w a B)

/-- The actual integral reduction to the arithmetic quotient. -/
def red : B →+ Classes H w a := D.realize.comp D.reduce

/-- Injectivity modulo the dyadic power follows by exactness. -/
theorem kernel (ha : 0 < a) (x : B) (hx : D.red x = 0) :
    ∃ y, x = ((2 : ℤ) ^ a) • y := by
  apply (D.exact x).mp
  exact D.faithful ha (hx.trans (map_zero _).symm)

end FiniteComparison

/-- Geometric comparison in a single degree. The spectral sequence data
and realization functors are independent of a choice of test vectors. -/
structure Realization (H : Subgroup Gamma) (w : ℕ) (X : Type) where
  /-- Integral motivic H¹. -/
  integral : GroupData
  /-- The page and comparison data giving its finite generation. -/
  sequence : Sequence w integral
  /-- Rational motivic extensions. -/
  motivic : GroupData
  /-- Rational structure on extensions. -/
  [rational : Module ℚ motivic]
  /-- Realization in rational motives. -/
  rat : integral →+ motivic
  /-- Surjectivity after rationalization, stated on one class at a time. -/
  rationalize : ∀ m : motivic, ∃ d : ℕ, 0 < d ∧ ∃ c : integral, rat c = d • m
  /-- Imaginary part of the normalized real Hodge class in each embedding. -/
  hodge : motivic →+ (X → ℝ)
  /-- Rational dyadic classes of the same extensions. -/
  etale : motivic →+ ClassesQ H w
  /-- Integral cochains on geometric fibers. -/
  z : integral → H → ℤ_[2]
  /-- Rational realization agrees with these integral representatives. -/
  rationalClass : ∀ c, (coboundary H w).range.mkQ (fun g => (z c g : ℚ_[2])) =
    etale (rat c)
  /-- Finite comparisons from the coefficient sequence. -/
  coefficients : ∀ a, FiniteComparison H w a integral
  /-- Reduction of the integral representative realizes the corresponding
  finite-coefficient class, on the same geometric system. -/
  finiteClass : ∀ a, 0 < a → ∀ c, (coefficients a).red c = reduced H w a (z c)

attribute [instance] Realization.rational

namespace Realization

variable (D : Realization H w X)

/-- A single positive multiple for a given finite list. -/
theorem common [Fintype I] (u : I → D.motivic) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → D.integral, ∀ i, D.rat (c i) = m • u i := by
  classical
  choose d hd c hc using fun i => D.rationalize (u i)
  let m := ∏ i, d i
  have hdv (i : I) : d i ∣ m := dvd_prod_of_mem d (mem_univ i)
  choose e he using hdv
  refine ⟨m, prod_pos fun i _ => hd i, fun i => e i • c i, fun i => ?_⟩
  rw [map_nsmul, hc, ← mul_smul, mul_comm, ← he]

/-- Equality of extension classes supplies precisely the change of lift
permitted in the actual integral comparison. -/
theorem offset {u : D.motivic} {c : D.integral} {m : ℕ} {b : H → ℚ_[2]}
    (hc : D.rat c = m • u) (hb : D.etale u = twisted w b) :
    ∃ v : ℚ_[2], ∀ g : H, (D.z c g : ℚ_[2]) =
      (m : ℚ_[2]) * ((chi g.val).val : ℚ_[2]) ^ w * b g +
        (((chi g.val).val : ℚ_[2]) ^ w - 1) * v := by
  have h := D.rationalClass c
  rw [hc, map_nsmul, hb, twisted, ← map_nsmul] at h
  obtain ⟨v, hv⟩ := (Submodule.Quotient.eq _).mp h
  refine ⟨v, fun g => ?_⟩
  have he := congrFun hv g
  change (((chi g.val).val : ℚ_[2]) ^ w - 1) * v =
    (D.z c g : ℚ_[2]) - m • (((chi g.val).val : ℚ_[2]) ^ w * b g) at he
  rw [nsmul_eq_mul, ← mul_assoc] at he
  exact (sub_eq_iff_eq_add'.mp he.symm)

/-- Restore the common complex normalization on the integral regulator. -/
def regulator : D.integral →+ (X → ℂ) where
  toFun c x := (D.hodge (D.rat c) x : ℂ) * Complex.I * tau ^ w
  map_zero' := by funext x; simp
  map_add' c d := by funext x; simp [add_mul]

/-- Clearing denominators, applying the coefficient sequence and correcting
the individual splittings supplies all requirements of the integral source. -/
theorem source [Fintype I] (hw : 1 < w)
    (u : I → D.motivic) (b : I → H → ℚ_[2]) (v : I → X → ℂ)
    (he : ∀ i, D.etale (u i) = twisted w (b i))
    (hh : ∀ i x, D.hodge (u i) x = (v i x / tau ^ w).im) :
    Nonempty (IntegralSource H w b (fun i x => hodgePart w (v i x))) := by
  have hf := D.sequence.finite hw
  obtain ⟨m, hm, c, hc⟩ := D.common u
  choose off hoff using fun i => D.offset (hc i) (he i)
  refine ⟨{
    B := D.integral
    c := c
    m := m
    positive := hm
    reg := D.regulator
    hodge := ?_
    z := fun i => D.z (c i)
    offset := off
    twist := hoff
    red := fun a => (D.coefficients a).red
    injective := fun a => (D.coefficients a).kernel
    compatible := fun a ha i => D.finiteClass a ha (c i) }⟩
  intro i x
  change (D.hodge (D.rat (c i)) x : ℂ) * Complex.I * tau ^ w = _
  rw [hc, map_nsmul, Pi.smul_apply, nsmul_eq_mul, hh, Complex.ofReal_mul,
    Complex.ofReal_natCast, hodgePart]
  ring

end Realization

end OddZeta.V3.Character.Motivic

#lint+ docBlameThm

