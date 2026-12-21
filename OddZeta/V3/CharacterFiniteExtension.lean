module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterRealization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # A compatible tower of extensions with finite coefficients · v3.0.0

All layers are actual short exact sequences with a twisted subobject
and a trivial quotient. Equivariant transition maps on the middle terms
need only respect the endpoints. A compatible lift, an integral crossed
homomorphism and all its finite reductions are constructed below.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Motivic

open IntegralExtension PrimeLogs
open scoped Topology

variable {H : Subgroup Gamma} {w a : ℕ} {K : Type} [CommRing K]

/-- A short exact sequence of additive groups with one-dimensional
endpoints and specified coefficient character. -/
structure Extension (H : Subgroup Gamma) (K : Type) [CommRing K] (δ : H → K) where
  /-- Middle group of the extension. -/
  E : GroupData
  /-- Inclusion of the twist. -/
  inc : K →+ E
  /-- Projection onto the trivial quotient. -/
  proj : E →+ K
  /-- The lower marked line embeds. -/
  inj : Function.Injective inc
  /-- Exactness on the left of the projection. -/
  zero : ∀ x, proj (inc x) = 0
  /-- Exactness on its kernel. -/
  ker : ∀ x, proj x = 0 → ∃ y, inc y = x
  /-- A lift of the marked quotient generator exists. -/
  onto : ∃ x, proj x = 1
  /-- Arithmetic action. -/
  act : H → E →+ E
  /-- Composition rule. -/
  comp : ∀ g h x, act (g*h) x = act g (act h x)
  /-- Action on the twist. -/
  twist : ∀ g x, act g (inc x) = inc (δ g * x)
  /-- Action on the quotient. -/
  trivial : ∀ g x, proj (act g x) = proj x

namespace Extension

variable {δ : H → K} (D : Extension H K δ)

/-- Affine fiber of the marked unit. -/
abbrev Lift := {x : D.E // D.proj x = 1}

/-- The image of any section under a Galois element differs from itself
by a unique element of the lower line. -/
theorem difference (x : D.Lift) (g : H) : ∃ b, D.inc b = D.act g x.val - x.val :=
  D.ker _ (by rw [map_sub, D.trivial, sub_self])

/-- The coefficient of the difference in the marked lower line. -/
def entry (x : D.Lift) (g : H) : K := Classical.choose (D.difference x g)

/-- Evaluation of the included coefficient. -/
theorem entry_spec (x : D.Lift) (g : H) :
    D.inc (D.entry x g) = D.act g x.val - x.val :=
  Classical.choose_spec (D.difference x g)

/-- The crossed homomorphism law of the extension. -/
theorem crossed (x : D.Lift) (g h : H) :
    D.entry x (g*h) = D.entry x g + δ g * D.entry x h := by
  apply D.inj
  rw [map_add, ← D.twist, D.entry_spec, D.entry_spec, D.entry_spec,
    D.comp, map_sub, add_comm, sub_add_sub_cancel]

/-- Changing the lift modifies the cocycle by a single coboundary. -/
theorem change (x y : D.Lift) : ∃ b, ∀ g, D.entry x g - D.entry y g = (δ g - 1) * b := by
  obtain ⟨b,hb⟩ := D.ker (x.val - y.val) (by rw [map_sub, x.property, y.property, sub_self])
  refine ⟨b, fun g => D.inj ?_⟩
  rw [sub_mul, one_mul, map_sub, map_sub, ← D.twist, D.entry_spec, D.entry_spec,
    hb, map_sub]
  abel

end Extension

/-- Arithmetic coefficient character at one finite level. -/
def factor (H : Subgroup Gamma) (w a : ℕ) (g : H) : ZMod (2^a) :=
  PadicInt.toZModPow a ((chi g.val).val ^ w)

/-- Natural one-step quotient of the coefficient rings. -/
def down (a : ℕ) : ZMod (2^(a+1)) →+* ZMod (2^a) :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ a)) _

/-- Compatible finite realizations of a single integral extension. -/
structure Tower (H : Subgroup Gamma) (w : ℕ) where
  /-- Realized finite extensions. -/
  level : ∀ a, Extension H (ZMod (2^a)) (factor H w a)
  /-- Change of coefficients on the middle group. -/
  reduce : ∀ a, (level (a+1)).E →+ (level a).E
  /-- Compatibility at the twisted subobject. -/
  sub : ∀ a b, reduce a ((level (a+1)).inc b) = (level a).inc (down a b)
  /-- Compatibility at the trivial quotient. -/
  quo : ∀ a x, (level a).proj (reduce a x) = down a ((level (a+1)).proj x)
  /-- Equivariance on geometric fibers. -/
  equivariant : ∀ a g x,
    reduce a ((level (a+1)).act g x) = (level a).act g (reduce a x)

namespace Tower

variable (T : Tower H w)

/-- The transition map is surjective on sections of the marked quotient. -/
theorem extend (a : ℕ) (x : (T.level a).Lift) :
    ∃ y : (T.level (a+1)).Lift, T.reduce a y.val = x.val := by
  obtain ⟨y,hy⟩ := (T.level (a+1)).onto
  have hz : (T.level a).proj (x.val - T.reduce a y) = 0 := by
    rw [map_sub, T.quo, x.property, hy, map_one, sub_self]
  obtain ⟨b,hb⟩ := (T.level a).ker _ hz
  obtain ⟨c,hc⟩ := ZMod.castHom_surjective (pow_dvd_pow 2 (Nat.le_succ a)) b
  change down a c = b at hc
  refine ⟨⟨y + (T.level (a+1)).inc c, by rw [map_add, hy, Extension.zero, add_zero]⟩, ?_⟩
  simp only [map_add, T.sub, hc, hb, add_sub_cancel]

/-- A compatible system of sections, constructed recursively. -/
def sectionAt : ∀ a, (T.level a).Lift
  | 0 => ⟨Classical.choose (T.level 0).onto, Classical.choose_spec (T.level 0).onto⟩
  | a+1 => Classical.choose (T.extend a (sectionAt a))

/-- The recursive sections reduce exactly, before changing any splitting. -/
theorem section_step (a : ℕ) :
    T.reduce a (T.sectionAt (a+1)).val = (T.sectionAt a).val :=
  Classical.choose_spec (T.extend a (T.sectionAt a))

/-- Finite cocycles at the constructed sections. -/
def residue (a : ℕ) (g : H) : ZMod (2^a) := (T.level a).entry (T.sectionAt a) g

/-- Finite cocycles are compatible on cochains. -/
theorem residue_step (a : ℕ) (g : H) :
    down a (T.residue (a+1) g) = T.residue a g := by
  apply (T.level a).inj
  rw [← T.sub, residue, residue, Extension.entry_spec, Extension.entry_spec,
    map_sub, T.equivariant, T.section_step]

/-- The compatible finite residues determine one dyadic integer. -/
theorem exists_integral (g : H) :
    ∃ z : ℤ_[2], ∀ a, PadicInt.toZModPow a z = T.residue a g := by
  let U := fun a => {z : ℤ_[2] | PadicInt.toZModPow a z = T.residue a g}
  have hn (a : ℕ) : (U a).Nonempty := by
    refine ⟨(T.residue a g).val, ?_⟩
    change PadicInt.toZModPow a ((T.residue a g).val : ℤ_[2]) = T.residue a g
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hc (a : ℕ) : IsClosed (U a) := by
    obtain ⟨z,hz⟩ := hn a
    have he : U a = {v | deck a v = deck a z} := by
      ext v
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, deck_eq]
      exact iff_of_eq (congrArg (fun x => PadicInt.toZModPow a v = x)
        (show PadicInt.toZModPow a z = T.residue a g from hz).symm)
    rw [he]
    exact deck_closed a z
  have hs (a : ℕ) : U (a+1) ⊆ U a := by
    intro z hz
    change PadicInt.toZModPow (a+1) z = T.residue (a+1) g at hz
    change PadicInt.toZModPow a z = T.residue a g
    rw [← T.residue_step a, ← hz, down, ZMod.castHom_apply, PadicInt.cast_toZModPow a _
      (Nat.le_succ a)]
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    U hs hn (hc 0).isCompact hc
  exact ⟨z,Set.mem_iInter.mp hz⟩

/-- The resulting integral representative. -/
def cochain (g : H) : ℤ_[2] := Classical.choose (T.exists_integral g)

/-- Reduction of the integral representative is the actual cocycle. -/
theorem cochain_spec (g : H) (a : ℕ) :
    PadicInt.toZModPow a (T.cochain g) = T.residue a g :=
  Classical.choose_spec (T.exists_integral g) a

/-- The integral representative satisfies the twisted cocycle equation. -/
theorem crossed (g h : H) :
    T.cochain (g*h) = T.cochain g + (chi g.val).val ^ w * T.cochain h := by
  apply PadicInt.ext_of_toZModPow.mp
  intro a
  rw [map_add, map_mul, T.cochain_spec, T.cochain_spec, T.cochain_spec]
  exact (T.level a).crossed _ _ _

/-- Continuity of the integral cocycle follows from local constancy of
the action on each geometric fiber with finite coefficients. -/
theorem continuous [TopologicalSpace H]
    (h : ∀ a (g : H) x, ∀ᶠ k in 𝓝 g, (T.level a).act k x = (T.level a).act g x) :
    Continuous T.cochain := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, ha⟩ := PadicInt.exists_pow_neg_lt 2 hε
  filter_upwards [h a g (T.sectionAt a).val] with k hk
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ ha
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero, T.cochain_spec, T.cochain_spec]
  apply (T.level a).inj
  rw [residue, residue, Extension.entry_spec, Extension.entry_spec, hk]

/-- At every finite level all choices of section yield the reduction of
the constructed integral cocycle in the quotient by coboundaries. -/
theorem class_eq (a : ℕ) (x : (T.level a).Lift) :
    (boundary H w a).range.mkQ ((T.level a).entry x) = reduced H w a T.cochain := by
  obtain ⟨b,hb⟩ := (T.level a).change x (T.sectionAt a)
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨b,?_⟩
  funext g
  change PadicInt.toZModPow a ((chi g.val).val ^ w - 1) * b =
    (T.level a).entry x g - PadicInt.toZModPow a (T.cochain g)
  rw [T.cochain_spec, residue, hb, map_sub, map_one]
  rfl

end Tower


end OddZeta.V3.Character.Motivic

#lint+ docBlameThm
