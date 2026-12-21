module

import Batteries.Tactic.Lint
public import OddZeta.V3.DepthOperator
public import OddZeta.V3.DepthTruncation



/-! # Descent to earlier columns and actual period readings · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Binary


variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    {I O T : Type} {S : Set (Module.Dual K V)}

namespace Paths

variable {P : Paths K V W U I O T} {N : ℕ} {i : I} {t : Tree} {D : Module.End K V}

/-- Invariant coefficient columns after restricting the arithmetic row to
the marked paths, the sorted paths and the full path between unit tangents. -/
def fixedSpace (P : Paths K V W U I O T) : Submodule K V :=
  Submodule.span K ({v | ∃ j w, v = P.old j w} ∪ Set.range P.regular)

/-- Lower-weight columns at one point. -/
def lower (L : Truncation P.F P.Z N) (i : I) (n : ℕ) : Submodule K V :=
  Submodule.span K {v | ∃ w : List Letter, w.length < n ∧ v = P.target i (L.col w)}

/-- A triangular comparison column of the actual period test. -/
def Presented (L : Truncation P.F P.Z N) (i : I) (w : List Letter) (v : V) (a : K) :
    Prop := v - a • P.target i (L.col w) ∈ lower L i w.length

/-- It suffices to work on the indicated stable column subspace after
the original comparison relation has been transported to the orbit. -/
def Spanning (L : Truncation P.F P.Z N) : Prop :=
  ∀ A : Module.End K V, (∀ x ∈ P.fixedSpace, A x = 0) →
    (∀ i (w : List Letter), w.length ≤ N → A (P.target i (L.col w)) = 0) → A = 0

namespace Localized

variable (h : P.Localized S i t D) (L : Truncation P.F P.Z N)

include h

/-- A localized tree kills every old coefficient column. -/
theorem fixed {x : V} (hx : x ∈ P.fixedSpace) : D x = 0 := by
  change x ∈ LinearMap.ker D
  refine Submodule.span_le.mpr ?_ hx
  rintro _ (⟨j,w,rfl⟩|⟨w,rfl⟩)
  · exact h.older j w
  · exact h.ordinary w

/-- The diagonal columns of the comparison are fixed by all localized trees. -/
theorem unit (ht : t.ordered) (j : I) :
    D (P.target j (L.col [])) = 0 := by
  by_cases hj : j = i
  · subst j
    rw [h.here, standard, L.earlier (v := []) (t.monic ht P.F P.Z) (Nat.zero_le _) (.inl t.positive), map_zero]
  · exact h.away j hj _

/-- The nilpotence bound is independent of the choice of words. -/
theorem nil (ht : t.ordered) (hs : Spanning L) : D ^ (N+1) = 0 := by
  apply hs
  · intro x hx
    rw [pow_succ, mul_apply_eq_comp, h.fixed hx, map_zero]
  intro j w hw
  by_cases hj : j = i
  · subst j
    have eq (m : ℕ) (v : W) : (D^m) (P.target i v) = P.target i ((P.standard t ^ m) v) := by
      induction m generalizing v with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ, mul_apply_eq_comp, h.here, ih, mul_apply_eq_comp]
    rw [eq, standard, L.nil (t.monic ht P.F P.Z) t.positive hw, map_zero]
  · rw [pow_succ, mul_apply_eq_comp, h.away j hj, map_zero]

/-- Earlier weights vanish on the whole filtered span. -/
theorem low (ht : t.ordered) (hn : t.read.length ≤ N)
    {j : I} {m : ℕ} {x : V} (hx : x ∈ lower L j m) (hm : j = i → m ≤ t.read.length) :
    D x = 0 := by
  change x ∈ LinearMap.ker D
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨w,hw,rfl⟩
  change D _ = 0
  by_cases hj : j = i
  · have hl := hw.trans_le (hm hj)
    subst j
    rw [h.here, standard, L.earlier (t.monic ht P.F P.Z) (hl.le.trans hn) (.inl hl), map_zero]
  · exact h.away j hj _

/-- A change of frame adds only terms killed by this jump. -/
theorem pivot (ht : t.ordered) (hn : t.read.length ≤ N)
    {v : V} {a : K} (hv : Presented L i t.read v a) :
    D v = a • P.target i (L.col []) := by
  have hz := h.low L ht hn hv (fun _ => le_rfl)
  rw [map_sub, map_smul, h.here, standard, L.pivot (t.monic ht P.F P.Z) hn, sub_eq_zero] at hz
  exact hz

/-- The action on any earlier target, even after a triangular comparison. -/
theorem earlier (ht : t.ordered) (hn : t.read.length ≤ N)
    {v : V} {a : K} {w : List Letter} {j : I} (hv : Presented L j w v a)
    (he : j = i → w.length < t.read.length ∨ Before w t.read) : D v = 0 := by
  have hh (hj : j = i) : w.length ≤ t.read.length :=
    (he hj).elim (·.le) (·.1.le)
  have hz := h.low L ht hn hv hh
  have hw : D (P.target j (L.col w)) = 0 := by
    by_cases hj : j = i
    · subst j
      rw [h.here, standard, L.earlier (t.monic ht P.F P.Z) ((hh rfl).trans hn) (he rfl), map_zero]
    · exact h.away j hj _
  rw [map_sub, map_smul, hw, smul_zero, sub_zero] at hz
  exact hz

end Localized
end Paths

end OddZeta.V3.Binary

#lint+ docBlameThm
