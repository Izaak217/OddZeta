module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticPlanesOpen

/-! # The true derived series of the chosen coefficient subgroup · v3.0.0

The old arithmetic flag can be defined only over a further
finite extension. The needed series is then the derived series of
that subgroup. The span on its compact kernel is obtained by taking
powers in the original arithmetic kernel.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Planes

open Module Elliptic
open Period (Cyclic OldRow PairClosed Slice table code geometricRow)
open scoped Classical

variable {Γ K I B : Type} [Group Γ] [Field K] {J : I → Type}
    {ρ : Action Γ K I} {c : Γ → Block K J} {H : Subgroup Γ}

variable [CharZero K] [Fintype I] [∀ i, Fintype (J i)]

/-- The compact displacement span stays full through every derived
step of the subgroup carrying the old flag. -/
theorem restricted_top (hc : Crossed ρ c) (ho : OpenImage ρ)
    (hi : KummerIndependent ρ c) (hH : H.index ≠ 0) (hR : OpenImage (restrict ρ H))
    (d : ℕ) :
    translations (restrict ρ H) (c ∘ H.subtype) (Subgroup.derivedSeries H d) = ⊤ := by
  have hr : Crossed (restrict ρ H) (c ∘ H.subtype) := fun s t => hc s.val t.val
  induction d with
  | zero =>
    have htop : translations ρ c H = ⊤ := by
      simpa only [top_inf_eq] using
        (translations_finite hc ⊤ H hH).trans (kernel_top hc ho hi)
    apply top_unique
    rw [← htop]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨s,hs,hm⟩,rfl⟩
    exact mem_translations ((kernel_restrict (ρ := ρ) (H := H) ⟨s,hm⟩).mpr hs)
      (Subgroup.mem_top _)
  | succ d ih => exact derived_step hr hR ih (fun i => derived_active hR i d)

variable [∀ i, LinearOrder (J i)] {z : Γ → Centre K J}

/-- The full joint geometric row spans on the corresponding derived
term in the restricted arithmetic group. -/
theorem restricted_cyclic (hc : Crossed ρ c) (hz : Lifted ρ c z)
    (ho : OpenImage ρ) (hi : KummerIndependent ρ c) (hH : H.index ≠ 0)
    (hR : OpenImage (restrict ρ H)) (d n : ℕ) :
    Cyclic (Subgroup.derivedSeries H d) (geometricRow ρ c z n ∘ H.subtype) := by
  have hr : Crossed (restrict ρ H) (c ∘ H.subtype) := fun s t => hc s.val t.val
  have hl : Lifted (restrict ρ H) (c ∘ H.subtype) (z ∘ H.subtype) :=
    fun s hs t => hz s.val ((kernel_restrict _).mp hs) t.val
  have he : Elementary (restrict ρ H) (Subgroup.derivedSeries H d) := by
    simpa only [inf_top_eq] using hR.derived d (H := ⊤) (by simp)
  have ht := restricted_top hc ho hi hH hR d
  exact Period.cyclic_cut (H := Subgroup.derivedSeries H d)
    (v := fun g (j : Period.Box I (Period.Affine J) n) =>
      table (fun i => point (ρ i g.val)) (Period.readAffine (c g.val) (z g.val)) (Period.embed j))
    (Period.orbit_total hr hl he ht n) (fun j => ∑ a, (j.2 a).val ≤ n)

end Planes
end OddZeta.V3.Symplectic

#lint+ docBlameThm
