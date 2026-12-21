module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodClearing
public import OddZeta.V3.PeriodSlice
public import OddZeta.V3.PeriodFree



/-! # Affine powers over varying old systems · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Finset
open scoped Classical

variable {Γ K F A B : Type} [Group Γ] [Field K] [Field F]
    [Fintype A] [Fintype B]

/-- Columns in a symmetric power of a path with unit boundary. -/
abbrev Powers (A : Type) [Fintype A] (N : ℕ) :=
  {j : A → Fin (N+1) // ∑ a, (j a).val ≤ N}

/-- Entries on the chart where the boundary coordinate is one. -/
def moments (N : ℕ) (y : A → K) (j : Powers A N) : K := ∏ a, y a ^ (j.val a).val

/-- Every affine row occurs above each point of the old system in a
polynomial test. The two factors may have different lengths. -/
def Fibre (H : Subgroup Γ) (r : Γ → B → K) (v : Γ → A → K) (N : ℕ) : Prop :=
  ∀ d : B × Powers A N → K,
    (∀ h ∈ H, (∑ j, d j * (r h j.1 * moments N (v h) j.2)) = 0) →
    ∀ g ∈ H, ∀ x : A → K, (∑ j, d j * (r g j.1 * moments N x j.2)) = 0

/-- Total-degree columns are separated on affine space over an infinite field. -/
theorem moment_total [Infinite K] (N : ℕ) :
    Submodule.span K (Set.range (moments (K := K) (A := A) N)) = ⊤ := by
  let B₀ := A → Fin (N+1)
  let v := fun x : A → K => fun j : B₀ => ∏ a, x a ^ (j a).val
  have hv : Submodule.span K (Set.range v) = ⊤ :=
    product_total (fun _ : A => fun x : K => fun i : Fin (N+1) => x^i.val)
      (fun _ => affine_total N)
  let L : (B₀ → K) →ₗ[K] (Powers A N → K) :=
    { toFun := fun y j => y j.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hs : Function.Surjective L := by
    intro y
    exact ⟨fun a => if h : ∑ i, (a i).val ≤ N then y ⟨a,h⟩ else 0,
      funext fun a => dite_eq_left a.property⟩
  change Submodule.span K (Set.range (L ∘ v)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, hv, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hs

/-- The joint arithmetic row spans by two successive separations. -/
theorem fibre_cyclic [Infinite K] {H : Subgroup Γ} {r : Γ → B → K}
    {v : Γ → A → K} {N : ℕ} (hr : Cyclic H r) (hv : Fibre H r v N) :
    Cyclic H (fun g (j : B × Powers A N) => r g j.1 * moments N (v g) j.2) := by
  rw [Cyclic, total_iff]
  intro d hd j
  exact (total_iff _).mp
    (pair_total (fun g : H => r g.val) (moments (K := K) (A := A) N) hr
      (moment_total N)) d
    (fun gx => hv d (fun h hh => hd ⟨h,hh⟩) gx.1.val gx.1.property gx.2) j

/-- Separation in every homogeneous degree gives ordinary algebraic
independence of the affine values. -/
theorem of_moments [CharZero F] [Infinite F] [Algebra F K] (x : A → K)
    (h : ∀ N, LinearIndependent F (moments N x)) : AlgebraicIndependent F x := by
  let m : Empty → Elliptic.Mat K := Empty.elim
  have hi : LinearIndependent F (table m x) := by
    apply of_slices
    intro N
    let f : Slice Empty A N → Powers A N := fun a => ⟨a.val.2,a.property⟩
    have hf : Function.Injective f := by
      intro a b he
      exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) (congrArg Subtype.val he))
    have he : table m x ∘ (code (N := N)) = moments N x ∘ f := by
      funext a
      simp only [Function.comp_apply, table, Fintype.prod_empty, one_mul]
      rfl
    rw [he]
    exact (h N).comp _ hf
  let f : A → Label Empty A := fun a => .inr (.inr (.inr a))
  exact (independent m x (fun _ => (1:F)) (fun i => i.elim) hi).comp f
    (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))

end OddZeta.V3.Period

#lint+ docBlameThm
