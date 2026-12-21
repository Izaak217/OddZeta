module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterGeometry
public import OddZeta.V3.CharacterOrbit
import Mathlib.Tactic.Ring

/-! # Exact dyadic rank for common-level representatives · v3.0.0

Each entry is an actual marked nonsingular cube entry. The Hodge columns
need no independent regulator input. Positive powers give the same rank
over every finite extension, including a nonnormal extension.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

variable {I : Type} {w : ℕ} {H J : Subgroup Gamma}

/-- Powers of a translation on the cyclotomic kernel simply scale it. -/
theorem kernel_pow (b : H → ℚ_[2]) (hb : b ∈ entries H w) (g : H)
    (hg : tate g.val = 1) (n : ℕ) : b (g ^ n) = n * b g := by
  induction n with
  | zero =>
    have h := hb 1 1
    simp only [Subgroup.coe_one, map_one, one_pow, mul_one,
      left_eq_add] at h
    rw [pow_zero, h, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, hb, hg, one_pow, mul_one, ih, Nat.cast_succ]
    ring

/-- Restricting to the kernel over a finite extension preserves full rank.
The entries may use independently translated splittings. -/
theorem kernel_restrict (b : I → H → ℚ_[2]) (hb : ∀ i, b i ∈ entries H w)
    (h : J ≤ H) (hj : J.index ≠ 0) (u : I → ℚ_[2])
    (hk : Submodule.span ℚ_[2] (Set.range fun g : {g : H // tate g.val = 1} =>
      fun i => b i g.val) = ⊤) :
    Submodule.span ℚ_[2] (Set.range fun g : {g : J // tate g.val = 1} =>
      fun i => b i (Subgroup.inclusion h g.val) + (u i - u i * tate g.val.val ^ w)) = ⊤ := by
  apply top_unique
  rw [← hk]
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  obtain ⟨n, hn, _, hnJ⟩ := J.exists_pow_mem_of_index_ne_zero hj g.val.val
  have he : tate (g.val.val ^ n) = 1 := by rw [map_pow, g.property, one_pow]
  let y : {g : J // tate g.val = 1} := ⟨⟨_, hnJ⟩, he⟩
  have heq : (fun i => b i g.val) =
      (n : ℚ_[2])⁻¹ • (fun i => b i (Subgroup.inclusion h y.val) +
        (u i - u i * tate y.val.val ^ w)) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, y.property, one_pow, mul_one, sub_self, add_zero]
    change b i g.val = (n : ℚ_[2])⁻¹ * b i (g.val ^ n)
    rw [kernel_pow _ (hb i) _ g.property, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  change (fun i => b i g.val) ∈ _
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)

namespace RealizedDegree

variable {s : Finset Index} {R : RowTheory (group s) ℚ_[2]}
  {A : Extensions (group s) R} (D : RealizedDegree s w R A)

/-- The unit representative at the actual common conductor. -/
def root (a : (ZMod (level s))ˣ) : Cube.Point (level s) :=
  ⟨level s, level_pos s, dvd_refl _, a.val, by
    have h : 4 ≤ level s := Nat.le_of_dvd (level_pos s) (dvd_mul_right 4 _)
    have : Nontrivial (ZMod (level s)) := ZMod.nontrivial_iff.mpr (by omega)
    exact a.ne_zero⟩

/-- The Hodge reading of a representative is the exact numerical projected value. -/
theorem root_hodge (hw : 1 < w) (a x : (ZMod (level s))ˣ) :
    hodgePart w ((root a).value w x) = projected w (a.val * x.val) := by
  change hodgePart w (Cube.period w
    (ZMod.stdAddChar (a.val * (ZMod.unitsMap (dvd_refl (level s)) x).val))) = _
  rw [ZMod.unitsMap_self, MonoidHom.id_apply, Cube.period_eq _ hw, projected_hodge hw]
  rfl

/-- The normalized arithmetic entry of the original common-level representative. -/
def commonEntry (a : (ZMod (level s))ˣ) := (D.pair (root a)).diagram.b

variable [Fintype I]

/-- Integral comparison on these entries with explicit numerical Hodge columns. -/
theorem commonSource (a : I → (ZMod (level s))ˣ) (hw : 1 < w) :
    Nonempty (IntegralSource (group s) w (fun i => D.commonEntry (a i))
      (fun i (x : (ZMod (level s))ˣ) => projected w ((a i).val * x.val))) := by
  have h := D.realization.source hw (fun i => (D.compatible (root (a i))).motive)
    (fun i => D.commonEntry (a i)) (fun i x => (root (a i)).value w x)
    (fun i => (D.compatible (root (a i))).twist)
    (fun i => (D.compatible (root (a i))).reading hw)
  simpa only [root_hodge hw] using h

/-- Every list of representatives modulo sign has full dyadic rank on
the cyclotomic kernel. -/
theorem commonKernel (a : I → (ZMod (level s))ˣ) (hi : Function.Injective a)
    (ha : ∀ i j, a i ≠ -a j) (hw : 1 < w) :
    Submodule.span ℚ_[2] (Set.range fun g : {g : group s // tate g.val = 1} =>
      fun i => D.commonEntry (a i) g.val) = ⊤ := by
  obtain ⟨U⟩ := D.commonSource a hw
  exact U.kernel_rank ((Distribution.representatives a hi ha hw).restrict_scalars' ℚ)
    (fun i => (D.pair (root (a i))).diagram.comp) (by omega) (group_finite s)

/-- Full common-conductor rank also after any finite field enlargement. -/
theorem commonExtension (a : I → (ZMod (level s))ˣ) (hi : Function.Injective a)
    (ha : ∀ i j, a i ≠ -a j) (hw : 1 < w) (h : J ≤ group s) (hj : J.index ≠ 0) :
    Submodule.span ℚ_[2] (Set.range fun g : {g : J // tate g.val = 1} =>
      fun i => D.commonEntry (a i) (Subgroup.inclusion h g.val)) = ⊤ := by
  simpa only [zero_mul, sub_zero, add_zero] using
    kernel_restrict (fun i => D.commonEntry (a i))
      (fun i => (D.pair (root (a i))).diagram.comp) h hj (fun _ => 0)
      (D.commonKernel a hi ha hw)

end RealizedDegree


end OddZeta.V3.Character

#lint+ docBlameThm

