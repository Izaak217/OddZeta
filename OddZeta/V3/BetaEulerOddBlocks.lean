module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerSelected
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerOddBlocks · v3.0.0

Each unordered pair in even degree has one exchange relation
on the odd rotation orbits. Positive multiplicities cover fixed and
nonfixed diagonal orbits uniformly.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion.Selection

open Beta Set
open scoped Classical




variable {n : ℕ} {D : Type} [LinearOrder D]
variable {I : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

open Beta.Euler

/-- A nonempty fibre may contain repeated representatives. In
characteristic zero its positive multiplicity is invertible. -/
theorem recover_repeats {K A R : Type} [Field K] [Algebra K ℂ]
    (F : IntermediateField K ℂ) (S : Finset A) (c : A → R) (f : R → ℂ)
    (r : R) (hr : ∃ a ∈ S, c a = r)
    (hs : (∑ a ∈ S, f (c a)) ∈ F) (ho : ∀ a ∈ S, c a ≠ r → f (c a) ∈ F) :
    f r ∈ F := by
  let T := S.filter (fun a => c a = r)
  have hT : T.Nonempty := by
    obtain ⟨a,ha,he⟩ := hr
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,he⟩⟩
  have hu : (∑ a ∈ S, (f (c a) - if c a = r then f r else 0)) ∈ F := by
    apply F.sum_mem
    intro a ha
    by_cases he : c a = r
    · rw [ite_eq_left he,he,sub_self]
      exact F.zero_mem
    rw [ite_eq_right he,sub_zero]
    exact ho a ha he
  rw [Finset.sum_sub_distrib] at hu
  have h := F.sub_mem hs hu
  rw [sub_sub_cancel,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at h
  have hn : (T.card:ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hT).ne'
  have hv : (T.card:ℂ) * f r / T.card ∈ F := F.div_mem h (F.natCast_mem T.card)
  rwa [mul_div_cancel_left₀ _ hn] at hv

/-- The change of orientation modifies a pole entry only by an element
of the compact field. -/
theorem orient_difference (H : Ground B q t) (F : IntermediateField (compactField B q t) ℂ)
    (b : ArrayPole q J) : poleValue t b - value t (canonical b) ∈ F := by
  have hC (c : B) : algebraMap B ℂ c ∈ F :=
    F.algebraMap_mem (⟨_,(compactField B q t).algebraMap_mem c⟩ : compactField B q t)
  have hI (u : Address q J) : compactValue t u ∈ F :=
    F.algebraMap_mem (⟨_,generated_mem B (compactValue t) u⟩ : compactField B q t)
  unfold value
  rcases canonical_cases b with he|he
  · rw [he,sub_self]
    exact F.zero_mem
  rw [he]
  rcases b with ⟨i,j,l,k⟩
  change Beta.Euler.J k (t i j) (t i l) - Beta.Euler.J (Beta.opposite k) (t i l) (t i j) ∈ F
  rw [reciprocity k (H.interval i j) (H.interval i l)]
  apply F.add_mem (hC (H.constant i j l k))
  exact F.sum_mem (fun a _ => F.mul_mem (hC (Ground.coefficient H.roots k a))
    (F.mul_mem (hI ⟨i,j,Beta.opposite a⟩) (hI ⟨i,l,a⟩)))

/-- Any single odd orbit of a pair follows from all its other odd
orbits by reciprocity and the single-logarithm identity. -/
theorem recover_odd (H : Ground B q t) (F : IntermediateField (compactField B q t) ℂ)
    (m : EvenPair q J) (r : Orbit q J) (hr : r ∈ oddBlock m)
    (ho : ∀ a ∈ oddBlock m, a ≠ r → value t a ∈ F) : value t r ∈ F := by
  let S := oddRotations (q m.1)
  let c : Slot (q m.1) → Orbit q J := fun k => canonical (entry m k)
  refine recover_repeats F S c (value t) r hr ?_
    (fun k hk => ho _ ⟨k,hk,rfl⟩)
  have hs : ∑ k ∈ S, poleValue t (entry m k) ∈ F :=
    F.algebraMap_mem (⟨_,(compactField B q t).algebraMap_mem
      (H.oddSum m.1 m.2.val.1 m.2.val.2 m.2.property.2)⟩ : compactField B q t)
  have hd : ∑ k ∈ S, (poleValue t (entry m k) - value t (c k)) ∈ F :=
    F.sum_mem (fun k _ => orient_difference H F (entry m k))
  rw [Finset.sum_sub_distrib] at hd
  simpa only [sub_sub_cancel] using F.sub_mem hs hd

/-- The disjoint-block exchange system for the actual analytic array. -/
def system (H : Ground B q t) (hi : AlgebraicIndependent B (LevelMotion.readValues q t)) :
    Exchange (compactField B q t) (value t) (oddBlock (q := q) (J := J)) :=
  ⟨block_unique,missing H.level,missing_mem H.level,initial H hi,recover_odd H⟩


end OddZeta.V3.LevelMotion.Selection

#lint+ docBlameThm
