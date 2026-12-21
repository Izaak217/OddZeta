module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterMarked

/-! # Uniqueness of the top Tate line across realizations · v3.0.0

On the twisted torus quotient the powers of the Tate parameter separate
the same line as the geometric power map. The argument uses the graded
action on the face sequence and its compatibility with the power map.
In the Hodge realization a vector at the highest Hodge level is likewise
determined by its top coordinate. Both calculations allow for a scalar
in the marking of a purity isomorphism.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

namespace Filtered

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ}
  (A : Filtered K V d) (B : Filtered K W d)

/-- The geometric projector commutes with every intertwining comparison. -/
theorem natural (f : V →ₗ[K] W) (he : A.val = B.val)
    (hp : ∀ v, f (A.P v) = B.P (f v)) (v : V) :
    f (A.projector v) = B.projector (f v) := by
  rw [projector, projector, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, numerator_natural _ _ f hp, denominator, denominator, he]

/-- A scalar ambiguity on the entire top quotient gives precisely that
scalar on the projected generator. -/
theorem generator_scale (f : V →ₗ[K] W) (he : A.val = B.val)
    (hp : ∀ v, f (A.P v) = B.P (f v)) (r : K)
    (ht : ∀ v, B.top (f v) = r * A.top v) :
    f A.generator = r • B.generator := by
  have hg : A.projector A.generator = A.generator := A.idempotent _
  rw [← hg, A.natural B f he hp, B.image, ht, A.generator_top, mul_one]

/-- Two commuting actions with the same top functional and simple top
eigenvalues pick exactly the same idempotent. -/
theorem same (C : Filtered K V d) (he : A.top = C.top)
    (hp : ∀ v, C.P (A.P v) = A.P (C.P v)) : A.projector = C.projector := by
  have ht (v : V) : A.top (C.P v) = C.val d * A.top v := by rw [he, C.top_action]
  have hh := C.fixed (A.generator_action C.P _ hp ht)
  have hg : A.generator = C.generator := by
    rw [← hh, C.image, ← he, A.generator_top, one_smul]
  apply LinearMap.ext
  intro x
  rw [A.image, C.image, hg, he]

end Filtered

variable {H : Subgroup Gamma} {N d : ℕ}

/-- The action on each torus pair has the extra Tate twist from the residue. -/
structure TateTower (H : Subgroup Gamma) (T : FaceTower ℚ_[2] N) where
  /-- Arithmetic action, after twisting. -/
  act : ∀ d, H → Module.End ℚ_[2] (T.V d)
  /-- Naturality for attachment of the last face. -/
  natural : ∀ d g x, act (d+1) g (T.attach d x) = T.attach d (act d g x)
  /-- Ordered product marking with its extra Tate generator. -/
  top : ∀ d g v, T.top d (act d g v) = tate g.val ^ (d+1) * T.top d v
  /-- Commutation with the geometric power endomorphism. -/
  commute : ∀ d g v, act d g (T.P d v) = T.P d (act d g v)

namespace TateTower

variable {T : FaceTower ℚ_[2] N} (U : TateTower H T)

/-- At every level the graded arithmetic scalar follows from the lower face maps. -/
theorem lower (d q : ℕ) (hq : q ≤ d) (g : H) (v : T.V d) (hv : v ∈ T.stage d (q+1)) :
    U.act d g v - tate g.val ^ (q+1) • v ∈ T.stage d q := by
  induction d generalizing q with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hq
    rw [← T.ker, LinearMap.mem_ker, map_sub, map_smul, U.top, smul_eq_mul, sub_self]
  | succ d ih =>
    rcases eq_or_lt_of_le hq with he | he
    · subst q
      rw [← T.ker, LinearMap.mem_ker, map_sub, map_smul, U.top, smul_eq_mul, sub_self]
    · rw [FaceTower.stage, ite_eq_left (Nat.succ_le_of_lt he)] at hv
      obtain ⟨x,hx,rfl⟩ := hv
      rw [FaceTower.stage, ite_eq_left hq, U.natural, ← map_smul, ← map_sub]
      exact Submodule.mem_map_of_mem (ih q (Nat.le_of_lt_succ he) x hx)

/-- A single arithmetic element separates all the Tate powers over every
group of finite index. -/
theorem separating (hf : H.index ≠ 0) :
    ∃ g : H, Function.Injective (fun n : ℕ => tate g.val ^ n) := by
  obtain ⟨g,hg⟩ := tate_infinite
  obtain ⟨k,hk,_,hm⟩ := H.exists_pow_mem_of_index_ne_zero hf g
  refine ⟨⟨g^k,hm⟩,?_⟩
  intro i j he
  change tate (g^k)^i = tate (g^k)^j at he
  simp only [map_pow, ← pow_mul] at he
  exact Nat.eq_of_mul_eq_mul_left hk (hg he)

/-- Filtration with arithmetic scalars, including the Tate twist. -/
def arithmetic (d : ℕ) (g : H) (hg : Function.Injective (fun n : ℕ => tate g.val ^ n)) :
    Filtered ℚ_[2] (T.V d) d where
  P := U.act d g
  val q := tate g.val ^ (q+1)
  distinct := fun _ hi h => hi.ne' (Nat.succ.inj (hg h))
  step := T.stage d
  start := T.start d
  finish := T.finish d
  lower := fun q h => U.lower d q h g
  top := T.top d
  ker := T.ker d
  onto := T.onto d

/-- Arithmetic interpolation gives the same projector as geometric interpolation. -/
theorem project (hN : 0 < N) (d : ℕ) (g : H)
    (hg : Function.Injective (fun n : ℕ => tate g.val ^ n)) :
    (T.filtered hN d).projector = (U.arithmetic d g hg).projector :=
  (T.filtered hN d).same _ rfl (U.commute d g)

/-- The top Tate eigenspace is exactly the geometrically marked line. -/
theorem unique (hN : 0 < N) (hf : H.index ≠ 0) (v : T.V d) :
    (∀ g, U.act d g v = tate g.val ^ (d+1) • v) ↔
      v = T.top d v • (T.filtered hN d).generator := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := separating hf
    have hv : (T.filtered hN d).projector v = v := by
      rw [U.project hN d g hg]
      exact (U.arithmetic d g hg).fixed (h g)
    exact hv.symm.trans ((T.filtered hN d).image v)
  · intro h g
    have he := (T.filtered hN d).generator_action (U.act d g) (tate g.val ^ (d+1))
      (U.commute d g) (U.top d g)
    conv_lhs => rw [h, map_smul, he, smul_comm]
    exact congrArg (fun x => tate g.val ^ (d+1) • x) h.symm

end TateTower

namespace Hodge

variable {D : Localization ℂ N d} (P : Hodge D)

/-- At the highest Hodge level the ordered quotient is injective. -/
theorem unique {v v' : D.tower.V d} (hv : v ∈ P.F d) (hv' : v' ∈ P.F d)
    (he : D.tower.top d v = D.tower.top d v') : v = v' :=
  sub_eq_zero.mp (P.bound_at d le_rfl _ ((P.F d).sub_mem hv hv') (by rw [map_sub, he, sub_self]))

/-- Every vector of the top Hodge type is a scalar multiple of the
same marked generator, including a change of purity normalization. -/
theorem top_line (hN : 0 < N) (v : D.tower.V d) (hv : v ∈ P.F d) :
    v = D.tower.top d v • (D.tower.filtered hN d).generator := by
  let A := D.tower.filtered hN d
  have hm (k : ℕ) (u : D.tower.V d) (hu : u ∈ P.F d) :
      numerator A.P A.val k u ∈ P.F d := by
    induction k generalizing u with
    | zero => exact hu
    | succ k ih =>
      rw [numerator_succ]
      exact ih _ ((P.F d).sub_mem (P.stable u hu) ((P.F d).smul_mem _ hu))
  have hp : A.projector v ∈ P.F d := (P.F d).smul_mem _ (hm d v hv)
  exact (P.unique hv hp (A.top_projector v).symm).trans (A.image v)

end Hodge


end OddZeta.V3.Character.Cube

#lint+ docBlameThm
