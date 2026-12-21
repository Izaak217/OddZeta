module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticScalars

/-! # Base change of the joint arithmetic motion hypotheses · v3.0.0

Any relation among extended Kummer classes still vanishes on the
original kernel. Testing the resulting covector on the horizontal
matrix units over the original field already recovers all of its
coefficients over the extension.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

namespace Scalars

variable {Γ K F I : Type} [Group Γ] [Field K] [Field F] {J : I → Type}
    (φ : K →+* F) {ρ : Action Γ K I} {c : Γ → Block K J}

/-- The compact kernel is unchanged by an embedding of fields. -/
theorem kernel_iff {g : Γ} : g ∈ kernel (action φ ρ) ↔ g ∈ kernel ρ := by
  rw [mem_kernel, mem_kernel]
  constructor
  · intro h i
    apply LinearEquiv.ext
    intro x
    apply vec_injective φ
    rw [← group_apply]
    have he : group φ (ρ i g) = 1 := h i
    rw [he]
    rfl
  · intro h i
    change group φ (ρ i g) = 1
    rw [h, map_one]

/-- The original common scalar and isolated transvections suffice over the extension. -/
theorem openImage (ho : OpenImage ρ) : OpenImage (action φ ρ) := by
  constructor
  · obtain ⟨g,a,ha,hv⟩ := ho.center
    refine ⟨g, φ a, by simpa using (φ.injective.ne ha), ?_⟩
    intro i v
    have he : (group φ (ρ i g)).toLinearMap = φ a • (1 : Module.End F (V F)) := by
      apply end_ext φ
      intro x
      change group φ (ρ i g) (vec φ x) = φ a • vec φ x
      rw [group_apply, hv, vec_smul]
    exact DFunLike.congr_fun he v
  · intro i
    obtain ⟨g,a,ha,hv⟩ := ho.upper i
    refine ⟨g, φ a, by simpa using (φ.injective.ne ha), ?_, ?_⟩
    · have he : (group φ (ρ i g)).toLinearMap = (up (φ a)).toLinearMap := by
        apply end_ext φ
        intro x
        change group φ (ρ i g) (vec φ x) = up (φ a) (vec φ x)
        rw [group_apply, hv.1]
        simp [vec]
      exact DFunLike.congr_fun he
    · intro k hk
      change group φ (ρ k g) = 1
      rw [hv.2 k hk, map_one]
  · intro i
    obtain ⟨g,a,ha,hv⟩ := ho.lower i
    refine ⟨g, φ a, by simpa using (φ.injective.ne ha), ?_, ?_⟩
    · have he : (group φ (ρ i g)).toLinearMap = (down (φ a)).toLinearMap := by
        apply end_ext φ
        intro x
        change group φ (ρ i g) (vec φ x) = down (φ a) (vec φ x)
        rw [group_apply, hv.1]
        simp [vec]
      exact DFunLike.congr_fun he
    · intro k hk
      change group φ (ρ k g) = 1
      rw [hv.2 k hk, map_one]

/-- The compact affine law commutes with base change. -/
theorem crossed (hc : Crossed ρ c) : Crossed (action φ ρ) (paths φ ∘ c) := by
  intro g h i j
  change vec φ (c (g*h) i j) = vec φ (c g i j) + group φ (ρ i g) (vec φ (c h i j))
  rw [hc g h, map_add, group_apply]

/-- Independence of the classes after any coefficient extension. -/
theorem independent [∀ i, Fintype (J i)] (hc : Crossed ρ c) (ho : OpenImage ρ)
    (hi : KummerIndependent ρ c) :
    KummerIndependent (action φ ρ) (paths φ ∘ c) := by
  classical
  intro i b v hv
  have he (x : Block K J) (hx : x ∈ translations ρ c ⊤) :
      ∑ j, b j * φ (x i j).1 = 0 := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨⟨g,hg,_⟩,rfl⟩ := h
      have hh := hv g
      rw [(mem_kernel _).mp ((kernel_iff φ).mpr hg) i] at hh
      have hh' : combination (paths φ ∘ c) i b g = 0 := hh.trans (sub_self v)
      have h' := congrArg Prod.fst hh'
      rw [combination, Prod.fst_sum] at h'
      exact h'
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, Prod.fst_add, map_add, mul_add, Finset.sum_add_distrib, hx, hy,
        add_zero]
    | smul a x _ hx =>
      simp only [Pi.smul_apply, Prod.smul_fst, smul_eq_mul, map_mul]
      simp_rw [mul_left_comm _ (φ a)]
      rw [← Finset.mul_sum, hx, mul_zero]
  funext j
  have hh := he _ (kernel_horizontal hc ho hi i (Pi.single j 1))
  rw [Finset.sum_eq_single j] at hh
  · simpa only [horizontal_here, Pi.single_eq_same, map_one, mul_one, Pi.zero_apply] using hh
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

/-- The normalized central law is also preserved. -/
theorem lifted [∀ i, LinearOrder (J i)] {z : Γ → Centre K J}
    (hz : Lifted ρ c z) : Lifted (action φ ρ) (paths φ ∘ c) (centre φ ∘ z) := by
  intro h hh g
  funext i b
  simp only [Function.comp_apply, hz h ((kernel_iff φ).mp hh) g, centre, Pi.add_apply,
    map_add, cross, Period.cross, Period.area, paths, vec, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, map_sub, map_mul]

end Scalars

end OddZeta.V3.Elliptic

#lint+ docBlameThm
