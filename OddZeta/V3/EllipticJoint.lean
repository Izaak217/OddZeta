module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticCentralSpan
public import OddZeta.V3.EllipticPolynomial

/-! # Joint arithmetic orbit of the marked elliptic period rows · v3.0.0

## Coordinates and interfaces

* `Mat K` stores the two marked columns `((X,Z),(Y,W))`. The absolute
  matrices are `fun i => point (ρ i g)`. Polynomial dependence on them
  is expressed by `Regular`, with coordinate constructors `X`, `Y`, `Z`, `W`.
* `Block K J` has the two first displacement entries `x i j` for the
  path to point `j` on curve `i`, taken once. Their polynomial tests
  are `LineTest.first` and `LineTest.second`.
* `Centre K J` has one normalized pole displacement `z i ⟨(j,k),h⟩`
  when `h : j ≤ k`. Here `j` specifies the path and `k` the pole pair.
  Its coordinate tests are `LineTest.entry`. Repeated or omitted
  occurrences in a polynomial need no additional arithmetic motion.
* `Crossed` governs the first displacement and `Lifted` the central
  displacement under left multiplication by an absolute kernel element.
  The invariant outputs `Elementary` and `translations = ⊤` concern the
  same arithmetic subgroup. They are supplied by `motions` or the
  division-point version `arithmetic_motions` in `EllipticLombardo`.
* `joint_density` first varies the pure central lifts, then the first
  displacements, then the compact matrices, in a single scalar relation.
  The base subgroup can be any finite-index restriction of the original
  group intersected with the kernel of a solvable representation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

variable {Γ K I : Type} [Group Γ] [Field K] [CharZero K] [Fintype I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]
    {ρ : Action Γ K I} {c : Γ → Block K J} {z : Γ → Centre K J} {L : Subgroup Γ}

/-- Simultaneous specialization on the full product of the special linear
groups, the path vectors, and the normalized triangular pole coordinates. -/
theorem joint_density (hc : Crossed ρ c) (hz : Lifted ρ c z) (he : Elementary ρ L)
    (ht : translations ρ c L = ⊤) {f : (I → Mat K) → Block K J → Centre K J → K}
    (hm : ∀ x u, Regular (fun M => f M x u))
    (hp : ∀ M u, LineTest K (fun x => f M x u)) (hq : ∀ M x, LineTest K (f M x))
    (h : ∀ g ∈ L, f (fun i => point (ρ i g)) (c g) (z g) = 0)
    (M : I → Mat K) (hd : ∀ i, det (M i) = 1) (x : Block K J) (u : Centre K J) :
    f M x u = 0 := by
  refine affine_density hc he ht (f := fun A y => f A y u)
    (fun y => hm y u) (fun A => hp A u) ?_ M hd x
  intro g hg
  have hs := (hq (fun i => point (ρ i g)) (c g)).shift (z g)
  have ha (a : Γ) (hl : a ∈ L) (hh : a ∈ kernel ρ) (h0 : c a = 0) :
      f (fun i => point (ρ i g)) (c g) (z g + z a) = 0 := by
    have hb := h (a*g) (L.mul_mem hl hg)
    have hi (i : I) : ρ i (a*g) = ρ i g := by
      rw [map_mul, (mem_kernel ρ).mp hh, one_mul]
    simpa only [hi, hc.add hh, h0, zero_add, hz.add hh h0, add_comm (z a)] using hb
  simpa only [add_sub_cancel] using central_density hc hz ht hs ha (u - z g)

/-- Specialization over a solvable coefficient image and an arbitrary
further finite extension of the ground field. -/
theorem joint_solvable (hc : Crossed ρ c) (hz : Lifted ρ c z)
    (ho : OpenImage ρ) (hi : KummerIndependent ρ c)
    {S : Type} [Group S] [Group.IsSolvable S] (σ : Γ →* S)
    (H : Subgroup Γ) (hh : H.index ≠ 0)
    {f : (I → Mat K) → Block K J → Centre K J → K}
    (hm : ∀ x u, Regular (fun M => f M x u))
    (hp : ∀ M u, LineTest K (fun x => f M x u)) (hq : ∀ M x, LineTest K (f M x))
    (h : ∀ g ∈ σ.ker ⊓ H, f (fun i => point (ρ i g)) (c g) (z g) = 0)
    (M : I → Mat K) (hd : ∀ i, det (M i) = 1) (x : Block K J) (u : Centre K J) :
    f M x u = 0 := by
  obtain ⟨he,ht⟩ := motions hc ho hi σ H hh
  exact joint_density hc hz he ht hm hp hq h M hd x u

end OddZeta.V3.Elliptic

#lint+ docBlameThm
