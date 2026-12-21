module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionPowers
import Mathlib.Tactic.Abel

/-! # Polynomial visibility in a simultaneous unipotent image · v3.0.0

The actual group on the common pure kernel may have no nontrivial
elements fixing the old action. We work with the joint polynomial
identities throughout. Values attaining those identities are closed
under the lifted product and under scalar interpolation of their
integer powers.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {Γ K A X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]

/-- The first and central coordinates of multiplication on the pure kernel. -/
structure Law (N : Subgroup Γ) (x : Γ → X) (z : Γ → Z)
    (B : X →ₗ[K] X →ₗ[K] Z) : Prop where
  /-- The first coordinate is additive there. -/
  first : ∀ g ∈ N, ∀ h ∈ N, x (g*h) = x g + x h
  /-- The second coordinate includes the specified bilinear cross term. -/
  centre : ∀ g ∈ N, ∀ h ∈ N, z (g*h) = z g + z h + B (x g) (x h)

/-- A point satisfying all polynomial tests vanishing on the given joint image. -/
def Visible (K : Type) [Field K] {A X Z : Type} [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]
    (N : Subgroup Γ) (σ : Γ →* A) (x : Γ → X) (z : Γ → Z)
    (a : A) (v : X) (w : Z) : Prop :=
  ∀ f : A → X → Z → K, Test f → (∀ g ∈ N, f (σ g - 1) (x g) (z g) = 0) → f a v w = 0

variable {N : Subgroup Γ} {σ : Γ →* A} {x : Γ → X} {z : Γ → Z}
    {B : X →ₗ[K] X →ₗ[K] Z} {a b : A} {v y : X} {w u : Z}

namespace Law

/-- The identity fixes the initial first coordinates. -/
theorem first_one (h : Law N x z B) : x 1 = 0 := by
  have he := h.first 1 N.one_mem 1 N.one_mem
  rwa [one_mul, left_eq_add] at he

/-- The identity fixes the initial pole coordinates. -/
theorem centre_one (h : Law N x z B) : z 1 = 0 := by
  have he := h.centre 1 N.one_mem 1 N.one_mem
  rwa [one_mul, h.first_one, map_zero, add_zero, left_eq_add] at he

/-- The restrictions of the law to any smaller subgroup. -/
theorem restrict (h : Law N x z B) {L : Subgroup Γ} (hl : L ≤ N) : Law L x z B :=
  ⟨fun g hg k hk => h.first g (hl hg) k (hl hk),
    fun g hg k hk => h.centre g (hl hg) k (hl hk)⟩

end Law

namespace Visible

/-- Each actual point satisfies every vanishing test. -/
theorem actual {g : Γ} (hg : g ∈ N) :
    Visible K N σ x z (σ g-1) (x g) (z g) := fun _ _ h => h _ hg

/-- The initial point is visible. -/
theorem zero (h : Law N x z B) : Visible K N σ x z 0 0 0 := by
  simpa only [map_one, sub_self, h.first_one, h.centre_one] using
    (actual (K := K) (σ := σ) (x := x) (z := z) N.one_mem)

/-- Multiplication in the polynomial closure, in increment coordinates. -/
theorem mul (ha : Visible K N σ x z a v w) (hb : Visible K N σ x z b y u)
    (h : Law N x z B) :
    Visible K N σ x z (a+b+a*b) (v+y) (w+u+B v y) := by
  intro f hf hz
  apply ha (fun a' v' w' => f (a'+b+a'*b) (v'+y) (w'+u+B v' y))
  · intro A V W hA hV hW
    exact hf _ _ _ ((hA.add (.const _)).add (hA.mul (.const _))) (hV.add (.const _))
      ((hW.add (.const _)).add (hV.pair (.const _) B))
  intro g hg
  apply hb (fun b' y' u' => f ((σ g-1)+b'+(σ g-1)*b')
    (x g+y') (z g+u'+B (x g) y'))
  · intro A V W hA hV hW
    exact hf _ _ _ (((Curve.const _).add hA).add ((Curve.const _).mul hA))
      ((Curve.const _).add hV) (((Curve.const _).add hW).add (hV.map _))
  intro k hk
  have he : σ (g*k)-1 = (σ g-1)+(σ k-1)+(σ g-1)*(σ k-1) := by
    rw [map_mul, sub_mul, mul_sub, mul_one, one_mul]
    abel
  have ht := hz _ (N.mul_mem hg hk)
  rwa [he, h.first _ hg _ hk, h.centre _ hg _ hk] at ht

/-- All integer powers of a visible element remain visible. -/
theorem pow (ha : Visible K N σ x z a v w) (h : Law N x z B) (n : ℕ) :
    Visible K N σ x z ((1+a)^n - 1) (n • v) (n • w + n.choose 2 • B v v) := by
  induction n with
  | zero =>
    simpa only [pow_zero, sub_self, zero_smul, Nat.choose_zero_succ, add_zero]
      using (zero (σ := σ) h)
  | succ n ih =>
    have he : (1+a)^(n+1) - 1 = ((1+a)^n - 1)+a+((1+a)^n - 1)*a := by
      rw [pow_succ, mul_add, mul_one, sub_mul, one_mul]
      abel
    have hw : (n+1) • w + (n+1).choose 2 • B v v =
        (n • w + n.choose 2 • B v v)+w+B (n • v) v := by
      rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_smul n (n.choose 2), succ_nsmul,
        map_nsmul, LinearMap.smul_apply]
      abel
    rw [he, hw, succ_nsmul]
    exact ih.mul ha h

/-- A nilpotent old increment lets us interpolate the whole lifted
power curve, including the quadratic central correction. -/
theorem scale [CharZero K] (ha : Visible K N σ x z a v w) (h : Law N x z B)
    {m : ℕ} (hn : a^(m+1) = 0) (t : K) :
    Visible K N σ x z (rise m a t) (t • v) (t • w + bin 2 t • B v v) := by
  intro f hf hz
  have hp := hf _ _ _ (rise_curve m a)
    (.smul Elliptic.ScalarCurve.param (.const v))
    ((Curve.smul Elliptic.ScalarCurve.param (.const w)).add (.smul (bin_curve 2) (.const (B v v))))
  apply hp.on_multiples one_ne_zero _ t
  intro n
  rw [mul_one, rise_nat hn, bin_nat, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul]
  exact ha.pow h n f hf hz

end Visible

end OddZeta.V3.Beta

#lint+ docBlameThm
