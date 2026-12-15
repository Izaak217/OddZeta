module

import Batteries.Tactic.Lint
public import OddZeta.RaysMesh
public import OddZeta.RaysCover
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysCoding · v0.3.1

Encode every mesh point as an integral row and one small residue shift.
The error of this encoding is controlled by a covering estimate.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


namespace Mesh

variable {ι : Type} {q : ℕ} {d : Option ι → ℕ} {α : ι → ℝ}
  {v : (Option ι → Fin q) → Option ι → ℤ}

/-- Distinct residues still distinguish the output after translation by multiples of q. -/
theorem residue_eq {m : ℕ} (hm : 0 < m) {a b : ℤ}
    (ha : (m:ℤ) ∣ a) (hb : (m:ℤ) ∣ b) {i j : Fin q}
    (he : (q:ℤ)*a - m*(i.val:ℤ) = (q:ℤ)*b - m*(j.val:ℤ)) : i = j := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  have hh : (j.val:ℤ) ≡ i.val [ZMOD q] := by
    refine Int.modEq_iff_dvd.mpr ⟨a-b,?_⟩
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=ℤ) |>.mpr hm.ne')
    linarith only [he]
  change (j.val:ℤ) % q = (i.val:ℤ) % q at hh
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)] at hh
  exact Fin.ext (by exact_mod_cast hh.symm)

/-- Every integer decomposes as a multiple of q minus a least residue. -/
theorem residue_exists (hq : 0 < q) (a : ℤ) :
    ∃ i : Fin q, ∃ b : ℤ, (q:ℤ)*b - i.val = a := by
  have hp : (0:ℤ) < q := by exact_mod_cast hq
  have hn := Int.emod_nonneg (-a) hp.ne'
  have ht := Int.emod_lt_of_pos (-a) hp
  refine ⟨⟨((-a) % q).toNat,by omega⟩,-((-a) / q),?_⟩
  simp only [Int.toNat_of_nonneg hn,mul_neg]
  linarith only [Int.emod_add_mul_ediv (-a) q]

/-- A full set of representatives for the lattice modulo its q-fold dilation. -/
def sample (d : Option ι → ℕ) (t : Option ι → Fin q) (l : Option ι) : ℤ :=
  (d l:ℤ) * (t l).val

/-- The row translated by its chosen residue correction and dilated by q. -/
def encode (d : Option ι → ℕ) (v : (Option ι → Fin q) → Option ι → ℤ)
    (p : (Option ι → Fin q) × (Option ι → ℤ)) (l : Option ι) : ℤ :=
  (q:ℤ)*(p.2 l + v p.1 l) - sample d p.1 l

/-- Encoded rows remain on the divisibility lattice. -/
theorem encode_dvd (hv : ∀ t l, (d l:ℤ) ∣ v t l) {x : Option ι → ℤ}
    (hx : ∀ l, (d l:ℤ) ∣ x l) (t : Option ι → Fin q) (l : Option ι) :
    (d l:ℤ) ∣ encode d v (t,x) l :=
  dvd_sub (dvd_mul_of_dvd_right (dvd_add (hx l) (hv t l)) _) (dvd_mul_right _ _)

/-- Unique recovery of both a residue vector and the untranslated lattice row. -/
theorem encode_injective (hd : ∀ l, 0 < d l) (hq : 0 < q)
    (hv : ∀ t l, (d l:ℤ) ∣ v t l) {x y : Option ι → ℤ}
    (hx : ∀ l, (d l:ℤ) ∣ x l) (hy : ∀ l, (d l:ℤ) ∣ y l)
    {t s : Option ι → Fin q} (he : encode d v (t,x) = encode d v (s,y)) :
    (t,x) = (s,y) := by
  have ht : t = s := funext fun l =>
    residue_eq (hd l) (dvd_add (hx l) (hv t l)) (dvd_add (hy l) (hv s l)) (congrFun he l)
  subst s
  have he' : x = y := by
    funext l
    have h := congrFun he l
    simp only [encode,sub_left_inj] at h
    exact add_right_cancel (mul_left_cancel₀ (Nat.cast_ne_zero (R:=ℤ) |>.mpr hq.ne') h)
  rw [he']

/-- Every mesh point has a representation by some residue and row. -/
theorem encode_onto (hq : 0 < q) (hv : ∀ t l, (d l:ℤ) ∣ v t l)
    {z : Option ι → ℤ} (hz : ∀ l, (d l:ℤ) ∣ z l) :
    ∃ t x, (∀ l, (d l:ℤ) ∣ x l) ∧ encode d v (t,x) = z := by
  choose a ha using hz
  choose t b hb using fun l => residue_exists hq (a l)
  refine ⟨t,fun l => (d l:ℤ)*b l - v t l,fun l => dvd_sub (dvd_mul_right _ _) (hv t l),?_⟩
  funext l
  simp only [encode,sample,sub_add_cancel,ha,← hb]
  ring

/-- Real displacement of the mesh point in the linear forms. -/
theorem encode_linear (hq : 0 < q) (α : ι → ℝ) (d : Option ι → ℕ)
    (v : (Option ι → Fin q) → Option ι → ℤ) (t : Option ι → Fin q)
    (x : Option ι → ℤ) (l : Option ι) :
    linear α (encode d v (t,x)) l = (q:ℝ)*(linear α x l +
      (linear α (v t) l - linear α (sample d t) l/q)) := by
  cases l <;> simp only [linear,Option.elim_none,Option.elim_some,encode,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_add] <;> field_simp <;> ring

/-- Choose one displacement for every residue by covering the translated box. -/
theorem corrections {D L : ℕ} {P : ι → ℕ} {r : Option ι → ℝ}
    (hc : Covers α D P L r) (q : ℕ) :
    ∃ v : (Option ι → Fin q) → Option ι → ℤ,
      (∀ t, dividesRow D P (v t)) ∧ ∀ t l,
        |linear α (v t) l - linear α (sample (fun j => j.elim D P) t) l / q| ≤ r l / L := by
  choose v hv he using fun t : Option ι → Fin q =>
    hc (fun l => linear α (sample (fun j => j.elim D P) t) l / q)
  exact ⟨v,hv,he⟩

/-- Use enough formal subdivisions that each integer endpoint error
fits inside one additional covering radius. -/
theorem fine [Fintype ι] (d : Option ι → ℕ) {L : ℕ} {r : Option ι → ℝ}
    (hr : ∀ l, 0 < r l) (hL : 0 < L) :
    ∃ q : ℕ, 0 < q ∧ ∀ l, (d l:ℝ) ≤ q*(r l / L) := by
  have ht : ∀ᶠ q : ℕ in atTop, ∀ l, (d l:ℝ) ≤ q*(r l / L) := by
    apply eventually_all.mpr
    intro l
    have hp := div_pos (hr l) (by positivity : (0:ℝ) < L)
    simp only [← div_le_iff₀ hp]
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  exact ((eventually_gt_atTop 0).and ht).exists

end Mesh

end OddZeta.GraphSieve
end

#lint+ docBlameThm
