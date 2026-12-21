module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterDiagramFaces

/-! # Intersection maps for the actual reset morphisms · v3.0.0

The inverse image of a face has two labelled components. Every
intersection is carried by the reset to the intersection labelled by
the collapsed list. Both labels, if retained in a sublist of the
ordered boundary, are adjacent. This gives cancellation for every
intersection group, including a proper sublist of the full boundary.
-/

@[expose] public section

namespace OddZeta.V3.Character.Cube.Suspension.Faces

variable {K I Y : Type} [Field K] {f : I → Y → K}

/-- Vanishing of one of the two labelled components of the suspended boundary. -/
def component (b : I × Bool) (x : Space f) : Prop :=
  if b.2 then x.v b.1 = 0 else x.u b.1 = 0

/-- The intersection of the indicated components, including the whole
suspension when the list is empty. -/
abbrev Intersection (f : I → Y → K) (l : List (I × Bool)) :=
  {x : Space f // ∀ b ∈ l, component b x}

/-- Inclusion between two intersections. -/
def inclusion {s t : List (I × Bool)} (h : s ⊆ t) (x : Intersection f t) :
    Intersection f s :=
  ⟨x.val, fun b hb => x.property b (h hb)⟩

variable [DecidableEq I]

/-- The two labels above the chosen face have the same target component.
All other labels are preserved. -/
theorem reset_component (i : I) (x : Space f) (b : I × Bool) (hb : component b x) :
    component (collapse i b) (reset i x) := by
  rcases b with ⟨j,e⟩
  by_cases h : j = i
  · subst j
    have hz : x.u i = 0 ∨ x.v i = 0 := by
      cases e
      · exact Or.inl hb
      · exact Or.inr hb
    rw [show collapse i (i,e) = (i,true) from ite_eq_left rfl]
    exact (reset_labels i x hz).2
  · cases e <;> simpa [component, collapse, reset, h] using hb

/-- Actual reset between intersection groups. -/
def onIntersection (i : I) (l : List (I × Bool)) (x : Intersection f l) :
    Intersection f (l.map (collapse i)) := by
  refine ⟨reset i x.val, ?_⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact reset_component i x.val a (x.property _ ha)

/-- The square with inclusion of intersections commutes pointwise. -/
theorem reset_inclusion (i : I) {s t : List (I × Bool)} (h : s ⊆ t) (x : Intersection f t) :
    onIntersection i s (inclusion h x) =
      inclusion (List.map_subset _ h) (onIntersection i t x) := rfl

omit [DecidableEq I] in
/-- A label in an ordered block lies above a member of the original list. -/
theorem first_mem {l : List I} {b : I × Bool} (h : b ∈ ordered l) : b.1 ∈ l := by
  obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> exact hi

omit [DecidableEq I] in
/-- Adjacency persists on every selected intersection, even if many
other components of the boundary have been dropped. -/
theorem adjacent {l s : List I} {t : List (I × Bool)} {i : I}
    (hl : (l ++ i::s).Nodup) (ht : t.Sublist (ordered (l ++ i::s)))
    (hu : (i,false) ∈ t) (hv : (i,true) ∈ t) :
    ∃ a b, t = a ++ (i,false)::(i,true)::b := by
  have hileft : i ∉ l := fun h =>
    (List.nodup_append.mp hl).2.2 i h i List.mem_cons_self rfl
  have hiright : i ∉ s := (List.nodup_cons.mp (List.nodup_append.mp hl).2.1).1
  rw [show ordered (l ++ i::s) = ordered l ++ (i,false)::(i,true)::ordered s by
    simp [ordered]] at ht
  obtain ⟨a,b,rfl,ha,hb⟩ := List.sublist_append_iff.mp ht
  have hu' := (List.mem_append.mp hu).resolve_left fun h => hileft (first_mem (ha.subset h))
  have hv' := (List.mem_append.mp hv).resolve_left fun h => hileft (first_mem (ha.subset h))
  rcases List.sublist_cons_iff.mp hb with h | ⟨c,rfl,hc⟩
  · have hbad := h.subset hu'
    rw [List.mem_cons] at hbad
    exact (hiright (first_mem (hbad.resolve_left (by simp)))).elim
  · have hvc : (i,true) ∈ c := (List.mem_cons.mp hv').resolve_left (by simp)
    rcases List.sublist_cons_iff.mp hc with h | ⟨e,rfl,_⟩
    · exact (hiright (first_mem (h.subset hvc))).elim
    · exact ⟨a,e,rfl⟩

/-- The cochain image and its differential vanish on each intersection
containing the two components identified by the reset. -/
theorem sublist_cancellation {A B : Diagram (I × Bool)} (i : I)
    (Q : A.Map B (collapse i)) {c : B.Cochain} (hc : B.Normal c)
    {l s : List I} {t : List (I × Bool)}
    (hl : (l ++ i::s).Nodup) (ht : t.Sublist (ordered (l ++ i::s)))
    (hu : (i,false) ∈ t) (hv : (i,true) ∈ t) :
    Q.cochain c t = 0 ∧ A.d (Q.cochain c) t = 0 := by
  obtain ⟨a,b,rfl⟩ := adjacent hl ht hu hv
  exact Diagram.Map.cancellation i Q hc a b

end OddZeta.V3.Character.Cube.Suspension.Faces

#lint+ docBlameThm
