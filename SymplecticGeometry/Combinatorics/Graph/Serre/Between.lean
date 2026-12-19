/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Iso
public import TauCeti.Combinatorics.Graph.Serre.Induce

/-!
# Betweenness in Serre graphs

Two vertices `a` and `b` joined by a path have, at each distance `n` up to the distance between
them, a vertex between them at distance `n` from `a`. In an acyclic graph, two such vertices at
consecutive distances are the source and the target of a dart crossed from `a` to `b`; so the
vertices between `a` and `b`, ordered by their distance from `a`, run along the path from `a` to
`b`.

Reduced paths between vertices of a convex set lift to the subgraph induced on the set, which
keeps their distances (Tau Ceti's `TauCeti.SerreGraph.IsConvex.dist_induce`), so betweenness and
crossings among them are the same in the induced subgraph as in the graph.

An isomorphism `φ : Γ.Iso Δ` of Serre graphs carries paths to paths of the same length, and its
inverse does too. So two vertices are joined by a path exactly when their images are, the distance
between the images is the distance between the vertices, and `φ` preserves the relations
`TauCeti.SerreGraph.IsBetween` and `TauCeti.SerreGraph.Crosses`.

The equality of distances generalizes Tau Ceti's `TauCeti.SerreGraph.Aut.dist_smul` from
automorphisms to isomorphisms between two graphs, with the same proof.

## Main results

* `TauCeti.SerreGraph.exists_isBetween_and_dist_eq`: between two joined vertices there is a vertex
  at each distance from the first, up to the distance between them.
* `TauCeti.SerreGraph.IsBetween.trans_left_right`: if `x` lies between `a` and `b`, and `m` between
  `a` and `x`, then `x` lies between `m` and `b`.
* `TauCeti.SerreGraph.crosses_src_tgt`: a dart that is not a loop is crossed from its source to
  its target.
* `TauCeti.SerreGraph.IsAcyclic.exists_crosses_of_dist_eq_succ`: in an acyclic graph, vertices
  between `a` and `b` at consecutive distances from `a` are joined by a dart crossed from `a` to
  `b`.
* `TauCeti.SerreGraph.IsConvex.isBetween_induce_iff`,
  `TauCeti.SerreGraph.IsConvex.crosses_induce_iff`: the subgraph induced on a convex set has the
  betweenness and the crossings of the ambient graph.
* `TauCeti.SerreGraph.Iso.dist_equivV`: an isomorphism preserves distances.
* `TauCeti.SerreGraph.Iso.isBetween_equivV_iff`: an isomorphism preserves betweenness.
* `TauCeti.SerreGraph.Iso.crosses_equivV_iff`: an isomorphism preserves crossings of darts.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.
-/

public section

namespace TauCeti.SerreGraph

variable {Γ : SerreGraph} {a b x y : Γ.V}

/-- **Vertices between two vertices at each distance.** If `a` and `b` are joined by a path, then
for each `n` up to the distance from `a` to `b` there is a vertex between `a` and `b` at distance
`n` from `a`. -/
theorem exists_isBetween_and_dist_eq (hab : Nonempty (Γ.Path a b)) {n : ℕ}
    (hn : n ≤ Γ.dist a b) : ∃ x, Γ.IsBetween a x b ∧ Γ.dist a x = n := by
  induction n with
  | zero => exact ⟨a, isBetween_left hab, (dist_eq_zero_iff ⟨.nil⟩).2 rfl⟩
  | succ n ih =>
    obtain ⟨x, hx, hxn⟩ := ih (by lia)
    obtain ⟨e, he, rfl⟩ := exists_crosses_of_isBetween hx (by rintro rfl; lia)
    exact ⟨Γ.tgt e, he.isBetween_tgt, by rw [he.dist_tgt, hxn]⟩

/-- If `x` lies between `a` and `b`, and `m` lies between `a` and `x`, then `x` lies between `m`
and `b`. -/
theorem IsBetween.trans_left_right {m : Γ.V} (h₁ : Γ.IsBetween a x b) (h₂ : Γ.IsBetween a m x) :
    Γ.IsBetween m x b := by
  refine isBetween_iff.2 ⟨h₂.nonempty_path_right, h₁.nonempty_path_right, ?_⟩
  have := h₁.dist_add_dist
  have := h₂.dist_add_dist
  have := dist_triangle h₂.nonempty_path_right h₁.nonempty_path_right
  have := dist_triangle h₂.nonempty_path_left
    ⟨h₂.nonempty_path_right.some.comp h₁.nonempty_path_right.some⟩
  lia

/-- **Consecutive vertices between two vertices of an acyclic graph.** If `x` and `y` lie between
`a` and `b`, and `y` is one step farther from `a` than `x`, then some dart crossed from `a` to `b`
goes from `x` to `y`. -/
theorem IsAcyclic.exists_crosses_of_dist_eq_succ (h : Γ.IsAcyclic) (hx : Γ.IsBetween a x b)
    (hy : Γ.IsBetween a y b) (hxy : Γ.dist a y = Γ.dist a x + 1) :
    ∃ e : Γ.E, Γ.Crosses a b e ∧ Γ.src e = x ∧ Γ.tgt e = y := by
  have hxb : x ≠ b := by
    rintro rfl
    have := hy.dist_add_dist
    lia
  obtain ⟨e, he, rfl⟩ := exists_crosses_of_isBetween hx hxb
  exact ⟨e, he, rfl, h.eq_of_isBetween_of_dist_eq he.isBetween_tgt hy (he.dist_tgt.trans hxy.symm)⟩

/-- A dart that is not a loop is crossed from its source to its target. -/
theorem crosses_src_tgt {e : Γ.E} (h : Γ.src e ≠ Γ.tgt e) : Γ.Crosses (Γ.src e) (Γ.tgt e) e := by
  have hp : Nonempty (Γ.Path (Γ.src e) (Γ.tgt e)) := ⟨(Γ.dart e).toPath⟩
  have h0 := mt (dist_eq_zero_iff hp).1 h
  have h1 := dist_src_tgt_le_one e
  exact crosses_iff.2 ⟨isBetween_left hp, isBetween_right hp, by rw [dist_self]; lia⟩


section Induce

variable {C : Set Γ.V}

/-- Two vertices of a convex set are joined by a path of the subgraph induced on the set exactly
when they are joined by a path of `Γ`. -/
theorem IsConvex.nonempty_induce_path_iff (hC : Γ.IsConvex C) {a b : (Γ.induce C).V} :
    Nonempty ((Γ.induce C).Path a b) ↔ Nonempty (Γ.Path a.val b.val) :=
  ⟨fun ⟨q⟩ ↦ ⟨(Γ.induceInclusion C).toPrefunctor.mapPath q⟩,
    fun ⟨p⟩ ↦ ⟨(hC.exists_induce_path _ (Path.isReduced_reduce Γ p)).choose⟩⟩

/-- **Betweenness in a convex set.** For vertices of a convex set, betweenness in the subgraph
induced on the set is betweenness in `Γ`. -/
theorem IsConvex.isBetween_induce_iff (hC : Γ.IsConvex C) {a x b : (Γ.induce C).V} :
    (Γ.induce C).IsBetween a x b ↔ Γ.IsBetween a.val x.val b.val := by
  simp only [isBetween_iff, hC.nonempty_induce_path_iff, hC.dist_induce]

/-- **Crossings in a convex set.** For vertices `a` and `b` of a convex set, a dart of the subgraph
induced on the set is crossed from `a` to `b` there exactly when it is crossed from `a` to `b` in
`Γ`. -/
theorem IsConvex.crosses_induce_iff (hC : Γ.IsConvex C) {a b : (Γ.induce C).V}
    {e : (Γ.induce C).E} : (Γ.induce C).Crosses a b e ↔ Γ.Crosses a.val b.val e.val := by
  simp only [crosses_iff, hC.isBetween_induce_iff, hC.dist_induce, subgraph_src_val,
    subgraph_tgt_val]

end Induce
end TauCeti.SerreGraph

namespace TauCeti.SerreGraph.Iso

variable {Γ : SerreGraph} {Δ : SerreGraph} (φ : Γ.Iso Δ)

/-- Two vertices are joined by a path exactly when their images under an isomorphism are. -/
theorem nonempty_path_equivV_iff {a b : Γ.V} :
    Nonempty (Δ.Path (φ.equivV a) (φ.equivV b)) ↔ Nonempty (Γ.Path a b) := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨p⟩ ↦ ?_⟩
  · simpa using Nonempty.intro (φ.symm.toHom.toPrefunctor.mapPath p)
  · simpa using Nonempty.intro (φ.toHom.toPrefunctor.mapPath p)

/-- **An isomorphism preserves distances.** -/
@[simp]
theorem dist_equivV (a b : Γ.V) : Δ.dist (φ.equivV a) (φ.equivV b) = Γ.dist a b := by
  rcases isEmpty_or_nonempty (Γ.Path a b) with hab | hab
  · rw [dist_of_isEmpty hab, dist_of_isEmpty]
    exact not_nonempty_iff.1 fun h ↦ hab.false ((φ.nonempty_path_equivV_iff.1 h).some)
  refine le_antisymm (by simpa using φ.toHom.dist_le hab) ?_
  simpa using φ.symm.toHom.dist_le (φ.nonempty_path_equivV_iff.2 hab)

/-- **An isomorphism preserves betweenness.** -/
@[simp]
theorem isBetween_equivV_iff {a x b : Γ.V} :
    Δ.IsBetween (φ.equivV a) (φ.equivV x) (φ.equivV b) ↔ Γ.IsBetween a x b := by
  simp only [isBetween_iff, nonempty_path_equivV_iff, dist_equivV]

/-- **An isomorphism preserves crossings.** The image of a dart `e` is crossed from `φ a` to `φ b`
exactly when `e` is crossed from `a` to `b`. -/
@[simp]
theorem crosses_equivV_iff {a b : Γ.V} {e : Γ.E} :
    Δ.Crosses (φ.equivV a) (φ.equivV b) (φ.equivE e) ↔ Γ.Crosses a b e := by
  simp only [crosses_iff, map_src, map_tgt, isBetween_equivV_iff, dist_equivV]

end TauCeti.SerreGraph.Iso

end
