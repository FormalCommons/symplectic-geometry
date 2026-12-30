/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Iso
public import TauCeti.Combinatorics.Graph.Serre.Induce
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree

/-!
# Betweenness in Serre graphs

Two vertices `a` and `b` joined by a path have, at each distance `n` up to the distance between
them, a vertex between them at distance `n` from `a`. In an acyclic graph, two such vertices at
consecutive distances are the source and the target of a dart crossed from `a` to `b`; so the
vertices between `a` and `b`, ordered by their distance from `a`, run along the path from `a` to
`b`. Since each dart crossed from `a` to `b` takes one step toward `b`, induction on the distance
to `b` gives an induction principle along these darts. The darts of the reduced path lie on every
path from `a` to `b`, so in an acyclic graph, when `a` and `b` are joined by a path, the darts
crossed from `a` to `b` are those through which every path from `a` to `b` passes. In a tree, the
tree path from `a` to `w` therefore begins with any dart out of `a` that is crossed from `a` to
`w`; and the tree path from `a` to `b` passes through each vertex between them, since the
composite of the tree paths through it is as long as the distance.

Reduced paths between vertices of a convex set lift to the subgraph induced on the set, which
keeps their distances (Tau Ceti's `TauCeti.SerreGraph.IsConvex.dist_induce`), so betweenness and
crossings among them are the same in the induced subgraph as in the graph.

An isomorphism `φ : Γ.Iso Δ` of Serre graphs carries paths to paths of the same length, and its
inverse does too. So two vertices are joined by a path exactly when their images are, the distance
between the images is the distance between the vertices, and `φ` preserves the relations
`TauCeti.SerreGraph.IsBetween` and `TauCeti.SerreGraph.Crosses`. As it also carries reduced
paths to reduced paths, it preserves convex sets. A map that is only injective on
darts, into an acyclic graph, carries the reduced path between two joined vertices to the reduced
path between their images; its source is acyclic too (Tau Ceti's
`TauCeti.SerreGraph.IsAcyclic.comap`). So such a map preserves the crossings of darts from one of
the two vertices to the other and the distance between them, and the vertices between their images
are the images of the vertices between them.

The equality of distances generalizes Tau Ceti's `TauCeti.SerreGraph.Aut.dist_smul` from
automorphisms to isomorphisms between two graphs, with the same proof; likewise the preservation
of convex sets adapts the proof of Tau Ceti's `TauCeti.SerreGraph.Aut.isConvex_smul_set_iff` to
maps that are injective on darts.

Two vertices are at distance one exactly when they are distinct, joined by a path, and nothing
else lies between them. So a bijection `f` between the vertices of two acyclic graphs that
preserves betweenness sends the ends of each dart to the ends of a dart, which is unique since an
acyclic graph has no parallel darts; this gives an isomorphism with `f` as its map of vertices.
In an acyclic graph, a vertex `x` lies between `a` and `b` exactly when the dart out of `x` that
starts the path to `a` does not start the path to `b`. In any Serre graph, a path through a vertex
with only two darts out of it enters along one of their edges and leaves along the other, so
between two other vertices the dart `f` out of it is crossed exactly when the reverse of the other
dart `e` is.

## Main results

* `TauCeti.SerreGraph.exists_isBetween_and_dist_eq`: between two joined vertices there is a vertex
  at each distance from the first, up to the distance between them.
* `TauCeti.SerreGraph.IsBetween.trans_left_right`: if `x` lies between `a` and `b`, and `m` between
  `a` and `x`, then `x` lies between `m` and `b`.
* `TauCeti.SerreGraph.crosses_induction`: a property that holds at `b`, and passes from the target
  to the source of each dart crossed from `a` to `b`, holds at `a`.
* `TauCeti.SerreGraph.crosses_src_tgt`: a dart that is not a loop is crossed from its source to
  its target.
* `TauCeti.SerreGraph.IsTree.crosses_src_or_crosses_tgt`: in a tree, each vertex `x` lies on one
  side of a dart: the dart is crossed from its source to `x` or from `x` to its target.
* `TauCeti.SerreGraph.IsTree.exists_not_crosses_src_and_not_crosses_tgt`: in a tree, one of the
  two darts of an edge has neither end of another edge beyond it.
* `TauCeti.SerreGraph.IsAcyclic.exists_crosses_of_dist_eq_succ`: in an acyclic graph, vertices
  between `a` and `b` at consecutive distances from `a` are joined by a dart crossed from `a` to
  `b`.
* `TauCeti.SerreGraph.IsAcyclic.isConvex_setOf_isBetween_left`: in an acyclic graph, the vertices
  `x` such that `b` lies between `a` and `x` form a convex set.
* `TauCeti.SerreGraph.IsConvex.isBetween_induce_iff`,
  `TauCeti.SerreGraph.IsConvex.crosses_induce_iff`: the subgraph induced on a convex set has the
  betweenness and the crossings of the ambient graph.
* `TauCeti.SerreGraph.Iso.dist_equivV`: an isomorphism preserves distances.
* `TauCeti.SerreGraph.Iso.isBetween_equivV_iff`: an isomorphism preserves betweenness.
* `TauCeti.SerreGraph.Iso.crosses_equivV_iff`: an isomorphism preserves crossings of darts.
* `TauCeti.SerreGraph.Iso.isConvex_preimage_equivV_iff`,
  `TauCeti.SerreGraph.Iso.isConvex_image_equivV_iff`: an isomorphism preserves convex sets.
* `TauCeti.SerreGraph.IsConvex.preimage_mapV`: the preimage of a convex set under a map that is
  injective on darts is convex.
* `TauCeti.SerreGraph.Hom.crosses_mapV_iff`, `TauCeti.SerreGraph.Hom.dist_mapV`,
  `TauCeti.SerreGraph.Hom.isBetween_mapV_iff`: a map that is injective on darts, into an acyclic
  graph, preserves the crossings of darts from one vertex to a joined one and the distance between
  them, and the vertices between their images are the images of those between them.
* `TauCeti.SerreGraph.dist_eq_one_iff`: vertices at distance one are distinct joined vertices with
  nothing else between them.
* `TauCeti.SerreGraph.IsAcyclic.crosses_iff_forall_mem_darts`: in an acyclic graph, if `a` and
  `b` are joined by a path, the darts crossed from `a` to `b` are those through which every path
  from `a` to `b` passes.
* `TauCeti.SerreGraph.IsTree.path_eq_comp_of_crosses`: in a tree, the path in the tree from `a` to
  `w` starts with each dart out of `a` that is crossed from `a` to `w`.
* `TauCeti.SerreGraph.IsTree.path_eq_comp_of_isBetween`: in a tree, the path in the tree from `a`
  to `b` is the composite of the paths in the tree through any vertex between them.
* `TauCeti.SerreGraph.IsAcyclic.isBetween_iff_not_crosses`: in an acyclic graph, `x` lies between
  `a` and `b` exactly when the dart out of `x` towards `a` is not crossed from `x` to `b`.
* `TauCeti.SerreGraph.crosses_iff_crosses_rev_of_forall_src_eq`: if `e` and `f` are the only
  darts out of `v`, then between two vertices other than `v` the dart `f` is crossed exactly when
  the reverse of `e` is.
* `TauCeti.SerreGraph.Iso.ofIsBetween`: the isomorphism of acyclic graphs given by a bijection of
  vertices that preserves betweenness.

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

/-- **A crossed dart takes one step toward the far end.** If `e` is crossed from `a` to `b`, its
source is one step farther from `b` than its target. -/
theorem Crosses.dist_src_eq {e : Γ.E} (h : Γ.Crosses a b e) :
    Γ.dist (Γ.src e) b = Γ.dist (Γ.tgt e) b + 1 := by
  have := h.isBetween_tgt.dist_add_dist
  have := h.isBetween_src.dist_add_dist
  have := h.dist_tgt
  lia

/-- If `e` is crossed from `a` to `b`, its reverse is not crossed from any vertex to `b`. This is
the companion of Tau Ceti's `TauCeti.SerreGraph.Crosses.not_crosses_rev`, which keeps the start
`a` instead of the end `b`. -/
theorem Crosses.not_crosses_rev_left {c : Γ.V} {e : Γ.E} (h : Γ.Crosses a b e) :
    ¬Γ.Crosses c b (Γ.rev e) :=
  fun hc ↦ h.not_crosses_right (crosses_rev.1 hc)

/-- **Induction along the darts crossed between two vertices.** Let `a` and `b` be joined by a
path. A property of vertices that holds at `b`, and passes from the target to the source of every
dart crossed from `a` to `b`, holds at `a`. -/
@[elab_as_elim]
theorem crosses_induction {motive : Γ.V → Prop} (hab : Nonempty (Γ.Path a b)) (right : motive b)
    (step : ∀ e, Γ.Crosses a b e → motive (Γ.tgt e) → motive (Γ.src e)) : motive a := by
  -- Strong induction on the distance to `b`, over the vertices between `a` and `b`.
  suffices ∀ n x, Γ.IsBetween a x b → Γ.dist x b = n → motive x from
    this _ a (isBetween_left hab) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn
  by_cases hxb : x = b
  · exact hxb ▸ right
  obtain ⟨e, he, rfl⟩ := exists_crosses_of_isBetween hx hxb
  exact step e he (ih _ (by rw [← hn, he.dist_src_eq]; lia) _ he.isBetween_tgt rfl)

/-- No dart is crossed from a vertex to the source of that dart. -/
@[simp]
theorem not_crosses_src (a : Γ.V) (e : Γ.E) : ¬Γ.Crosses a (Γ.src e) e := fun h ↦ by
  have := h.isBetween_tgt.dist_add_dist
  have := h.dist_tgt
  lia

/-- No dart is crossed from the target of that dart to a vertex. -/
@[simp]
theorem not_crosses_tgt (e : Γ.E) (b : Γ.V) : ¬Γ.Crosses (Γ.tgt e) b e := fun h ↦ by
  have := h.dist_tgt
  rw [dist_self] at this
  lia

/-- A dart that is not a loop is crossed from its source to its target. -/
theorem crosses_src_tgt {e : Γ.E} (h : Γ.src e ≠ Γ.tgt e) : Γ.Crosses (Γ.src e) (Γ.tgt e) e := by
  have hp : Nonempty (Γ.Path (Γ.src e) (Γ.tgt e)) := ⟨(Γ.dart e).toPath⟩
  have h0 := mt (dist_eq_zero_iff hp).1 h
  have h1 := dist_src_tgt_le_one e
  exact crosses_iff.2 ⟨isBetween_left hp, isBetween_right hp, by rw [dist_self]; lia⟩

/-- The source and the target of a dart that is not a loop are at distance one. -/
theorem dist_src_tgt_of_ne {e : Γ.E} (h : Γ.src e ≠ Γ.tgt e) : Γ.dist (Γ.src e) (Γ.tgt e) = 1 := by
  simpa using (crosses_src_tgt h).dist_tgt

/-- **Each vertex of a tree lies on one side of a dart.** In a tree, a dart `e` is crossed from its
source to any vertex `x`, or from `x` to its target. -/
theorem IsTree.crosses_src_or_crosses_tgt (h : Γ.IsTree) (e : Γ.E) (x : Γ.V) :
    Γ.Crosses (Γ.src e) x e ∨ Γ.Crosses x (Γ.tgt e) e :=
  h.isAcyclic.crosses_or_crosses (crosses_src_tgt (h.isAcyclic.src_ne_tgt e)) (h.nonempty_path _ _)

/-- **Vertices at distance one.** Two vertices are at distance one exactly when they are distinct,
joined by a path, and no other vertex lies between them. -/
theorem dist_eq_one_iff : Γ.dist a b = 1 ↔
    Nonempty (Γ.Path a b) ∧ a ≠ b ∧ ∀ x, Γ.IsBetween a x b → x = a ∨ x = b := by
  refine ⟨fun h ↦ ⟨?_, ?_, fun x hx ↦ hx.eq_or_eq_of_dist_le_one h.le⟩, fun ⟨hab, hne, hx⟩ ↦ ?_⟩
  · by_contra hab
    rw [dist_of_isEmpty (not_nonempty_iff.1 hab)] at h
    exact absurd h (by decide)
  · rintro rfl
    rw [dist_self] at h
    exact absurd h (by decide)
  · have h0 := mt (dist_eq_zero_iff hab).1 hne
    obtain ⟨y, hy, hy1⟩ := exists_isBetween_and_dist_eq hab (n := 1) (by lia)
    rcases hx y hy with rfl | rfl
    · rw [dist_self] at hy1
      exact absurd hy1 (by decide)
    · exact hy1

/-- **Betweenness at the branch towards a vertex.** In an acyclic graph, let `e` be a dart out of
`x` crossed from `x` to `a`, and let `x` be joined to `b`. Then `x` lies between `a` and `b`
exactly when `e` is not crossed from `x` to `b`. -/
theorem IsAcyclic.isBetween_iff_not_crosses (h : Γ.IsAcyclic) {e : Γ.E} (hs : Γ.src e = x)
    (he : Γ.Crosses x a e) (hb : Nonempty (Γ.Path x b)) :
    Γ.IsBetween a x b ↔ ¬Γ.Crosses x b e := by
  refine ⟨fun hx heb ↦ ?_, fun heb ↦ ?_⟩
  · -- Otherwise both `e` and its reverse would be crossed from `a` to `b`.
    exact (hx.crosses_of_crosses_right heb).not_crosses_rev
      (hx.crosses_of_crosses_left (crosses_rev.2 he))
  · exact hs ▸ ((h.crosses_or_crosses he hb).resolve_left heb).isBetween_src.symm

/-- **Crossed darts lie on every path.** In an acyclic graph, if `a` and `b` are joined by a path,
then a dart is crossed from `a` to `b` exactly when every path from `a` to `b` passes through it. -/
theorem IsAcyclic.crosses_iff_forall_mem_darts (h : Γ.IsAcyclic) (hab : Nonempty (Γ.Path a b))
    {e : Γ.E} : Γ.Crosses a b e ↔ ∀ p : Γ.Path a b, e ∈ Path.darts Γ p := by
  refine ⟨fun he p ↦ ?_, fun he ↦ ?_⟩
  · -- The reduced path from `a` to `b` passes through `e`, and its darts lie on `p`.
    exact (h.darts_sublist (Path.isReduced_reduce Γ p) p).subset
      ((h.crosses_iff_mem_darts (Path.isReduced_reduce Γ p)).1 he)
  · exact (h.crosses_iff_mem_darts (Path.isReduced_reduce Γ hab.some)).2 (he _)

/-- **The tree path starts with a crossed dart.** In a tree, if the arrow `f` from `a` to `b` is
crossed from `a` to `w`, the path in the tree from `a` to `w` is `f` followed by the path in the
tree from `b` to `w`. -/
theorem IsTree.path_eq_comp_of_crosses (h : Γ.IsTree) {w : Γ.V} (f : Quiver.Hom a b)
    (hf : Γ.Crosses a w f.val) :
    h.spanningTree.path a w = f.toPath.comp (h.spanningTree.path b w) := by
  -- Otherwise the tree path from `w` to `b` would end with `f`, so `f` would be crossed from `w`.
  rcases h.spanningTree.path_eq_cons_or_path_eq_cons_reverse w (Quiver.reverse f) (by simp) with
    hp | hp
  · rw [← SpanningTree.reverse_path, hp, Quiver.Path.reverse, Quiver.reverse_reverse,
      SpanningTree.reverse_path]
  · rw [Quiver.reverse_reverse] at hp
    refine absurd ?_ (hf.not_crosses_right (b := b))
    rw [h.isAcyclic.crosses_iff_mem_darts (h.spanningTree.isReduced_path w b), hp]
    simp

/-- **The tree path splits at a vertex between its ends.** In a tree, if `x` lies between `a` and
`b`, the path in the tree from `a` to `b` is the path in the tree from `a` to `x` followed by the
path in the tree from `x` to `b`. -/
theorem IsTree.path_eq_comp_of_isBetween (h : Γ.IsTree) (hx : Γ.IsBetween a x b) :
    h.spanningTree.path a b = (h.spanningTree.path a x).comp (h.spanningTree.path x b) := by
  -- The composite has length the distance from `a` to `b`, so it is reduced.
  refine (h.spanningTree.eq_path (Path.isReduced_of_length_le_dist ?_) fun e _ ↦ by simp).symm
  rw [Quiver.Path.length_comp, ← h.isAcyclic.dist_eq_length (h.spanningTree.isReduced_path a x),
    ← h.isAcyclic.dist_eq_length (h.spanningTree.isReduced_path x b), hx.dist_add_dist]

/-- **The vertices beyond a vertex form a convex set.** In an acyclic graph, the vertices `x` such
that `b` lies between `a` and `x` form a convex set: for `b ≠ a`, they are the vertices whose path
from `b` does not start along the dart out of `b` toward `a`. -/
theorem IsAcyclic.isConvex_setOf_isBetween_left (h : Γ.IsAcyclic) (a b : Γ.V) :
    Γ.IsConvex {x | Γ.IsBetween a b x} := by
  refine h.isConvex_iff_forall_isBetween.2 fun u (hu : Γ.IsBetween a b u) w
    (hw : Γ.IsBetween a b w) x hx ↦ ?_
  have hbu := hu.nonempty_path_right
  have hbx : Nonempty (Γ.Path b x) := ⟨hbu.some.comp hx.nonempty_path_left.some⟩
  rcases eq_or_ne b a with rfl | hba
  · exact isBetween_left hbx
  obtain ⟨e, he, hs⟩ :=
    exists_crosses_of_isBetween (isBetween_left ⟨hu.nonempty_path_left.some.reverse⟩) hba
  have hu' := (h.isBetween_iff_not_crosses hs he hbu).1 hu
  have hw' := (h.isBetween_iff_not_crosses hs he hw.nonempty_path_right).1 hw
  refine (h.isBetween_iff_not_crosses hs he hbx).2 fun hex ↦ ?_
  -- Otherwise the path from `u` to `w` crosses `e`, which leaves `b`, so the path from `b` to `u`
  -- or to `w` crosses it too.
  rcases h.crosses_or_crosses hex hbu with h₁ | h₁
  · exact hu' h₁
  rcases h.crosses_or_crosses (hx.crosses_of_crosses_left h₁) ⟨hbu.some.reverse⟩ with h₂ | h₂
  · have h₃ := h₂.crosses_src
    rw [hs] at h₃
    exact not_crosses_self _ e h₃
  · exact hw' h₂

/-- In an acyclic graph, the only dart crossed from the source of a dart `d` to its target is
`d`. -/
theorem IsAcyclic.crosses_src_tgt_iff (h : Γ.IsAcyclic) (d : Γ.E) {e : Γ.E} :
    Γ.Crosses (Γ.src d) (Γ.tgt d) e ↔ e = d := by
  simpa using h.crosses_iff_mem_darts (Path.isReduced_toPath Γ (Γ.dart d)) (e := e)

/-- **Another edge lies on one side of an edge.** In a tree, let `e` be a dart of an edge other
than the edge of `d` (`d ≠ e` and `d ≠ rev e`). Then one of `e` and `rev e`, say `r`, has neither
end of `d` beyond it: `r` is crossed neither from its source to the source of `d` nor from its
source to the target of `d`. -/
theorem IsTree.exists_not_crosses_src_and_not_crosses_tgt (h : Γ.IsTree) {d e : Γ.E}
    (hde : d ≠ e) (hde' : d ≠ Γ.rev e) :
    ∃ r, (r = e ∨ r = Γ.rev e) ∧ ¬Γ.Crosses (Γ.src r) (Γ.src d) r ∧
      ¬Γ.Crosses (Γ.src r) (Γ.tgt d) r := by
  -- The source of `d` lies on one side of `e`; take the dart pointing away from it.
  obtain ⟨r, hr, hs⟩ : ∃ r, (r = e ∨ r = Γ.rev e) ∧ ¬Γ.Crosses (Γ.src r) (Γ.src d) r := by
    rcases h.crosses_src_or_crosses_tgt e (Γ.src d) with he | he
    · exact ⟨Γ.rev e, .inr rfl, he.not_crosses_rev_left⟩
    · refine ⟨e, .inl rfl, ?_⟩
      simpa only [rev_rev] using (crosses_rev.2 he).not_crosses_rev_left (c := Γ.src e)
  refine ⟨r, hr, hs, fun ht ↦ ?_⟩
  -- Otherwise `r` would be crossed from the source of `d` to its target, so it would be `d`.
  rcases h.isAcyclic.crosses_or_crosses ht (h.nonempty_path _ (Γ.src d)) with h' | h'
  · exact hs h'
  · have hrd := (h.isAcyclic.crosses_src_tgt_iff d).1 h'
    rcases hr with rfl | rfl
    exacts [hde hrd.symm, hde' hrd.symm]

/-- If the darts out of `v` are `e` and `f`, a path from a vertex other than `v` that leaves `v`
along `f` has entered it along the reverse of `e`. -/
private theorem crosses_rev_of_crosses_of_forall_src_eq {v : Γ.V} {e f : Γ.E}
    (hv : ∀ g, Γ.src g = v ↔ g = e ∨ g = f) (ha : a ≠ v) (hf : Γ.Crosses a b f) :
    Γ.Crosses a b (Γ.rev e) := by
  obtain ⟨g, hg, hgv⟩ := exists_crosses_of_isBetween
    (((hv f).2 (.inr rfl)) ▸ hf.isBetween_src).symm (Ne.symm ha)
  rcases (hv g).1 hgv with rfl | rfl
  · exact crosses_rev.2 hg
  · exact absurd (crosses_rev.2 hg) hf.not_crosses_rev

/-- **Crossings through a vertex of degree two.** If the darts out of `v` are `e` and `f`, then
for vertices `a` and `b` other than `v`, the dart `f` is crossed from `a` to `b` exactly when the
reverse of `e` is: a path through `v` enters it along one of its edges and leaves it along the
other. -/
theorem crosses_iff_crosses_rev_of_forall_src_eq {v : Γ.V} {e f : Γ.E}
    (hv : ∀ g, Γ.src g = v ↔ g = e ∨ g = f) (ha : a ≠ v) (hb : b ≠ v) :
    Γ.Crosses a b f ↔ Γ.Crosses a b (Γ.rev e) := by
  refine ⟨crosses_rev_of_crosses_of_forall_src_eq hv ha, fun he ↦ ?_⟩
  rw [← crosses_rev, rev_rev] at he
  rw [← crosses_rev]
  exact crosses_rev_of_crosses_of_forall_src_eq (fun g ↦ (hv g).trans or_comm) hb he

section OfIsBetween

variable {Δ : SerreGraph} (f : Γ.V ≃ Δ.V)
  (hf : ∀ a x b, Δ.IsBetween (f a) (f x) (f b) ↔ Γ.IsBetween a x b)

include hf in
/-- A bijection of vertices that preserves betweenness preserves the pairs of vertices at distance
one. -/
theorem dist_eq_one_iff_of_isBetween_iff {a b : Γ.V} :
    Δ.dist (f a) (f b) = 1 ↔ Γ.dist a b = 1 := by
  have hp : ∀ a b, Nonempty (Δ.Path (f a) (f b)) ↔ Nonempty (Γ.Path a b) := fun a b ↦
    ⟨fun h ↦ ((hf a a b).1 (isBetween_left h)).nonempty_path,
      fun h ↦ ((hf a a b).2 (isBetween_left h)).nonempty_path⟩
  rw [dist_eq_one_iff, dist_eq_one_iff, hp, f.injective.ne_iff, f.surjective.forall]
  simp only [hf, f.injective.eq_iff]

include hf in
/-- A bijection of vertices that preserves betweenness, from an acyclic graph, sends the two ends
of each dart to the two ends of a dart. -/
theorem IsAcyclic.exists_src_eq_and_tgt_eq_of_isBetween_iff (hΓ : Γ.IsAcyclic) (e : Γ.E) :
    ∃ e' : Δ.E, Δ.src e' = f (Γ.src e) ∧ Δ.tgt e' = f (Γ.tgt e) :=
  exists_src_eq_and_tgt_eq_of_dist_eq_one
    ((dist_eq_one_iff_of_isBetween_iff f hf).2 (dist_src_tgt_of_ne (hΓ.src_ne_tgt e)))

end OfIsBetween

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

/-- **The preimage of a convex set under a map injective on darts is convex.** The image of a
reduced path between vertices of the preimage is a reduced path between vertices of the set,
through the images of the darts of the path. -/
theorem IsConvex.preimage_mapV {Γ Δ : SerreGraph} (f : Γ.Hom Δ) (hf : Function.Injective f.mapE)
    {S : Set Δ.V} (hS : Δ.IsConvex S) : Γ.IsConvex (f.mapV ⁻¹' S) :=
  isConvex_iff.2 fun a ha b hb p hp e he ↦ by
    have hp' : Path.IsReduced Δ (f.toPrefunctor.mapPath p) :=
      f.isReduced_mapPath (fun _ _ _ h ↦ hf h) p hp
    have he' : f.mapE e ∈ Path.darts Δ (f.toPrefunctor.mapPath p) := by
      rw [Hom.darts_mapPath]
      exact List.mem_map_of_mem he
    simpa using hS.src_mem (a := f.mapV a) (b := f.mapV b) ha hb hp' he'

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

/-- **An isomorphism preserves convexity.** The preimage under `φ` of a set `S` of vertices of
`Δ` is convex exactly when `S` is. -/
@[simp]
theorem isConvex_preimage_equivV_iff {S : Set Δ.V} :
    Γ.IsConvex (φ.equivV ⁻¹' S) ↔ Δ.IsConvex S :=
  ⟨fun h ↦ by
    simpa [Set.preimage_preimage] using h.preimage_mapV φ.symm.toHom φ.symm.toHom_mapE_injective,
    fun h ↦ by simpa using h.preimage_mapV φ.toHom φ.toHom_mapE_injective⟩

/-- **An isomorphism preserves convexity.** The image under `φ` of a set `S` of vertices of `Γ`
is convex exactly when `S` is. -/
@[simp]
theorem isConvex_image_equivV_iff {S : Set Γ.V} :
    Δ.IsConvex (φ.equivV '' S) ↔ Γ.IsConvex S := by
  rw [← φ.isConvex_preimage_equivV_iff, Equiv.preimage_image]

/-- **An isomorphism of acyclic graphs from a bijection that preserves betweenness.** A bijection
`f` of the vertices of acyclic Serre graphs that preserves betweenness sends the two ends of each
dart to the two ends of a dart, which is unique; this defines the bijection of darts. -/
noncomputable def ofIsBetween (hΓ : Γ.IsAcyclic) (hΔ : Δ.IsAcyclic) (f : Γ.V ≃ Δ.V)
    (hf : ∀ a x b, Δ.IsBetween (f a) (f x) (f b) ↔ Γ.IsBetween a x b) : Γ.Iso Δ :=
  have hf' : ∀ a x b, Γ.IsBetween (f.symm a) (f.symm x) (f.symm b) ↔ Δ.IsBetween a x b :=
    fun a x b ↦ by simpa using (hf (f.symm a) (f.symm x) (f.symm b)).symm
  have hE := hΓ.exists_src_eq_and_tgt_eq_of_isBetween_iff f hf
  have hE' := hΔ.exists_src_eq_and_tgt_eq_of_isBetween_iff f.symm hf'
  { equivV := f
    equivE :=
      { toFun e := (hE e).choose
        invFun e := (hE' e).choose
        left_inv e := hΓ.eq_of_src_eq_of_tgt_eq
          (by rw [(hE' _).choose_spec.1, (hE e).choose_spec.1, Equiv.symm_apply_apply])
          (by rw [(hE' _).choose_spec.2, (hE e).choose_spec.2, Equiv.symm_apply_apply])
        right_inv e := hΔ.eq_of_src_eq_of_tgt_eq
          (by rw [(hE _).choose_spec.1, (hE' e).choose_spec.1, Equiv.apply_symm_apply])
          (by rw [(hE _).choose_spec.2, (hE' e).choose_spec.2, Equiv.apply_symm_apply]) }
    map_src e := (hE e).choose_spec.1
    map_rev e := hΔ.eq_of_src_eq_of_tgt_eq
      (by rw [Equiv.coe_fn_mk, (hE (Γ.rev e)).choose_spec.1, src_rev, src_rev,
        (hE e).choose_spec.2])
      (by rw [Equiv.coe_fn_mk, (hE (Γ.rev e)).choose_spec.2, tgt_rev, tgt_rev,
        (hE e).choose_spec.1]) }

/-- The map of vertices of `Iso.ofIsBetween` is the given bijection. -/
@[simp]
theorem ofIsBetween_equivV (hΓ : Γ.IsAcyclic) (hΔ : Δ.IsAcyclic) (f : Γ.V ≃ Δ.V)
    (hf : ∀ a x b, Δ.IsBetween (f a) (f x) (f b) ↔ Γ.IsBetween a x b) :
    (ofIsBetween hΓ hΔ f hf).equivV = f :=
  (rfl)

end TauCeti.SerreGraph.Iso

namespace TauCeti.SerreGraph.Hom

variable {Γ : SerreGraph} {Δ : SerreGraph} (f : Γ.Hom Δ)

/-- **A map injective on darts into an acyclic graph preserves crossings.** If `u` and `w` are
joined by a path, the image of a dart `e` is crossed from `f u` to `f w` exactly when `e` is
crossed from `u` to `w`. -/
theorem crosses_mapV_iff (hf : Function.Injective f.mapE) (hΔ : Δ.IsAcyclic)
    {u w : Γ.V} (huw : Nonempty (Γ.Path u w)) {e : Γ.E} :
    Δ.Crosses (f.mapV u) (f.mapV w) (f.mapE e) ↔ Γ.Crosses u w e := by
  have hΓ := IsAcyclic.comap f (fun _ _ _ h ↦ hf h) hΔ
  -- The image of the reduced path from `u` to `w` is reduced, and has the images of its darts.
  have hp := Path.isReduced_reduce _ huw.some
  refine (hΔ.crosses_iff_mem_darts (f.isReduced_mapPath (fun _ _ _ h ↦ hf h) _ hp)).trans
    (Iff.trans ?_ (hΓ.crosses_iff_mem_darts hp).symm)
  rw [Hom.darts_mapPath]
  exact List.mem_map_of_injective hf

/-- **A map injective on darts into an acyclic graph preserves distances.** If `u` and `w` are
joined by a path, the distance from `f u` to `f w` is the distance from `u` to `w`. -/
theorem dist_mapV (hf : Function.Injective f.mapE) (hΔ : Δ.IsAcyclic)
    {u w : Γ.V} (huw : Nonempty (Γ.Path u w)) : Δ.dist (f.mapV u) (f.mapV w) = Γ.dist u w := by
  have hΓ := IsAcyclic.comap f (fun _ _ _ h ↦ hf h) hΔ
  -- The image of the reduced path from `u` to `w` is reduced, and as long.
  have hp := Path.isReduced_reduce _ huw.some
  have hq := hΔ.dist_eq_length (f.isReduced_mapPath (fun _ _ _ h ↦ hf h) _ hp)
  rw [Prefunctor.length_mapPath, ← hΓ.dist_eq_length hp] at hq
  simpa only [Hom.toPrefunctor_obj] using hq

/-- **A map injective on darts into an acyclic graph preserves betweenness.** If `u` and `w` are
joined by a path, the vertices between `f u` and `f w` are the images of those between `u` and
`w`. -/
theorem isBetween_mapV_iff (hf : Function.Injective f.mapE) (hΔ : Δ.IsAcyclic)
    {u w : Γ.V} (huw : Nonempty (Γ.Path u w)) {x : Δ.V} :
    Δ.IsBetween (f.mapV u) x (f.mapV w) ↔ ∃ y, Γ.IsBetween u y w ∧ f.mapV y = x := by
  have hΓ := IsAcyclic.comap f (fun _ _ _ h ↦ hf h) hΔ
  -- The vertices of the image of the reduced path are the images of its vertices.
  have hp := Path.isReduced_reduce _ huw.some
  have hq := hΔ.isBetween_iff_mem_vertices (x := x)
    (f.isReduced_mapPath (fun _ _ _ h ↦ hf h) _ hp)
  rw [Prefunctor.vertices_mapPath, List.mem_map] at hq
  simp only [Hom.toPrefunctor_obj] at hq
  simp only [hq, hΓ.isBetween_iff_mem_vertices hp]

end TauCeti.SerreGraph.Hom

end
