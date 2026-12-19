/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Subdivide
public import TauCeti.Combinatorics.Graph.Serre.Tree
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Graph.Serre.Path
import TauCeti.Combinatorics.Graph.Serre.Collapse

/-!
# Subdivisions of forests and trees

Subdividing an edge of a Serre graph `Γ` (Tau Ceti's `TauCeti.SerreGraph.subdivide`) gives an
acyclic graph exactly when `Γ` is acyclic, and a tree exactly when `Γ` is a tree. No finiteness is
assumed.

If the subdivision is acyclic, so is its collapse along one of the two halves of the subdivided
edge (Tau Ceti's `TauCeti.SerreGraph.IsAcyclic.collapse`), and `Γ` maps to that collapse by a
morphism that is injective on darts, so `Γ` is acyclic (`TauCeti.SerreGraph.IsAcyclic.comap`).
Conversely, if `Γ` is acyclic, every dart `x` of the subdivision separates its ends: collapsing
the half of the subdivided edge that does not contain `x` maps the subdivision onto `Γ`, sending
`x` and its reverse, and no other dart, to a dart of `Γ` and its reverse, so
`TauCeti.SerreGraph.Path.mem_or_rev_mem_darts_of_filterMap` applies.

In a forest, a dart is crossed between two vertices joined by a path (Tau Ceti's
`TauCeti.SerreGraph.Crosses`) exactly when every path between them passes through it. Paths of `Γ`
lift to the subdivision, each dart of the lift lying on a dart of the path
(`TauCeti.SerreGraph.exists_subdivide_path_subdivideOrigin_mem_darts`, which follows the
construction of Tau Ceti's `TauCeti.SerreGraph.nonempty_subdivide_path` and
`TauCeti.SerreGraph.nonempty_subdivide_path_dart`), and paths of the subdivision project to `Γ`
by the collapses above; so between two old vertices, the initial half of a dart of `Γ` is crossed
in the subdivision exactly when the dart is crossed in `Γ`. A path from an old vertex to the new
one, continued to an end of the subdivided edge, then describes the darts crossed towards the new
vertex, and reversing paths describes those crossed away from it. Since every dart out of an old
vertex is the initial half of a dart of `Γ` and every dart out of the new vertex is one of the two
halves of the subdivided edge, this describes the first dart of every reduced path of the
subdivision.

## Main results

* `TauCeti.SerreGraph.isAcyclic_subdivide_iff`: a subdivision is acyclic exactly when the graph is.
* `TauCeti.SerreGraph.isTree_subdivide_iff`: a subdivision is a tree exactly when the graph is.
* `TauCeti.SerreGraph.IsTree.subdivide`: subdividing an edge of a tree gives a tree.
* `TauCeti.SerreGraph.exists_subdivide_path_subdivideOrigin_mem_darts`: a path of `Γ` lifts to a
  path of the subdivision whose darts lie on darts of the path.
* `TauCeti.SerreGraph.IsAcyclic.crosses_subdivide_some_some_iff`,
  `TauCeti.SerreGraph.IsAcyclic.crosses_subdivide_some_none_iff`,
  `TauCeti.SerreGraph.IsAcyclic.crosses_subdivide_none_some_iff`: in a forest, the darts of the
  subdivision crossed between two old vertices, from an old vertex to the new one, and from the
  new vertex to an old one.

## References

* J.-P. Serre, *Trees*, Chapter I, §2, for graphs, trees and their edges.
* J. Gallier, D. Xu, *A Guide to the Classification Theorem for Compact Surfaces*, Springer, 2013,
  Chapter 6, Definition 6.3, operation (P1), for subdividing an edge.
-/

public section

namespace TauCeti.SerreGraph

variable {Γ : SerreGraph} [DecidableEq Γ.E] (a : Γ.E)

/-! ### From the graph to its subdivision -/

/-- The projection of the subdivision onto `Γ` that collapses the half of the subdivided edge at
the source of `a` (for `c = false`) or at its target (for `c = true`): a collapsed dart goes to
`none`, and any other dart to the dart of `Γ` on which it lies. -/
private def subdivideProj (c : Bool) (y : (Γ.subdivide a).E) : Option Γ.E :=
  if y = .inl (cond c (Γ.rev a) a) ∨ y = .inr c then none else some (Γ.subdivideOrigin a y)

/-- The new vertex goes to the end of `a` onto which the half is collapsed. -/
private def subdivideProjV (c : Bool) (v : (Γ.subdivide a).V) : Γ.V :=
  v.getD (cond c (Γ.tgt a) (Γ.src a))

/-- The target of the initial half of a dart: the new vertex for `a` and its reverse, and the
target of the dart otherwise. -/
theorem subdivide_tgt_inl (e : Γ.E) :
    (Γ.subdivide a).tgt (.inl e) = if e = a ∨ e = Γ.rev a then none else some (Γ.tgt e) := by
  split_ifs with h
  · exact subdivide_tgt_inl_of_eq_or_eq a h
  · rw [not_or] at h
    exact subdivide_tgt_inl_of_ne h.1 h.2

private theorem subdivideProj_spec (c : Bool) (y : (Γ.subdivide a).E) (e : Γ.E)
    (h : subdivideProj a c y = some e) :
    Γ.src e = subdivideProjV a c ((Γ.subdivide a).src y) ∧
      Γ.tgt e = subdivideProjV a c ((Γ.subdivide a).tgt y) := by
  simp only [subdivideProj] at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  obtain f | b | b := y <;> cases c <;>
    simp only [subdivide_tgt_inl, subdivideProjV, subdivideOrigin_inl, subdivideOrigin_inr,
      subdivide_tgt_inr_true, subdivide_tgt_inr_false,
      Option.getD_some, Bool.cond_true, Bool.cond_false] at hc ⊢ <;>
    (try split_ifs) <;> simp_all

private theorem subdivideProj_none (c : Bool) (y : (Γ.subdivide a).E)
    (h : subdivideProj a c y = none) :
    subdivideProjV a c ((Γ.subdivide a).src y) = subdivideProjV a c ((Γ.subdivide a).tgt y) := by
  obtain f | b | b := y <;> cases c <;>
    simp only [subdivideProj, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at h <;>
    rcases h with h | h <;> simp_all [subdivideProjV]

private theorem subdivideProj_injective (c : Bool) {y z : (Γ.subdivide a).E} {e : Γ.E}
    (hy : subdivideProj a c y = some e) (hz : subdivideProj a c z = some e) : y = z := by
  obtain f | b | b := y <;> obtain f' | b' | b' := z <;> cases c <;>
    simp only [subdivideProj, Option.ite_none_left_eq_some, not_or, Option.some.injEq] at hy hz <;>
    simp_all

private theorem subdivideProj_subdivideRev (c : Bool) (y : (Γ.subdivide a).E) :
    subdivideProj a c (Γ.subdivideRev a y) = (subdivideProj a c y).map Γ.rev := by
  have hne : ∀ e, e ≠ Γ.rev e := fun e h => Γ.rev_ne e h.symm
  obtain f | b | b := y
  · by_cases hf : f = a
    · subst hf
      cases c <;> simp [subdivideProj, hne]
    · by_cases hf' : f = Γ.rev a
      · subst hf'
        cases c <;> simp [subdivideProj, Γ.rev_ne]
      · have : Γ.rev f ≠ Γ.rev a := Γ.rev_injective.ne hf
        have : Γ.rev f ≠ a := fun h => hf' (by rw [← h, Γ.rev_rev])
        cases c <;> simp_all [subdivideProj, subdivideRev_inl_of_ne hf hf']
  all_goals cases c <;> simp [subdivideProj, Γ.rev_ne, hne]

/-- Subdividing an edge of an acyclic graph gives an acyclic graph. -/
theorem IsAcyclic.subdivide (h : Γ.IsAcyclic) : (Γ.subdivide a).IsAcyclic := by
  refine ((Γ.subdivide a).isAcyclic_iff_forall_mem_or_rev_mem_darts).2 fun x q => ?_
  -- Collapse the half of the subdivided edge that does not contain `x`.
  obtain ⟨c, hx⟩ : ∃ c, subdivideProj a c x = some (Γ.subdivideOrigin a x) := by
    obtain f | b | b := x
    · by_cases hf : f = a
      · exact ⟨true, by simp [subdivideProj, hf, (Γ.rev_ne a).symm]⟩
      · exact ⟨false, by simp [subdivideProj, hf]⟩
    · exact ⟨true, by simp [subdivideProj]⟩
    · exact ⟨false, by simp [subdivideProj]⟩
  refine Path.mem_or_rev_mem_darts_of_filterMap (subdivideProjV a c) (subdivideProj a c)
    (subdivideProj_spec a c) (subdivideProj_none a c) h hx
    (fun y hy => subdivideProj_injective a c hy hx) (fun y hy => ?_) q
  refine subdivideProj_injective a c hy ?_
  rw [subdivide_rev, subdivideProj_subdivideRev, hx, Option.map_some]

/-! ### From the subdivision to the graph -/

/-- The half of the subdivided edge at the source of `a`, a reversal-closed set of darts. -/
private def subdivideHalf : Set (Γ.subdivide a).E := {.inl a, .inr false}

private theorem subdivideHalf_rev :
    ∀ y ∈ subdivideHalf a, (Γ.subdivide a).rev y ∈ subdivideHalf a := by
  rintro y (rfl | rfl) <;> simp [subdivideHalf]

/-- The dart of the subdivision, outside the collapsed half, that keeps the name of a dart of `Γ`:
the half of the subdivided edge at the target of `a` for `a`, and the initial half otherwise. -/
private def subdivideCollapseDart (e : Γ.E) :
    ((Γ.subdivide a).collapse (subdivideHalf a) (subdivideHalf_rev a)).E :=
  ⟨if e = a then .inr true else .inl e, by split_ifs with h <;> simp [subdivideHalf, h]⟩

/-- The morphism from `Γ` to the collapse of its subdivision along the half of the subdivided edge
at the source of `a`. -/
private def subdivideCollapseHom :
    Γ.Hom ((Γ.subdivide a).collapse (subdivideHalf a) (subdivideHalf_rev a)) where
  mapV v := collapseVertex _ _ _ (some v)
  mapE := subdivideCollapseDart a
  map_src e := by
    rw [collapse_src]
    unfold subdivideCollapseDart
    split_ifs with h
    · subst h
      exact (collapseVertex_src_eq_tgt (subdivideHalf_rev e) (Or.inr rfl)).trans (by simp)
    · rfl
  map_rev e := by
    refine Subtype.ext ?_
    rw [collapse_rev_val, subdivide_rev]
    unfold subdivideCollapseDart
    by_cases h : e = a
    · simp [h, Γ.rev_ne]
    · by_cases h' : e = Γ.rev a
      · simp [h', Γ.rev_ne]
      · have : Γ.rev e ≠ a := fun hr => h' (by rw [← hr, Γ.rev_rev])
        simp [h, this, subdivideRev_inl_of_ne h h']

private theorem subdivideCollapseDart_injective :
    Function.Injective (subdivideCollapseDart a) := fun e f hef => by
  have := congrArg Subtype.val hef
  unfold subdivideCollapseDart at this
  by_cases he : e = a <;> by_cases hf : f = a <;> simp_all

/-- If the subdivision of an edge of a graph is acyclic, so is the graph. -/
private theorem isAcyclic_of_isAcyclic_subdivide (h : (Γ.subdivide a).IsAcyclic) :
    Γ.IsAcyclic :=
  IsAcyclic.comap (subdivideCollapseHom a)
    (fun _ _ _ hef => subdivideCollapseDart_injective a hef) (h.collapse _ _)

/-! ### Forests and trees -/

/-- A graph is acyclic exactly when the graph obtained by subdividing one of its edges is. -/
@[simp] theorem isAcyclic_subdivide_iff : (Γ.subdivide a).IsAcyclic ↔ Γ.IsAcyclic :=
  ⟨isAcyclic_of_isAcyclic_subdivide a, fun h => h.subdivide a⟩

/-- A graph is a tree exactly when the graph obtained by subdividing one of its edges is. -/
@[simp] theorem isTree_subdivide_iff : (Γ.subdivide a).IsTree ↔ Γ.IsTree := by
  rw [isTree_iff, isTree_iff, connected_subdivide_iff, isAcyclic_subdivide_iff]

/-- **Subdividing an edge of a tree gives a tree.** -/
theorem IsTree.subdivide (h : Γ.IsTree) : (Γ.subdivide a).IsTree :=
  (isTree_subdivide_iff a).2 h

/-! ### Darts crossed in the subdivision -/

/-- The projection that keeps the dart `e` of `Γ`: it collapses the half of the subdivided edge
that does not contain `Sum.inl e`. -/
private theorem subdivideProj_inl (e : Γ.E) :
    subdivideProj a (decide (e = a)) (.inl e) = some e := by
  by_cases h : e = a
  · subst h
    simp [subdivideProj, (Γ.rev_ne e).symm]
  · simp [subdivideProj, h]

/-- Every path of `Γ` is replaced by a path of the subdivision with the same endpoints, each of
whose darts lies on a dart of the given path. This strengthens Tau Ceti's
`TauCeti.SerreGraph.nonempty_subdivide_path`, whose construction it follows, with the darts of the
lift. -/
theorem exists_subdivide_path_subdivideOrigin_mem_darts {x y : Γ.V} (p : Γ.Path x y) :
    ∃ q : (Γ.subdivide a).Path (some x) (some y),
      ∀ z ∈ Path.darts _ q, Γ.subdivideOrigin a z ∈ Path.darts Γ p := by
  -- The vertex type of the subdivision reduces to `Option Γ.V`, which hides its quiver structure.
  let := (Γ.subdivide a).toQuiver
  induction p with
  | nil => exact ⟨.nil, fun z hz => by rw [Path.darts_nil] at hz; cases hz⟩
  | cons p f ih =>
    obtain ⟨q, hq⟩ := ih
    have he : ∀ z, Γ.subdivideOrigin a z = f.val → Γ.subdivideOrigin a z ∈ Path.darts Γ
        (p.cons f) := fun z hz => by simp [hz]
    have hq' : ∀ z ∈ Path.darts _ q, Γ.subdivideOrigin a z ∈ Path.darts Γ (p.cons f) :=
      fun z hz => by simp [hq z hz]
    obtain ⟨e, rfl, rfl⟩ := f
    by_cases h : e = a ∨ e = Γ.rev a
    · refine ⟨(q.cons ⟨.inl e, rfl, subdivide_tgt_inl_of_eq_or_eq a h⟩).cons
        ⟨Γ.subdivideLast a e, by rw [subdivideLast_of_eq_or_eq h, subdivide_src_inr],
          subdivide_tgt_subdivideLast a e⟩, fun z hz => ?_⟩
      rw [Path.darts_cons, Path.darts_cons, List.mem_append, List.mem_append,
        List.mem_singleton, List.mem_singleton] at hz
      rcases hz with (hz | rfl) | rfl
      · exact hq' z hz
      · exact he _ (subdivideOrigin_inl a e)
      · exact he _ (subdivideOrigin_subdivideLast a e)
    · rw [not_or] at h
      refine ⟨q.cons ⟨.inl e, rfl, subdivide_tgt_inl_of_ne h.1 h.2⟩, fun z hz => ?_⟩
      rw [Path.darts_cons, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hq' z hz
      · exact he _ (subdivideOrigin_inl a e)

/-- **Crossings between old vertices.** In a forest, a dart of `Γ` is crossed from `u` to `w`
exactly when its initial half is crossed from `u` to `w` in the subdivision. -/
theorem IsAcyclic.crosses_subdivide_some_some_iff (h : Γ.IsAcyclic) {u w : Γ.V} {e : Γ.E} :
    (Γ.subdivide a).Crosses (some u) (some w) (.inl e) ↔ Γ.Crosses u w e := by
  -- A dart of a forest is crossed exactly when every path between the two vertices passes
  -- through it. Paths of `Γ` lift to the subdivision, and paths of the subdivision project to `Γ`
  -- by collapsing the half of the subdivided edge that does not contain `Sum.inl e`.
  have hproj {x y : (Γ.subdivide a).V} (q : (Γ.subdivide a).Path x y) :=
    Path.exists_darts_eq_filterMap (subdivideProjV a (decide (e = a)))
      (subdivideProj a (decide (e = a))) (subdivideProj_spec a _) (subdivideProj_none a _) q
  refine ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨q⟩ := he.isBetween_src.nonempty_path
    obtain ⟨p, -⟩ := hproj q
    refine (h.crosses_iff_forall_mem_darts ⟨p⟩).2 fun p => ?_
    obtain ⟨q, hq⟩ := exists_subdivide_path_subdivideOrigin_mem_darts a p
    simpa using hq _ (((h.subdivide a).crosses_iff_forall_mem_darts ⟨q⟩).1 he q)
  · obtain ⟨q⟩ := nonempty_subdivide_path a he.isBetween_src.nonempty_path.some
    refine ((h.subdivide a).crosses_iff_forall_mem_darts ⟨q⟩).2 fun q => ?_
    obtain ⟨p, hp⟩ := hproj q
    have := (h.crosses_iff_forall_mem_darts ⟨p⟩).1 he p
    rw [hp, List.mem_filterMap] at this
    obtain ⟨z, hz, hze⟩ := this
    rwa [subdivideProj_injective a _ hze (subdivideProj_inl a e)] at hz

/-- **Crossings from an old vertex to the new one.** In a forest, the initial half of a dart `e` of
`Γ` is crossed from `u` to the new vertex of the subdivision exactly when `e` is crossed from `u`
to the source or to the target of `a`: the path from `u` to the middle of the edge of `a` is the
path to its farther end, stopped at the middle. -/
theorem IsAcyclic.crosses_subdivide_some_none_iff (h : Γ.IsAcyclic) {u : Γ.V} {e : Γ.E} :
    (Γ.subdivide a).Crosses (some u) none (.inl e) ↔
      Γ.Crosses u (Γ.src a) e ∨ Γ.Crosses u (Γ.tgt a) e := by
  -- The vertex type of the subdivision reduces to `Option Γ.V`, which hides its quiver structure.
  let := (Γ.subdivide a).toQuiver
  have hs := h.subdivide a
  -- The only dart crossed along the dart `d` of the subdivision is `d`.
  have hd (d) {x y : (Γ.subdivide a).V} (hx : (Γ.subdivide a).src d = x)
      (hy : (Γ.subdivide a).tgt d = y) {z} : (Γ.subdivide a).Crosses x y z ↔ z = d := by
    subst hx hy
    exact hs.crosses_src_tgt_iff d
  have hpath (b : Bool) : Nonempty ((Γ.subdivide a).Path none (some (cond b (Γ.tgt a) (Γ.src a))))
      := ⟨((Γ.subdivide a).dart (.inr b)).toPath.cast rfl (by cases b <;> simp)⟩
  refine ⟨fun he => ?_, fun he => ?_⟩
  · -- Follow the path on to the target of `a`, then, if it came through the reverse of `a`, on
    -- to the source of `a`.
    obtain ⟨q⟩ := he.isBetween_src.nonempty_path
    rcases hs.crosses_or_crosses he ⟨q.comp (hpath true).some⟩ with he' | he'
    · exact .inr ((h.crosses_subdivide_some_some_iff a).1 he')
    rw [hd (.inl (Γ.rev a)) (by simp) (by simp), Sum.inl.injEq] at he'
    subst he'
    rcases hs.crosses_or_crosses he ⟨q.comp (hpath false).some⟩ with he' | he'
    · exact .inl ((h.crosses_subdivide_some_some_iff a).1 he')
    rw [hd (.inl a) (by simp) (by simp), Sum.inl.injEq] at he'
    exact absurd he' (Γ.rev_ne a)
  · -- The dart from the new vertex to that end of `a` is not the initial half of `e`.
    obtain ⟨b, he⟩ : ∃ b, Γ.Crosses u (cond b (Γ.tgt a) (Γ.src a)) e := by
      rcases he with he | he
      · exact ⟨false, he⟩
      · exact ⟨true, he⟩
    have he := (h.crosses_subdivide_some_some_iff a).2 he
    obtain ⟨q⟩ := he.isBetween_src.nonempty_path
    have r : (Γ.subdivide a).Path (some (cond b (Γ.tgt a) (Γ.src a))) none :=
      ((Γ.subdivide a).dart (.inl (cond b (Γ.rev a) a))).toPath.cast
      (by cases b <;> simp) (by cases b <;> simp)
    rcases hs.crosses_or_crosses he ⟨q.comp r⟩ with he' | he'
    · exact he'
    · rw [hd (.inr b) (by simp) (by cases b <;> simp)] at he'
      exact absurd he' Sum.inl_ne_inr

/-- **Crossings from the new vertex.** In a forest, the dart of the subdivision from the new
vertex to an end of `a` is crossed from the new vertex to `w` exactly when the dart of `Γ` on which
it lies is crossed from its source to `w`. -/
theorem IsAcyclic.crosses_subdivide_none_some_iff (h : Γ.IsAcyclic) {w : Γ.V} (b : Bool) :
    (Γ.subdivide a).Crosses none (some w) (.inr b) ↔
      Γ.Crosses (Γ.src (Γ.subdivideOrigin a (.inr b))) w (Γ.subdivideOrigin a (.inr b)) := by
  -- Reverse the path, and use the crossings from `w` to the new vertex; a dart crossed towards
  -- its own source is not crossed at all.
  rw [← crosses_rev, subdivide_rev, subdivideRev_inr, h.crosses_subdivide_some_none_iff a]
  cases b
  · simp only [Bool.cond_false, subdivideOrigin_inr]
    rw [src_rev, crosses_rev, or_iff_right]
    exact fun he => not_crosses_self _ _ he.crosses_src
  · simp only [Bool.cond_true, subdivideOrigin_inr]
    rw [← crosses_rev (e := a), or_iff_left]
    exact fun he => by simpa using he.crosses_src

end TauCeti.SerreGraph

end
