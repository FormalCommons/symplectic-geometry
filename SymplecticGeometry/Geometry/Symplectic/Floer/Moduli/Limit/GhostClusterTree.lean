/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeCurve
import Mathlib.Topology.MetricSpace.Bounded
import SymplecticGeometry.Combinatorics.ParentForest
import SymplecticGeometry.Order.NestedOrDisjoint
import TauCeti.Order.NestedOrDisjoint
import TauCeti.Analysis.GhostTree
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The tree of rescaled differences of points that tend to one point

Let `z a ν`, for `a` in a finite type `s` with at least two elements, be points of the plane
`ℝ × ℝ`, pairwise distinct for each `ν`, which all tend to one point `q` as `ν → ∞`. This file
shows that, along a subsequence, they arrange into a rooted tree of bubble levels
(`SymplecticGeometry.Floer.BubbleLevelTree`) whose levels are *constant levels* and the elements
of `s`: every element of `s` is a leaf attached to a constant level, the root is a constant level,
every constant level has at least two children, and the bubbling point of each level on its parent
is the limit of the rescaled difference of its centre and its parent's centre, rescaled by the
parent's scale. The scale of every constant level tends to `0`, a child's scale is infinitely
smaller than its parent's, and the root's centres tend to `q`. Such a tree, with its centres and
scales, is a `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`, and
`SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_of_tendsto` finds one.

This is the combinatorial step of the rescaling argument at a point where marked points collide,
as in the proof of Theorem 5.3.1 of [McDuffSalamon2012]: the first scale is the spread of all the
points, points that come together faster than the scale of their level are grouped under a child
level, and so on.

## Route

The analysis is Tau Ceti's: `TauCeti.exists_strictMono_isGhostTree` gives, along a subsequence, a
laminar family `𝒞` of clusters of `s`, containing `s` itself, such that for every cluster the
differences of its points rescaled by the cluster's diameter converge to the differences of a limit
configuration of diameter one, in which two points coincide exactly when they lie together in a
smaller cluster (`TauCeti.IsGhostTree`). This file reads off the tree. Its constant levels are the
clusters, and its other levels are the elements of `s`. The parent of a level is the smallest
cluster that strictly contains it (a cluster, or the singleton of an element of `s`); laminarity
makes the clusters that strictly contain a given level a chain, so this smallest cluster is
contained in all of them. A cluster's scale is its diameter and its centre is one of its points;
the scale of a child cluster over that of its parent tends to `0` by
`TauCeti.IsGhostTree.tendsto_diam_div_diam_of_ssubset`. The children of a cluster land at
distinct points of its limit configuration because two of its points land together only inside a
smaller cluster, which lies inside one child; and a cluster has at least two children because
its limit configuration has two points at distance one.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`: a rooted tree of bubble levels, with
  centres and scales of its levels, that is a tree of rescaled differences of given points.

## Main results

* `SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_of_tendsto`: the tree of rescaled
  differences of finitely many pairwise distinct points that tend to one point.
* `SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_of_eventually_injective`: the same
  for points that are pairwise distinct only for all large indices.
* `SymplecticGeometry.Floer.exists_strictMono_forall_bubbleLevelTree_of_tendsto`: trees of
  rescaled differences for finitely many configurations of points, along one subsequence.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.comp_strictMono`,
  `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.of_comp`,
  `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.reindex`: such a tree stays one
  along a further subsequence, one for a subsequence of the points is one for the points, and one
  along `χ ∘ φ` is one along `φ` for the points read through `χ`.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.comp_equiv`: such a tree, reindexed
  by an equivalence of the index type of the points.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.add_const`: such a tree stays one
  when the points, their limit and the centres are all translated by one vector.
* `SymplecticGeometry.Floer.BubbleLevelTree.isRescalingTree_recenter_iff`: such a tree stays one
  with its root pinned at another point.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.tendsto_center_of_notMem_range`,
  `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.tendsto_center_add_smul`,
  `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.tendsto_apply`: in such a tree, the
  centres of every constant level, the points near them at a convergent rescaled position, and the
  points `z a` all tend to the limit point.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.nonempty`,
  `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.eq_of_tendsto`: such a tree has
  points, so its limit point is the limit of its points.
* `BubbleLevelTree.IsRescalingTree.exists_isAncestor_apply`: below every level of such a tree
  there is a level `e a`.
* `BubbleLevelTree.IsRescalingTree.tendsto_smul_sub_center_of_isAncestor`,
  `BubbleLevelTree.IsRescalingTree.tendsto_smul_center_add_smul_sub_center_of_isAncestor`:
  seen from a level `y`, with its centre and scale, points whose rescaled differences with the
  centres of a constant level below a child `b` of `y` converge, such as the points near those
  centres, tend to the place of `b`. The descent from `y` is
  `SymplecticGeometry.Floer.BubbleLevelTree.tendsto_of_isAncestor`, which the trees of levels of
  `MovingPoint.lean` use too, with the step
  `BubbleLevelTree.IsRescalingTree.tendsto_smul_sub_center_of_parent_eq_some`.
* `BubbleLevelTree.IsRescalingTree.tendsto_smul_center_sub_center_of_isAncestor`,
  `BubbleLevelTree.IsRescalingTree.tendsto_scale_div_of_isAncestor`: seen from a level `y`, the
  centres of a constant level below a child `b` of `y` tend to the place of `b`, and its scales
  are infinitely smaller than those of `y`.
* `BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne`,
  `BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne_of_eventually_ne`:
  points near the centres of two constant levels, at rescaled positions whose limits are not
  places of children of their level that are ancestors of the other level, are eventually
  distinct, unless the levels and the limits agree; on one level, points at eventually distinct
  rescaled positions are eventually distinct.
* `BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne_of_ne`: the same for fixed
  points of the plane, each of which is not the place of a child of its level that is an
  ancestor of the other level.
* `BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne_apply`: a point near the
  centres of a constant level, at a rescaled position whose limit is not the place of a child of
  the level, is eventually none of the points `z a`.
* `BubbleLevelTree.IsRescalingTree.eventually_apply_ne`: distinct points `z a` and `z a'` of
  such a tree are eventually distinct, so the family `z` is injective
  (`BubbleLevelTree.IsRescalingTree.injective`).
* `BubbleLevelTree.IsRescalingTree.tendsto_norm_smul_center_add_smul_sub_apply`: if the points
  `z a` other than `z a₀` are far from `z a₀` at a scale `δ`, that is, their differences with
  `z a₀` divided by `δ` tend to infinity in norm, then so are the points near the centres of a
  constant level, at a rescaled position whose limit is not the place of a child of the level.
  The step is `BubbleLevelTree.IsRescalingTree.tendsto_norm_smul_sub_apply_of_parent_eq_some`,
  at a level with two children, with
  `BubbleLevelTree.IsRescalingTree.tendsto_smul_apply_sub_center_of_isAncestor` for the points
  below a child.
* `BubbleLevelTree.IsRescalingTree.tendsto_div_scale_of_isAncestor`: under the same hypothesis,
  `δ` is infinitely smaller than the scales of every constant level above `e a₀`, since two of its
  children carry `z a₀` and another point.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 and Appendix D.
-/

open Filter Function Metric Set Topology TauCeti
open scoped Finset

namespace SymplecticGeometry.Floer

section ClusterLevels

variable {s : Type} {𝒞 : Finset (Finset s)}

/-- The levels of the tree of a family of clusters: the clusters and the elements of `s`. -/
private abbrev ClusterLevel (𝒞 : Finset (Finset s)) : Type := {C // C ∈ 𝒞} ⊕ s

/-- The points of `s` that a level carries: the cluster itself, or the singleton of an element. -/
private def levelSet : ClusterLevel 𝒞 → Finset s
  | .inl C => C.val
  | .inr a => {a}

private theorem levelSet_inl (C : {C // C ∈ 𝒞}) : levelSet (.inl C) = C.val := rfl

private theorem levelSet_inr (a : s) : levelSet (𝒞 := 𝒞) (.inr a) = {a} := rfl

private theorem nestedOrDisjoint_levelSet (hlam : ∀ S ∈ 𝒞, ∀ T ∈ 𝒞, NestedOrDisjoint S T)
    (i j : ClusterLevel 𝒞) : NestedOrDisjoint (levelSet i) (levelSet j) := by
  rcases i with C | a
  · rcases j with D | b
    · exact hlam _ C.property _ D.property
    · exact (Finset.nestedOrDisjoint_singleton_left b _).symm
  · exact Finset.nestedOrDisjoint_singleton_left a _

private theorem levelSet_nonempty (htwo : ∀ C ∈ 𝒞, 1 < #C) (i : ClusterLevel 𝒞) :
    (levelSet i).Nonempty := by
  rcases i with C | a
  · exact Finset.card_pos.1 (zero_lt_one.trans (htwo _ C.property))
  · exact Finset.singleton_nonempty a

private theorem levelSet_injective (htwo : ∀ C ∈ 𝒞, 1 < #C) :
    Injective (levelSet (𝒞 := 𝒞)) := by
  rintro (C | a) (D | b) h
  · exact congrArg _ (Subtype.ext h)
  · have := htwo _ C.property
    rw [levelSet_inl, levelSet_inr] at h
    simp [h] at this
  · have := htwo _ D.property
    rw [levelSet_inl, levelSet_inr] at h
    simp [← h] at this
  · rw [levelSet_inr, levelSet_inr, Finset.singleton_inj] at h
    rw [h]

open Classical in
/-- The parent of a level: the smallest cluster that strictly contains it, or `none` when no
cluster does. -/
private noncomputable def levelParent (i : ClusterLevel 𝒞) : Option (ClusterLevel 𝒞) :=
  if h : (𝒞.filter (levelSet i ⊂ ·)).Nonempty then
    some (.inl ⟨(Finset.exists_min_image _ Finset.card h).choose,
      (Finset.mem_filter.1 (Finset.exists_min_image _ Finset.card h).choose_spec.1).1⟩)
  else none

private theorem levelParent_eq_none_iff {i : ClusterLevel 𝒞} :
    levelParent i = none ↔ ∀ U ∈ 𝒞, ¬levelSet i ⊂ U := by
  classical
  unfold levelParent
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨U, hU⟩ := h
    exact ⟨U, (Finset.mem_filter.1 hU).1, (Finset.mem_filter.1 hU).2⟩
  · simp only [true_iff]
    intro U hU hiU
    exact h ⟨U, Finset.mem_filter.2 ⟨hU, hiU⟩⟩

private theorem levelParent_eq_some_inl {i j : ClusterLevel 𝒞} (h : levelParent i = some j) :
    ∃ P : {C // C ∈ 𝒞}, j = .inl P := by
  classical
  unfold levelParent at h
  split_ifs at h
  exact ⟨_, (Option.some_inj.1 h).symm⟩

private theorem levelParent_eq_some_iff (hlam : ∀ S ∈ 𝒞, ∀ T ∈ 𝒞, NestedOrDisjoint S T)
    (htwo : ∀ C ∈ 𝒞, 1 < #C) {i : ClusterLevel 𝒞} {P : {C // C ∈ 𝒞}} :
    levelParent i = some (.inl P) ↔
      levelSet i ⊂ P.val ∧ ∀ U ∈ 𝒞, levelSet i ⊂ U → P.val ⊆ U := by
  classical
  have hne := levelSet_nonempty htwo i
  unfold levelParent
  split_ifs with h
  · obtain ⟨hM, hmin⟩ := (Finset.exists_min_image _ Finset.card h).choose_spec
    set M := (Finset.exists_min_image _ Finset.card h).choose
    obtain ⟨hM𝒞, hiM⟩ := Finset.mem_filter.1 hM
    have hsub : ∀ U ∈ 𝒞, levelSet i ⊂ U → M ⊆ U := fun U hU hiU ↦
      (hlam M hM𝒞 U hU).subset_of_card_le hne hiM.subset hiU.subset
        (hmin U (Finset.mem_filter.2 ⟨hU, hiU⟩))
    simp only [Option.some.injEq, Sum.inl.injEq]
    constructor
    · rintro rfl
      exact ⟨hiM, hsub⟩
    · rintro ⟨hiP, hP⟩
      exact Subtype.ext ((hsub _ P.property hiP).antisymm (hP _ hM𝒞 hiM))
  · simp only [false_iff, not_and]
    exact fun hiP _ ↦ h ⟨P.val, Finset.mem_filter.2 ⟨P.property, hiP⟩⟩

private theorem levelSet_ssubset_of_levelParent_eq_some
    (hlam : ∀ S ∈ 𝒞, ∀ T ∈ 𝒞, NestedOrDisjoint S T) (htwo : ∀ C ∈ 𝒞, 1 < #C)
    {i j : ClusterLevel 𝒞} (h : levelParent i = some j) : levelSet i ⊂ levelSet j := by
  obtain ⟨P, rfl⟩ := levelParent_eq_some_inl h
  exact ((levelParent_eq_some_iff hlam htwo).1 h).1

/-- A cluster strictly inside the parent `P` of a level `i` and meeting `i` lies inside `i`. -/
private theorem subset_levelSet_of_levelParent_eq_some
    (hlam : ∀ S ∈ 𝒞, ∀ T ∈ 𝒞, NestedOrDisjoint S T) (htwo : ∀ C ∈ 𝒞, 1 < #C)
    {i : ClusterLevel 𝒞} {P : {C // C ∈ 𝒞}} (h : levelParent i = some (.inl P)) {U : Finset s}
    (hU : U ∈ 𝒞) (hUP : U ⊂ P.val) {x : s} (hxU : x ∈ U) (hxi : x ∈ levelSet i) :
    U ⊆ levelSet i := by
  obtain ⟨-, hmin⟩ := (levelParent_eq_some_iff hlam htwo).1 h
  rcases nestedOrDisjoint_def.1 (nestedOrDisjoint_levelSet hlam i (.inl ⟨U, hU⟩)) with
      h' | h' | h'
  · rw [levelSet_inl] at h'
    rcases h'.eq_or_ssubset with h'' | h''
    · exact h''.ge
    · exact absurd (hmin U hU h'') (not_subset_of_ssubset hUP)
  · exact h'
  · exact absurd hxU (Finset.disjoint_left.1 h' hxi)

/-- Two children of one cluster whose sets meet are equal. -/
private theorem eq_of_levelParent_eq_some (hlam : ∀ S ∈ 𝒞, ∀ T ∈ 𝒞, NestedOrDisjoint S T)
    (htwo : ∀ C ∈ 𝒞, 1 < #C) {i i' : ClusterLevel 𝒞} {P : {C // C ∈ 𝒞}}
    (hi : levelParent i = some (.inl P)) (hi' : levelParent i' = some (.inl P)) {x : s}
    (hx : x ∈ levelSet i) (hx' : x ∈ levelSet i') : i = i' := by
  -- Of two nested children, the smaller is strictly inside the larger, a cluster below `P`.
  have key : ∀ {i i' : ClusterLevel 𝒞}, levelParent i = some (.inl P) →
      levelParent i' = some (.inl P) → levelSet i ⊆ levelSet i' → i = i' := by
    intro i i' hi hi' hsub
    refine levelSet_injective htwo (hsub.eq_or_ssubset.resolve_right fun hss ↦ ?_)
    obtain ⟨hi'P, -⟩ := (levelParent_eq_some_iff hlam htwo).1 hi'
    obtain ⟨-, hmin⟩ := (levelParent_eq_some_iff hlam htwo).1 hi
    rcases i' with D | b
    · exact not_subset_of_ssubset hi'P (hmin _ D.property hss)
    · rw [levelSet_inr, Finset.ssubset_singleton_iff] at hss
      exact (levelSet_nonempty htwo i).ne_empty hss
  rcases nestedOrDisjoint_def.1 (nestedOrDisjoint_levelSet hlam i i') with h | h | h
  · exact key hi hi' h
  · exact (key hi' hi h).symm
  · exact absurd hx' (Finset.disjoint_left.1 h hx)

/-- Every point of a cluster `P` lies in a child of `P`: the largest cluster strictly inside `P`
that contains it, or, if there is none, the point itself. -/
private theorem exists_levelParent_eq_some_mem (hlam : ∀ S ∈ 𝒞, ∀ T ∈ 𝒞, NestedOrDisjoint S T)
    (htwo : ∀ C ∈ 𝒞, 1 < #C) (P : {C // C ∈ 𝒞}) {k : s} (hk : k ∈ P.val) :
    ∃ i : ClusterLevel 𝒞, levelParent i = some (.inl P) ∧ k ∈ levelSet i := by
  classical
  set F := 𝒞.filter fun U ↦ k ∈ U ∧ U ⊂ P.val
  -- A cluster `V` containing `k` that is not above `P` lies in `F`.
  have hF' : ∀ V ∈ 𝒞, k ∈ V → ¬P.val ⊆ V → V ∈ F := fun V hV hkV hPV ↦ by
    refine Finset.mem_filter.2 ⟨hV, hkV, ?_⟩
    rcases nestedOrDisjoint_def.1 (hlam V hV P.val P.property) with h | h | h
    · exact h.ssubset_of_ne fun h' ↦ hPV h'.ge
    · exact absurd h hPV
    · exact absurd hk (Finset.disjoint_left.1 h hkV)
  rcases F.eq_empty_or_nonempty with hF | hF
  · refine ⟨.inr k, (levelParent_eq_some_iff hlam htwo).2 ⟨?_, fun U hU hkU ↦ ?_⟩,
      Finset.mem_singleton_self k⟩
    · rw [levelSet_inr]
      refine (Finset.singleton_subset_iff.2 hk).ssubset_of_ne fun h ↦ ?_
      have := htwo _ P.property
      rw [← h, Finset.card_singleton] at this
      exact lt_irrefl _ this
    · by_contra hPU
      rw [levelSet_inr] at hkU
      have := hF' U hU (Finset.singleton_subset_iff.1 hkU.subset) hPU
      rw [hF] at this
      exact Finset.notMem_empty _ this
  · obtain ⟨M, hMF, hmax⟩ := Finset.exists_max_image F Finset.card hF
    obtain ⟨hM, hkM, hMP⟩ := Finset.mem_filter.1 hMF
    refine ⟨.inl ⟨M, hM⟩, (levelParent_eq_some_iff hlam htwo).2 ⟨hMP, fun V hV hMV ↦ ?_⟩,
      hkM⟩
    by_contra hPV
    exact absurd (hmax V (hF' V hV (hMV.subset hkM) hPV)) (not_le.2 (Finset.card_lt_card hMV))

private theorem wellFounded_levelParent (hlam : ∀ S ∈ 𝒞, ∀ T ∈ 𝒞, NestedOrDisjoint S T)
    (htwo : ∀ C ∈ 𝒞, 1 < #C) :
    WellFounded fun i j : ClusterLevel 𝒞 ↦ levelParent i = some j :=
  Subrelation.wf (fun h ↦ Finset.card_lt_card (levelSet_ssubset_of_levelParent_eq_some hlam htwo h))
    (measure fun i : ClusterLevel 𝒞 ↦ #(levelSet i)).wf

/-- The point of `s` that represents a level: a chosen point of a cluster, or the element. -/
private noncomputable def levelRep (hne : ∀ C ∈ 𝒞, C.Nonempty) : ClusterLevel 𝒞 → s
  | .inl C => (hne C.val C.property).choose
  | .inr a => a

private theorem levelRep_inr (hne : ∀ C ∈ 𝒞, C.Nonempty) (a : s) :
    levelRep hne (.inr a) = a := rfl

private theorem levelRep_mem (hne : ∀ C ∈ 𝒞, C.Nonempty) (i : ClusterLevel 𝒞) :
    levelRep hne i ∈ levelSet i := by
  rcases i with C | a
  · exact (hne C.val C.property).choose_spec
  · exact Finset.mem_singleton_self a

/-- The bubbling point of a level on its parent's limit configuration `ζ`: the difference of the
points where its representative and its parent's land, and `w₀` at the root. -/
private noncomputable def levelW (r : ClusterLevel 𝒞 → s) (ζ : Finset s → s → ℝ × ℝ)
    (w₀ : ℝ × ℝ) (i : ClusterLevel 𝒞) : ℝ × ℝ :=
  match levelParent i with
  | some j => ζ (levelSet j) (r i) - ζ (levelSet j) (r j)
  | none => w₀

private theorem levelW_of_levelParent_eq_some {r : ClusterLevel 𝒞 → s}
    {ζ : Finset s → s → ℝ × ℝ} {w₀ : ℝ × ℝ} {i j : ClusterLevel 𝒞} (h : levelParent i = some j) :
    levelW r ζ w₀ i = ζ (levelSet j) (r i) - ζ (levelSet j) (r j) := by
  simp only [levelW, h]

private theorem levelW_of_levelParent_eq_none {r : ClusterLevel 𝒞 → s}
    {ζ : Finset s → s → ℝ × ℝ} {w₀ : ℝ × ℝ} {i : ClusterLevel 𝒞} (h : levelParent i = none) :
    levelW r ζ w₀ i = w₀ := by
  simp only [levelW, h]

/-- The only level without a parent is the cluster of all points. -/
private theorem levelParent_eq_none_iff_eq_univ [Fintype s] (hs : 1 < Fintype.card s)
    (huniv : Finset.univ ∈ 𝒞) {i : ClusterLevel 𝒞} :
    levelParent i = none ↔ i = .inl ⟨Finset.univ, huniv⟩ := by
  rw [levelParent_eq_none_iff]
  constructor
  · intro h
    by_contra hi
    refine h _ huniv (Finset.ssubset_univ_iff.2 fun h' ↦ hi ?_)
    rcases i with C | a
    · exact congrArg _ (Subtype.ext h')
    · rw [← Finset.card_univ, ← h', levelSet_inr, Finset.card_singleton] at hs
      exact absurd hs (lt_irrefl _)
  · rintro rfl U - hU
    exact hU.2 (Finset.subset_univ _)

variable {ζ : Finset s → s → ℝ × ℝ}

/-- If two points of a cluster `P` that lie together in a smaller cluster land at the same point
of `ζ P`, then every point of a child of `P` lands where the child's representative does. -/
private theorem apply_eq_apply_levelRep (hlam : ∀ S ∈ 𝒞, ∀ T ∈ 𝒞, NestedOrDisjoint S T)
    (htwo : ∀ C ∈ 𝒞, 1 < #C) (hne : ∀ C ∈ 𝒞, C.Nonempty)
    (hζ : ∀ P ∈ 𝒞, ∀ k ∈ P, ∀ l ∈ P, (∃ U ∈ 𝒞, U ⊂ P ∧ k ∈ U ∧ l ∈ U) → ζ P k = ζ P l)
    {i : ClusterLevel 𝒞} {P : {C // C ∈ 𝒞}} (hi : levelParent i = some (.inl P)) {k : s}
    (hk : k ∈ levelSet i) : ζ P.val k = ζ P.val (levelRep hne i) := by
  obtain ⟨hiP, -⟩ := (levelParent_eq_some_iff hlam htwo).1 hi
  rcases i with C | a
  · exact hζ P.val P.property k (hiP.subset hk) _ (hiP.subset (levelRep_mem hne _))
      ⟨C.val, C.property, hiP, hk, levelRep_mem hne _⟩
  · rw [levelSet_inr, Finset.mem_singleton] at hk
    rw [hk, levelRep_inr]

/-- If two points of a cluster `P` land together on `ζ P` only when they are equal or lie
together in a smaller cluster, then distinct children of `P` have distinct bubbling points. -/
private theorem injOn_levelW (hlam : ∀ S ∈ 𝒞, ∀ T ∈ 𝒞, NestedOrDisjoint S T)
    (htwo : ∀ C ∈ 𝒞, 1 < #C) (hne : ∀ C ∈ 𝒞, C.Nonempty)
    (hζ : ∀ P ∈ 𝒞, ∀ k ∈ P, ∀ l ∈ P, ζ P k = ζ P l → k = l ∨ ∃ U ∈ 𝒞, U ⊂ P ∧ k ∈ U ∧ l ∈ U)
    (w₀ : ℝ × ℝ) (j : ClusterLevel 𝒞) :
    InjOn (levelW (levelRep hne) ζ w₀) {i | levelParent i = some j} := by
  intro i hi i' hi' hii'
  rw [Set.mem_ofPred_eq] at hi hi'
  obtain ⟨P, rfl⟩ := levelParent_eq_some_inl hi
  have heq : ζ P.val (levelRep hne i) = ζ P.val (levelRep hne i') := by
    simpa only [levelW_of_levelParent_eq_some hi, levelW_of_levelParent_eq_some hi',
      levelSet_inl, sub_left_inj] using hii'
  have hri := ((levelParent_eq_some_iff hlam htwo).1 hi).1.subset (levelRep_mem hne i)
  have hri' := ((levelParent_eq_some_iff hlam htwo).1 hi').1.subset (levelRep_mem hne i')
  rcases hζ P.val P.property _ hri _ hri' heq with h | ⟨U, hU, hUP, hiU, hi'U⟩
  · exact eq_of_levelParent_eq_some hlam htwo hi hi' (levelRep_mem hne i)
      (h ▸ levelRep_mem hne i')
  · exact eq_of_levelParent_eq_some hlam htwo hi hi'
      (subset_levelSet_of_levelParent_eq_some hlam htwo hi hU hUP hiU (levelRep_mem hne i) hi'U)
      (levelRep_mem hne i')

/-- The rooted tree of bubble levels of a laminar family of clusters of `s` that contains `s`:
its levels are the clusters and the elements of `s`, the parent of a level is the smallest
cluster that strictly contains it, and its bubbling points are given by `levelW`. -/
private noncomputable def clusterTree [Fintype s] (hs : 1 < Fintype.card s)
    (hlam : ∀ S ∈ 𝒞, ∀ T ∈ 𝒞, NestedOrDisjoint S T) (htwo : ∀ C ∈ 𝒞, 1 < #C)
    (hne : ∀ C ∈ 𝒞, C.Nonempty) (huniv : Finset.univ ∈ 𝒞)
    (hζ : ∀ P ∈ 𝒞, ∀ k ∈ P, ∀ l ∈ P, ζ P k = ζ P l → k = l ∨ ∃ U ∈ 𝒞, U ⊂ P ∧ k ∈ U ∧ l ∈ U)
    (w₀ : ℝ × ℝ) : BubbleLevelTree w₀ where
  ι := ClusterLevel 𝒞
  fintype := by classical infer_instance
  root := .inl ⟨Finset.univ, huniv⟩
  parent := levelParent
  parent_eq_none_iff _ := levelParent_eq_none_iff_eq_univ hs huniv
  wellFounded_parent := wellFounded_levelParent hlam htwo
  w := levelW (levelRep hne) ζ w₀
  w_root := levelW_of_levelParent_eq_none ((levelParent_eq_none_iff_eq_univ hs huniv).2 rfl)
  injOn_w := injOn_levelW hlam htwo hne hζ w₀

section clusterTree

variable [Fintype s] {hs : 1 < Fintype.card s} {hlam : ∀ S ∈ 𝒞, ∀ T ∈ 𝒞, NestedOrDisjoint S T}
  {htwo : ∀ C ∈ 𝒞, 1 < #C} {hne : ∀ C ∈ 𝒞, C.Nonempty} {huniv : Finset.univ ∈ 𝒞}
  {hζ : ∀ P ∈ 𝒞, ∀ k ∈ P, ∀ l ∈ P, ζ P k = ζ P l → k = l ∨ ∃ U ∈ 𝒞, U ⊂ P ∧ k ∈ U ∧ l ∈ U}
  {w₀ : ℝ × ℝ}

private theorem clusterTree_root :
    (clusterTree hs hlam htwo hne huniv hζ w₀).root = .inl ⟨Finset.univ, huniv⟩ :=
  rfl

private theorem clusterTree_parent (i : ClusterLevel 𝒞) :
    (clusterTree hs hlam htwo hne huniv hζ w₀).parent i = levelParent i :=
  rfl

private theorem clusterTree_w (i : ClusterLevel 𝒞) :
    (clusterTree hs hlam htwo hne huniv hζ w₀).w i = levelW (levelRep hne) ζ w₀ i :=
  rfl

end clusterTree

end ClusterLevels

end SymplecticGeometry.Floer

public section

open Filter Function Metric Set Topology TauCeti
open scoped Finset

namespace SymplecticGeometry.Floer

namespace BubbleLevelTree

variable {w₀ : ℝ × ℝ} {s : Type*}

/-- **A tree of rescaled differences** of the points `z a ν ∈ ℝ × ℝ`, for `a ∈ s`, tending to `q`
along the subsequence `φ`. The embedding `e` makes the elements of `s` levels of `T`; the other
levels, the *constant levels*, have centres `c j ν` and scales `ε j ν`, and

* the root is a constant level, and an element of `s` has no child, so that its parent is a
  constant level;
* every constant level has positive scales, which tend to `0` along `φ`, and the root's centres
  tend to `q` along `φ`;
* a constant level `i` with parent `j` has `(ε j (φ ν))⁻¹ • (c i (φ ν) - c j (φ ν)) → T.w i` and
  `ε i (φ ν) / ε j (φ ν) → 0`;
* an element `a` of `s` with parent `j` has `(ε j (φ ν))⁻¹ • (z a (φ ν) - c j (φ ν)) → T.w (e a)`;
* every constant level has at least two children.

The centres and scales of the levels `e a` play no role. -/
structure IsRescalingTree (T : BubbleLevelTree w₀) (z : s → ℕ → ℝ × ℝ) (q : ℝ × ℝ) (φ : ℕ → ℕ)
    (e : s ↪ T.ι) (c : T.ι → ℕ → ℝ × ℝ) (ε : T.ι → ℕ → ℝ) : Prop where
  /-- The root is a constant level. -/
  root_notMem_range : T.root ∉ range e
  /-- An element of `s` has no child. -/
  parent_ne_some_apply (a : s) (i : T.ι) : T.parent i ≠ some (e a)
  /-- The scales of a constant level are positive. -/
  scale_pos {j : T.ι} (hj : j ∉ range e) (ν : ℕ) : 0 < ε j ν
  /-- The scales of a constant level tend to `0` along `φ`. -/
  tendsto_scale {j : T.ι} (hj : j ∉ range e) : Tendsto (fun ν ↦ ε j (φ ν)) atTop (𝓝 0)
  /-- The centres of the root tend to `q` along `φ`. -/
  tendsto_center_root : Tendsto (fun ν ↦ c T.root (φ ν)) atTop (𝓝 q)
  /-- A constant level is found on its parent at the limit of the differences of their centres,
  rescaled by the parent's scales. -/
  tendsto_center {i : T.ι} (hi : i ∉ range e) {j : T.ι} (h : T.parent i = some j) :
    Tendsto (fun ν ↦ (ε j (φ ν))⁻¹ • (c i (φ ν) - c j (φ ν))) atTop (𝓝 (T.w i))
  /-- The scales of a constant level are infinitely smaller than those of its parent. -/
  tendsto_scale_div {i : T.ι} (hi : i ∉ range e) {j : T.ι} (h : T.parent i = some j) :
    Tendsto (fun ν ↦ ε i (φ ν) / ε j (φ ν)) atTop (𝓝 0)
  /-- An element `a` of `s` is found on its parent at the limit of the differences of `z a` and
  the parent's centres, rescaled by the parent's scales. -/
  tendsto_point {a : s} {j : T.ι} (h : T.parent (e a) = some j) :
    Tendsto (fun ν ↦ (ε j (φ ν))⁻¹ • (z a (φ ν) - c j (φ ν))) atTop (𝓝 (T.w (e a)))
  /-- Every constant level has at least two children. -/
  two_le_natCard {j : T.ι} (hj : j ∉ range e) : 2 ≤ Nat.card {b // T.parent b = some j}


namespace IsRescalingTree

variable {T : BubbleLevelTree w₀} {z : s → ℕ → ℝ × ℝ} {q : ℝ × ℝ} {φ : ℕ → ℕ} {e : s ↪ T.ι}
  {c : T.ι → ℕ → ℝ × ℝ} {ε : T.ι → ℕ → ℝ}

/-- **A tree of rescaled differences stays one along a further subsequence** `φ ∘ ψ`, with the
same levels, centres and scales. -/
theorem comp_strictMono (h : T.IsRescalingTree z q φ e c ε) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    T.IsRescalingTree z q (φ ∘ ψ) e c ε where
  root_notMem_range := h.root_notMem_range
  parent_ne_some_apply := h.parent_ne_some_apply
  scale_pos := h.scale_pos
  tendsto_scale hj := (h.tendsto_scale hj).comp hψ.tendsto_atTop
  tendsto_center_root := h.tendsto_center_root.comp hψ.tendsto_atTop
  tendsto_center {_} hi {_} hij := (h.tendsto_center hi hij).comp hψ.tendsto_atTop
  tendsto_scale_div {_} hi {_} hij := (h.tendsto_scale_div hi hij).comp hψ.tendsto_atTop
  tendsto_point hj := (h.tendsto_point hj).comp hψ.tendsto_atTop
  two_le_natCard := h.two_le_natCard

/-- In a tree of rescaled differences, no element of `s` is the root. -/
theorem apply_ne_root (h : T.IsRescalingTree z q φ e c ε) (a : s) : e a ≠ T.root :=
  fun ha ↦ h.root_notMem_range ⟨a, ha⟩

/-- **A tree of rescaled differences of a subsequence of the points.** If `T` is a tree of
rescaled differences of the points `z a (φ₀ ν)` along `φ`, it is one of the points `z a` along
`φ₀ ∘ φ`, with the centres and scales read through a left inverse of the injective `φ₀`. -/
theorem of_comp {φ₀ : ℕ → ℕ} (hφ₀ : Injective φ₀)
    (h : T.IsRescalingTree (fun a ν ↦ z a (φ₀ ν)) q φ e c ε) :
    T.IsRescalingTree z q (φ₀ ∘ φ) e (fun j n ↦ c j (invFun φ₀ n))
      (fun j n ↦ ε j (invFun φ₀ n)) := by
  have hl (n : ℕ) : invFun φ₀ (φ₀ n) = n := leftInverse_invFun hφ₀ n
  exact
  { root_notMem_range := h.root_notMem_range
    parent_ne_some_apply := h.parent_ne_some_apply
    scale_pos := fun hj _ ↦ h.scale_pos hj _
    tendsto_scale := fun hj ↦ by simpa only [comp_apply, hl] using h.tendsto_scale hj
    tendsto_center_root := by simpa only [comp_apply, hl] using h.tendsto_center_root
    tendsto_center := fun {_} hi {_} hij ↦ by
      simpa only [comp_apply, hl] using h.tendsto_center hi hij
    tendsto_scale_div := fun {_} hi {_} hij ↦ by
      simpa only [comp_apply, hl] using h.tendsto_scale_div hi hij
    tendsto_point := fun hj ↦ by simpa only [comp_apply, hl] using h.tendsto_point hj
    two_le_natCard := h.two_le_natCard }

/-- **A tree of rescaled differences read in the indexing of a subsequence.** If `T` is a tree
of rescaled differences of the points `z a` along `χ ∘ φ`, it is one of the points `z a (χ ν)`
along `φ`, with the centres `c j (χ ν)` and the scales `ε j (χ ν)`. No hypothesis on `χ` is
needed; `of_comp` goes the other way. -/
theorem reindex {χ : ℕ → ℕ} (h : T.IsRescalingTree z q (χ ∘ φ) e c ε) :
    T.IsRescalingTree (fun a ν ↦ z a (χ ν)) q φ e (fun j ν ↦ c j (χ ν))
      (fun j ν ↦ ε j (χ ν)) where
  root_notMem_range := h.root_notMem_range
  parent_ne_some_apply := h.parent_ne_some_apply
  scale_pos hj _ := h.scale_pos hj _
  tendsto_scale hj := by simpa only [comp_apply] using h.tendsto_scale hj
  tendsto_center_root := by simpa only [comp_apply] using h.tendsto_center_root
  tendsto_center {_} hi {_} hij := by simpa only [comp_apply] using h.tendsto_center hi hij
  tendsto_scale_div {_} hi {_} hij := by
    simpa only [comp_apply] using h.tendsto_scale_div hi hij
  tendsto_point hj := by simpa only [comp_apply] using h.tendsto_point hj
  two_le_natCard := h.two_le_natCard

/-- **A tree of rescaled differences, reindexed by an equivalence** `σ : s' ≃ s`: the points
`z (σ a)` form the same tree, with the embedding `e ∘ σ`. -/
theorem comp_equiv (h : T.IsRescalingTree z q φ e c ε) {s' : Type*} (σ : s' ≃ s) :
    T.IsRescalingTree (fun a ν ↦ z (σ a) ν) q φ (σ.toEmbedding.trans e) c ε := by
  have hr : range (σ.toEmbedding.trans e) = range e := σ.surjective.range_comp e
  exact
  { root_notMem_range := hr ▸ h.root_notMem_range
    parent_ne_some_apply := fun a ↦ h.parent_ne_some_apply (σ a)
    scale_pos := fun hj ↦ h.scale_pos (hr ▸ hj)
    tendsto_scale := fun hj ↦ h.tendsto_scale (hr ▸ hj)
    tendsto_center_root := h.tendsto_center_root
    tendsto_center := fun {_} hi {_} hij ↦ h.tendsto_center (hr ▸ hi) hij
    tendsto_scale_div := fun {_} hi {_} hij ↦ h.tendsto_scale_div (hr ▸ hi) hij
    tendsto_point := fun hj ↦ h.tendsto_point hj
    two_le_natCard := fun hj ↦ h.two_le_natCard (hr ▸ hj) }

/-- **A tree of rescaled differences of translated points.** If `T` is a tree of rescaled
differences of the points `z a` tending to `q`, it is one of the points `z a + v` tending to
`q + v`, with the centres `c j + v` and the same scales: the rescaled differences do not change. -/
theorem add_const (h : T.IsRescalingTree z q φ e c ε) (v : ℝ × ℝ) :
    T.IsRescalingTree (fun a ν ↦ z a ν + v) (q + v) φ e (fun j ν ↦ c j ν + v) ε where
  root_notMem_range := h.root_notMem_range
  parent_ne_some_apply := h.parent_ne_some_apply
  scale_pos := h.scale_pos
  tendsto_scale := h.tendsto_scale
  tendsto_center_root := h.tendsto_center_root.add_const v
  tendsto_center {_} hi {_} hij := by
    simpa only [add_sub_add_right_eq_sub] using h.tendsto_center hi hij
  tendsto_scale_div := h.tendsto_scale_div
  tendsto_point hj := by simpa only [add_sub_add_right_eq_sub] using h.tendsto_point hj
  two_le_natCard := h.two_le_natCard

/-- **A tree of rescaled differences with its root pinned elsewhere.** If `T` is a tree of
rescaled differences, so is `T.recenter w₁`: the bubbling point of the root plays no role. -/
theorem recenter (h : T.IsRescalingTree z q φ e c ε) (w₁ : ℝ × ℝ) :
    (T.recenter w₁).IsRescalingTree z q φ e c ε where
  root_notMem_range := h.root_notMem_range
  parent_ne_some_apply := h.parent_ne_some_apply
  scale_pos := h.scale_pos
  tendsto_scale := h.tendsto_scale
  tendsto_center_root := h.tendsto_center_root
  tendsto_center {_} hi {_} hij := by
    rw [T.recenter_w_of_parent_eq_some w₁ hij]
    exact h.tendsto_center hi hij
  tendsto_scale_div := h.tendsto_scale_div
  tendsto_point hj := by
    rw [T.recenter_w_of_parent_eq_some w₁ hj]
    exact h.tendsto_point hj
  two_le_natCard := h.two_le_natCard

/-- **The centres of a constant level tend to the limit point** `q` along `φ`. -/
theorem tendsto_center_of_notMem_range (h : T.IsRescalingTree z q φ e c ε) {x : T.ι}
    (hx : x ∉ range e) : Tendsto (fun ν ↦ c x (φ ν)) atTop (𝓝 q) := by
  induction T.isAncestor_root x using IsAncestor.tail_induction_on with
  | refl => exact h.tendsto_center_root
  | @tail j i _ hij ih =>
    have hj := T.notMem_range_of_parent_eq_some e h.parent_ne_some_apply hij
    have hc := (ih hj).add ((h.tendsto_scale hj).smul (h.tendsto_center hx hij))
    rw [zero_smul, add_zero] at hc
    exact hc.congr fun ν ↦ by rw [smul_inv_smul₀ (h.scale_pos hj _).ne', add_sub_cancel]

/-- **Points near the centres of a constant level tend to the limit point.** For a constant
level `x` and points `w ν` that converge, the points `c x + ε x • w` tend to `q` along `φ`. -/
theorem tendsto_center_add_smul (h : T.IsRescalingTree z q φ e c ε) {x : T.ι}
    (hx : x ∉ range e) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w')) :
    Tendsto (fun ν ↦ c x (φ ν) + ε x (φ ν) • w ν) atTop (𝓝 q) := by
  simpa using (h.tendsto_center_of_notMem_range hx).add ((h.tendsto_scale hx).smul hw)

/-- **The points tend to the limit point** `q` along `φ`: each `z a` is the centre of its
parent plus the parent's scale times a rescaled difference that converges. -/
theorem tendsto_apply (h : T.IsRescalingTree z q φ e c ε) (a : s) :
    Tendsto (fun ν ↦ z a (φ ν)) atTop (𝓝 q) := by
  obtain ⟨j, hj⟩ := T.exists_parent_eq_some (h.apply_ne_root a)
  have hj' := T.notMem_range_of_parent_eq_some e h.parent_ne_some_apply hj
  refine (h.tendsto_center_add_smul hj' (h.tendsto_point hj)).congr fun ν ↦ ?_
  rw [smul_inv_smul₀ (h.scale_pos hj' _).ne', add_sub_cancel]

/-- **Below every level there is a point.** Every level `b` of a tree of rescaled differences is
an ancestor of a level `e a`: an element of `s` is its own, and a constant level has a child. -/
theorem exists_isAncestor_apply (h : T.IsRescalingTree z q φ e c ε) (b : T.ι) :
    ∃ a, IsAncestor T.parent b (e a) := by
  refine T.wellFounded_parent.induction (C := fun b ↦ ∃ a, IsAncestor T.parent b (e a)) b
    fun j ih ↦ ?_
  by_cases hj : j ∈ range e
  · obtain ⟨a, rfl⟩ := hj
    exact ⟨a, .rfl⟩
  · obtain ⟨⟨i, hi⟩⟩ := (Nat.card_pos_iff.1 (zero_lt_two.trans_le (h.two_le_natCard hj))).1
    obtain ⟨a, ha⟩ := ih i hi
    exact ⟨a, ha.head hi⟩

/-- **A tree of rescaled differences has points**, below its root
(`exists_isAncestor_apply`). -/
theorem nonempty (h : T.IsRescalingTree z q φ e c ε) : Nonempty s :=
  let ⟨a, _⟩ := h.exists_isAncestor_apply T.root
  ⟨a⟩

/-- **The limit point is that of the points.** If the points `z a` all tend to `q'` along `φ`,
then `q'` is the limit point `q` of the tree. -/
theorem eq_of_tendsto (h : T.IsRescalingTree z q φ e c ε) {q' : ℝ × ℝ}
    (hz : ∀ a, Tendsto (fun ν ↦ z a (φ ν)) atTop (𝓝 q')) : q = q' := by
  obtain ⟨a⟩ := h.nonempty
  exact tendsto_nhds_unique (h.tendsto_apply a) (hz a)

/-- **Rescaled differences at a constant level, seen from its parent.** If `b` is a constant
level with parent `y` and the differences of points `P ν` and the centres of `b`, rescaled by the
scales of `b`, converge along `φ`, then the differences of `P ν` and the centres of `y`, rescaled
by the scales of `y`, tend to the place `T.w b` of `b`. -/
theorem tendsto_smul_sub_center_of_parent_eq_some (h : T.IsRescalingTree z q φ e c ε)
    {y b : T.ι} (hb : T.parent b = some y) (hb' : b ∉ range e) {P : ℕ → ℝ × ℝ} {u : ℝ × ℝ}
    (hP : Tendsto (fun ν ↦ (ε b (φ ν))⁻¹ • (P ν - c b (φ ν))) atTop (𝓝 u)) :
    Tendsto (fun ν ↦ (ε y (φ ν))⁻¹ • (P ν - c y (φ ν))) atTop (𝓝 (T.w b)) := by
  have hc := (h.tendsto_center hb' hb).add ((h.tendsto_scale_div hb' hb).smul hP)
  rw [zero_smul, add_zero] at hc
  refine hc.congr fun ν ↦ ?_
  rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ (h.scale_pos hb' _).ne', one_div, ← smul_add,
    sub_add_sub_cancel']

/-- **Rescaled differences at a constant level below a child, seen from the parent.** If `b` is a
child of `y`, the constant level `x` lies below `b` or is `b`, and the differences of points
`P ν` and the centres of `x`, rescaled by the scales of `x`, converge along `φ`, then the
differences of `P ν` and the centres of `y`, rescaled by the scales of `y`, tend to the place
`T.w b` of `b`. This is `SymplecticGeometry.Floer.BubbleLevelTree.tendsto_of_isAncestor`, with
the step `tendsto_smul_sub_center_of_parent_eq_some`. -/
theorem tendsto_smul_sub_center_of_isAncestor (h : T.IsRescalingTree z q φ e c ε)
    {y b x : T.ι} (hb : T.parent b = some y) (hbx : IsAncestor T.parent b x) (hx : x ∉ range e)
    {P : ℕ → ℝ × ℝ} {u : ℝ × ℝ}
    (hP : Tendsto (fun ν ↦ (ε x (φ ν))⁻¹ • (P ν - c x (φ ν))) atTop (𝓝 u)) :
    Tendsto (fun ν ↦ (ε y (φ ν))⁻¹ • (P ν - c y (φ ν))) atTop (𝓝 (T.w b)) :=
  T.tendsto_of_isAncestor (R := fun a ν ↦ (ε a (φ ν))⁻¹ • (P ν - c a (φ ν))) hb hbx
    (fun _ _ hb' _ hb'x _ ↦
      h.tendsto_smul_sub_center_of_parent_eq_some hb'
        (T.notMem_range_of_isAncestor e h.parent_ne_some_apply hb'x hx)) hP

/-- **Points near the centres of a constant level, seen from that level.** For a constant level
`x` and points `w ν → w'`, the differences of the points `c x + ε x • w` and the centres of `x`,
rescaled by the scales of `x`, tend to `w'` along `φ`: they are the points `w ν`. -/
theorem tendsto_smul_center_add_smul_sub_center (h : T.IsRescalingTree z q φ e c ε) {x : T.ι}
    (hx : x ∉ range e) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w')) :
    Tendsto (fun ν ↦ (ε x (φ ν))⁻¹ • (c x (φ ν) + ε x (φ ν) • w ν - c x (φ ν))) atTop (𝓝 w') :=
  hw.congr fun ν ↦ by rw [add_sub_cancel_left, inv_smul_smul₀ (h.scale_pos hx _).ne']

/-- **Points near a constant level below a child, seen from the parent.** If `b` is a child of
`y`, the constant level `x` lies below `b` and the points `w ν` converge, then the differences of
the points `c x + ε x • w` and the centres of `y`, rescaled by the scales of `y`, tend to the
place `T.w b` of `b` along `φ`. -/
theorem tendsto_smul_center_add_smul_sub_center_of_isAncestor
    (h : T.IsRescalingTree z q φ e c ε) {y b x : T.ι} (hb : T.parent b = some y)
    (hbx : IsAncestor T.parent b x) (hx : x ∉ range e) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ}
    (hw : Tendsto w atTop (𝓝 w')) :
    Tendsto (fun ν ↦ (ε y (φ ν))⁻¹ • (c x (φ ν) + ε x (φ ν) • w ν - c y (φ ν))) atTop
      (𝓝 (T.w b)) :=
  h.tendsto_smul_sub_center_of_isAncestor hb hbx hx
    (h.tendsto_smul_center_add_smul_sub_center hx hw)

/-- **The centres of a constant level below a child, seen from the parent.** If `b` is a child of
`y` and the constant level `x` lies below `b` or is `b`, the differences of the centres of `x`
and of `y`, rescaled by the scales of `y`, tend to the place `T.w b` of `b` along `φ`. -/
theorem tendsto_smul_center_sub_center_of_isAncestor (h : T.IsRescalingTree z q φ e c ε)
    {y b x : T.ι} (hb : T.parent b = some y) (hbx : IsAncestor T.parent b x) (hx : x ∉ range e) :
    Tendsto (fun ν ↦ (ε y (φ ν))⁻¹ • (c x (φ ν) - c y (φ ν))) atTop (𝓝 (T.w b)) := by
  simpa only [smul_zero, add_zero] using
    h.tendsto_smul_center_add_smul_sub_center_of_isAncestor hb hbx hx
      (tendsto_const_nhds (x := (0 : ℝ × ℝ)))

/-- **The scales of a constant level below a child are infinitely smaller than the parent's.** If
`b` is a child of `y` and the constant level `x` lies below `b` or is `b`, then
`ε x / ε y → 0` along `φ`. -/
theorem tendsto_scale_div_of_isAncestor (h : T.IsRescalingTree z q φ e c ε) {y b x : T.ι}
    (hb : T.parent b = some y) (hbx : IsAncestor T.parent b x) (hx : x ∉ range e) :
    Tendsto (fun ν ↦ ε x (φ ν) / ε y (φ ν)) atTop (𝓝 0) := by
  -- The points `c x + ε x • (1, 0)`, seen from `y`, tend to the place of `b`, as `c x` does; the
  -- first coordinate of the difference is `ε x / ε y`.
  have h₁ := h.tendsto_smul_center_add_smul_sub_center_of_isAncestor hb hbx hx
    (tendsto_const_nhds (x := ((1 : ℝ), (0 : ℝ))))
  have hd := (continuous_fst.tendsto _).comp
    (h₁.sub (h.tendsto_smul_center_sub_center_of_isAncestor hb hbx hx))
  rw [sub_self, Prod.fst_zero] at hd
  refine hd.congr fun ν ↦ ?_
  simp [← smul_sub, div_eq_inv_mul]

/-- **Points of two constant levels are eventually distinct.** Let `x` and `x'` be constant
levels and `w ν → w'`, `v ν → v'` points of the plane, where `w'` differs from the place
`T.w b` of each child `b` of `x` that is an ancestor of `x'`, and `v'` from the place of each
child of `x'` that is an ancestor of `x`. Unless `x = x'` and `w' = v'`, the points
`c x + ε x • w` and `c x' + ε x' • v` are eventually distinct along `φ`.

Rescaled by the scales of the lowest common ancestor of `x` and `x'`, the two points tend to
distinct points of its plane: the places of two distinct children, or a place of a child and the
limit `w'` or `v'`, or the two limits `w'` and `v'`. This is
`SymplecticGeometry.Floer.BubbleLevelTree.exists_eventually_ne_of_tendsto`, with the descents
`tendsto_smul_center_add_smul_sub_center_of_isAncestor`, as for the trees of levels of maps in
`TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_ne_of_tendsto_levelCoord`; it separates
points of distinct levels in the rescaling at colliding points of the proof of Theorem 5.3.1 of
[McDuffSalamon2012]. -/
theorem eventually_center_add_smul_ne (h : T.IsRescalingTree z q φ e c ε) {x x' : T.ι}
    (hx : x ∉ range e) (hx' : x' ∉ range e) {w v : ℕ → ℝ × ℝ} {w' v' : ℝ × ℝ}
    (hw : Tendsto w atTop (𝓝 w')) (hv : Tendsto v atTop (𝓝 v'))
    (hw' : ∀ b, T.parent b = some x → IsAncestor T.parent b x' → w' ≠ T.w b)
    (hv' : ∀ b, T.parent b = some x' → IsAncestor T.parent b x → v' ≠ T.w b)
    (hne : x ≠ x' ∨ w' ≠ v') :
    ∀ᶠ ν in atTop, c x (φ ν) + ε x (φ ν) • w ν ≠ c x' (φ ν) + ε x' (φ ν) • v ν := by
  obtain ⟨y, hy⟩ := T.exists_eventually_ne_of_tendsto
    (R := fun a ν ↦ (ε a (φ ν))⁻¹ • (c x (φ ν) + ε x (φ ν) • w ν - c a (φ ν)))
    (R' := fun a ν ↦ (ε a (φ ν))⁻¹ • (c x' (φ ν) + ε x' (φ ν) • v ν - c a (φ ν)))
    (fun _ _ hb hbx ↦ h.tendsto_smul_center_add_smul_sub_center_of_isAncestor hb hbx hx hw)
    (fun _ _ hb hbx' ↦ h.tendsto_smul_center_add_smul_sub_center_of_isAncestor hb hbx' hx' hv)
    (h.tendsto_smul_center_add_smul_sub_center hx hw)
    (h.tendsto_smul_center_add_smul_sub_center hx' hv)
    (by rintro rfl; exact hne.resolve_left (not_not.2 rfl))
    (fun b hb hbx' ↦ (hw' b hb hbx').symm) fun b hb hbx ↦ (hv' b hb hbx).symm
  exact hy.mono fun ν hν e ↦ hν (by rw [e])

/-- **Points of one constant level at distinct positions are distinct.** For a constant level
`x`, if the points `w ν` and `v ν` are eventually distinct, so are the points `c x + ε x • w` and
`c x + ε x • v` along `φ`, since the scales of `x` are positive. -/
theorem eventually_center_add_smul_ne_of_eventually_ne (h : T.IsRescalingTree z q φ e c ε)
    {x : T.ι} (hx : x ∉ range e) {w v : ℕ → ℝ × ℝ} (hwv : ∀ᶠ ν in atTop, w ν ≠ v ν) :
    ∀ᶠ ν in atTop, c x (φ ν) + ε x (φ ν) • w ν ≠ c x (φ ν) + ε x (φ ν) • v ν :=
  hwv.mono fun _ hν hwv ↦ hν (smul_right_injective _ (h.scale_pos hx _).ne' (add_left_cancel hwv))

/-- **Fixed points of constant levels are eventually distinct.** Let `x` and `x'` be constant
levels and `w` and `w'` points of the plane, where `w` differs from the place `T.w b` of each
child `b` of `x` that is an ancestor of `x'`, and `w'` from the place of each child of `x'` that
is an ancestor of `x`. Unless `x = x'` and `w = w'`, the points `c x + ε x • w` and
`c x' + ε x' • w'` are eventually distinct along `φ`. This is `eventually_center_add_smul_ne` for
constant positions. -/
theorem eventually_center_add_smul_ne_of_ne (h : T.IsRescalingTree z q φ e c ε) {x x' : T.ι}
    (hx : x ∉ range e) (hx' : x' ∉ range e) {w w' : ℝ × ℝ}
    (hw : ∀ b, T.parent b = some x → IsAncestor T.parent b x' → w ≠ T.w b)
    (hw' : ∀ b, T.parent b = some x' → IsAncestor T.parent b x → w' ≠ T.w b)
    (hne : x ≠ x' ∨ w ≠ w') :
    ∀ᶠ ν in atTop, c x (φ ν) + ε x (φ ν) • w ≠ c x' (φ ν) + ε x' (φ ν) • w' :=
  h.eventually_center_add_smul_ne hx hx' tendsto_const_nhds tendsto_const_nhds hw hw' hne

/-- **Rescaled points off the places of the children are eventually not the points `z a`.** Let
`x` be a constant level and `w ν → w'` points of the plane, where `w'` is not the place `T.w b`
of any child `b` of `x`. Then for every `a : s`, the point `c x + ε x • w` eventually differs
from `z a` along `φ`. This is `eventually_center_add_smul_ne` for `x` and the parent `j` of
`e a`, since `z a` is `c j` plus `ε j` times a rescaled difference that tends to `T.w (e a)`. -/
theorem eventually_center_add_smul_ne_apply (h : T.IsRescalingTree z q φ e c ε) {x : T.ι}
    (hx : x ∉ range e) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : ∀ b, T.parent b = some x → T.w b ≠ w') (a : s) :
    ∀ᶠ ν in atTop, c x (φ ν) + ε x (φ ν) • w ν ≠ z a (φ ν) := by
  obtain ⟨j, hj⟩ := T.exists_parent_eq_some (h.apply_ne_root a)
  have hj' := T.notMem_range_of_parent_eq_some e h.parent_ne_some_apply hj
  -- A child of `j` above `x` is not `e a`, which has no children, so its place is not that
  -- of `e a`.
  have hv' (b : T.ι) (hb : T.parent b = some j) (hbx : IsAncestor T.parent b x) :
      T.w (e a) ≠ T.w b := by
    intro hab
    obtain rfl := T.injOn_w j hj hb hab
    exact T.notMem_range_of_isAncestor e h.parent_ne_some_apply hbx hx ⟨a, rfl⟩
  have hne : x ≠ j ∨ w' ≠ T.w (e a) := by
    rcases eq_or_ne x j with rfl | hxj
    exacts [.inr (hw' _ hj).symm, .inl hxj]
  refine (h.eventually_center_add_smul_ne hx hj' hw (h.tendsto_point hj)
    (fun b hb _ ↦ (hw' b hb).symm) hv' hne).mono fun ν hν ↦ ?_
  rwa [smul_inv_smul₀ (h.scale_pos hj' _).ne', add_sub_cancel] at hν

/-- **A point below a child, seen from the parent.** If `b` is a child of `y` and `e a` lies below
`b` or is `b`, the differences of `z a` and the centres of `y`, rescaled by the scales of `y`,
tend to the place `T.w b` of `b` along `φ`. -/
theorem tendsto_smul_apply_sub_center_of_isAncestor (h : T.IsRescalingTree z q φ e c ε)
    {y b : T.ι} (hb : T.parent b = some y) {a : s} (hba : IsAncestor T.parent b (e a)) :
    Tendsto (fun ν ↦ (ε y (φ ν))⁻¹ • (z a (φ ν) - c y (φ ν))) atTop (𝓝 (T.w b)) := by
  rcases isAncestor_iff_eq_or_exists.1 hba with rfl | ⟨j, hj, hbj⟩
  · exact h.tendsto_point hb
  exact h.tendsto_smul_sub_center_of_isAncestor hb hbj
    (T.notMem_range_of_parent_eq_some e h.parent_ne_some_apply hj) (h.tendsto_point hj)

/-- **Distinct points of the tree are eventually distinct.** For `a ≠ a'`, the points `z a` and
`z a'` eventually differ along `φ`. Neither of the leaves `e a` and `e a'` lies below the other,
since leaves have no children, so they lie below distinct children `b` and `b'` of a common
level `m`; rescaled at `m`, the two points tend to the distinct places `T.w b` and `T.w b'`. -/
theorem eventually_apply_ne (h : T.IsRescalingTree z q φ e c ε) {a a' : s} (haa' : a ≠ a') :
    ∀ᶠ ν in atTop, z a (φ ν) ≠ z a' (φ ν) := by
  -- A leaf lies below no other leaf.
  have hleaf {b b' : s} (hbb : IsAncestor T.parent (e b) (e b')) : b = b' := by
    rcases isAncestor_iff_eq_or_exists_parent_eq_some.1 hbb with hb | ⟨d, hd, -⟩
    exacts [e.injective hb, absurd hd (h.parent_ne_some_apply b d)]
  rcases (T.isAncestor_root (e a)).isAncestor_or_isAncestor_or_exists_parent_eq_some
      (T.isAncestor_root (e a')) with hab | hab | ⟨m, b, b', hb, hb', hbb', hba, hb'a'⟩
  · exact absurd (hleaf hab) haa'
  · exact absurd (hleaf hab).symm haa'
  · have hne : T.w b - T.w b' ≠ 0 := sub_ne_zero.2 fun hw ↦ hbb' (T.injOn_w m hb hb' hw)
    refine (((h.tendsto_smul_apply_sub_center_of_isAncestor hb hba).sub
      (h.tendsto_smul_apply_sub_center_of_isAncestor hb' hb'a')).eventually_ne hne).mono
      fun ν hν hz ↦ hν ?_
    rw [hz, sub_self]

/-- **The points of the tree are distinct.** Since distinct points `z a` and `z a'` eventually
differ (`eventually_apply_ne`), the family `z` is injective. -/
theorem injective (h : T.IsRescalingTree z q φ e c ε) : Function.Injective z := by
  intro a a' hz
  by_contra haa'
  obtain ⟨ν, hν⟩ := (h.eventually_apply_ne haa').exists
  exact hν (by rw [hz])

/-- **Far from a point, at a level that separates it from another point.** Let `m` be a level
with two distinct children `b` and `b'`, where `e a₀` lies below `b'` or is `b'`, and let the
points `P ν`, rescaled at `m`, tend to a point `u` other than the place of `b'`. If for every
`a ≠ a₀` the differences of `z a` and `z a₀`, divided by `δ`, tend to infinity in norm along `φ`,
then so do the differences of `P` and `z a₀`: `P` and a point below `b` are at distance of the
order of the scale of `m` from `z a₀`. -/
theorem tendsto_norm_smul_sub_apply_of_parent_eq_some (h : T.IsRescalingTree z q φ e c ε)
    {δ : ℕ → ℝ} {a₀ : s}
    (hδ : ∀ a ≠ a₀, Tendsto (fun ν ↦ ‖(δ ν)⁻¹ • (z a (φ ν) - z a₀ (φ ν))‖) atTop atTop)
    {m b b' : T.ι} (hb : T.parent b = some m) (hb' : T.parent b' = some m) (hbb' : b ≠ b')
    (ha₀ : IsAncestor T.parent b' (e a₀)) {P : ℕ → ℝ × ℝ} {u : ℝ × ℝ}
    (hP : Tendsto (fun ν ↦ (ε m (φ ν))⁻¹ • (P ν - c m (φ ν))) atTop (𝓝 u)) (hu : u ≠ T.w b') :
    Tendsto (fun ν ↦ ‖(δ ν)⁻¹ • (P ν - z a₀ (φ ν))‖) atTop atTop := by
  have hm := T.notMem_range_of_parent_eq_some e h.parent_ne_some_apply hb
  obtain ⟨a, ha⟩ := h.exists_isAncestor_apply b
  have haa₀ : a ≠ a₀ := by
    rintro rfl
    exact hbb' (eq_of_isAncestor_of_parent_eq_some T.wellFounded_parent hb hb' ha ha₀)
  have hA := h.tendsto_smul_apply_sub_center_of_isAncestor hb ha
  have hC := h.tendsto_smul_apply_sub_center_of_isAncestor hb' ha₀
  have hwb : 0 < ‖T.w b - T.w b'‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun e ↦ hbb' (T.injOn_w m hb hb' e))
  have hr : Tendsto (fun ν ↦ ‖(ε m (φ ν))⁻¹ • (P ν - c m (φ ν)) - (ε m (φ ν))⁻¹ • (z a₀ (φ ν) -
      c m (φ ν))‖ / ‖(ε m (φ ν))⁻¹ • (z a (φ ν) - c m (φ ν)) - (ε m (φ ν))⁻¹ • (z a₀ (φ ν) -
      c m (φ ν))‖) atTop (𝓝 (‖u - T.w b'‖ / ‖T.w b - T.w b'‖)) :=
    ((hP.sub hC).norm).div ((hA.sub hC).norm) hwb.ne'
  have hne := ((hA.sub hC).norm).eventually (lt_mem_nhds hwb)
  refine ((hδ a haa₀).atTop_mul_pos (div_pos (norm_pos_iff.2 (sub_ne_zero.2 hu)) hwb) hr).congr'
    (hne.mono fun ν hν ↦ ?_)
  have hε := (h.scale_pos hm (φ ν)).ne'
  simp only [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv] at hν ⊢
  have h₁ : ‖z a (φ ν) - z a₀ (φ ν)‖ ≠ 0 := fun h₀ ↦ by simp [h₀] at hν
  have h₂ : ‖ε m (φ ν)‖ ≠ 0 := norm_ne_zero_iff.2 hε
  field_simp

/-- **Two children of a constant level, one of them above a given point.** If `x` is a constant
level above `e a₀`, then `x` has a child `y` with `e a₀` below it or equal to it, and a second
child `b ≠ y`. -/
theorem exists_parent_eq_some_ne_of_isAncestor (h : T.IsRescalingTree z q φ e c ε) {x : T.ι}
    (hx : x ∉ range e) {a₀ : s} (hxa : IsAncestor T.parent x (e a₀)) :
    ∃ y b, T.parent y = some x ∧ IsAncestor T.parent y (e a₀) ∧ T.parent b = some x ∧ b ≠ y := by
  obtain ⟨y, hy, hya⟩ := (isAncestor_iff_eq_or_exists_parent_eq_some.1 hxa).resolve_left
    fun e ↦ hx ⟨a₀, e.symm⟩
  have := Finite.one_lt_card_iff_nontrivial.1 (one_lt_two.trans_le (h.two_le_natCard hx))
  obtain ⟨⟨b, hb⟩, hby⟩ := exists_ne (⟨y, hy⟩ : {b // T.parent b = some x})
  exact ⟨y, b, hy, hya, hb, fun e ↦ hby (Subtype.ext e)⟩

/-- **Points of a constant level, far from one of the points.** Let the differences of each
`z a`, `a ≠ a₀`, and `z a₀`, divided by `δ`, tend to infinity in norm along `φ`. For a constant
level `x` and points `w ν → w'`, where `w'` is not the place of a child of `x`, the differences of
the points `c x + ε x • w` and `z a₀`, divided by `δ`, tend to infinity in norm too.

If `e a₀` lies below a child `y` of `x`, the points are at distance of the order of the scale of
`x` from `z a₀`, and so is a point below a second child of `x`. Otherwise `x` and `e a₀` lie below
distinct children of their lowest common ancestor `m`, and the same holds at `m`. Both cases are
`tendsto_norm_smul_sub_apply_of_parent_eq_some`. -/
theorem tendsto_norm_smul_center_add_smul_sub_apply (h : T.IsRescalingTree z q φ e c ε)
    {δ : ℕ → ℝ} {a₀ : s}
    (hδ : ∀ a ≠ a₀, Tendsto (fun ν ↦ ‖(δ ν)⁻¹ • (z a (φ ν) - z a₀ (φ ν))‖) atTop atTop)
    {x : T.ι} (hx : x ∉ range e) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : ∀ b, T.parent b = some x → T.w b ≠ w') :
    Tendsto (fun ν ↦ ‖(δ ν)⁻¹ • (c x (φ ν) + ε x (φ ν) • w ν - z a₀ (φ ν))‖) atTop atTop := by
  rcases (T.isAncestor_root x).isAncestor_or_isAncestor_or_exists_parent_eq_some
      (T.isAncestor_root (e a₀)) with hxa | hax | ⟨m, b, b', hb, hb', hbb', hbx, hb'a⟩
  · -- `e a₀` lies below a child `y` of `x`; a second child `b` of `x` carries another point.
    obtain ⟨y, b, hy, hya, hb, hby⟩ := h.exists_parent_eq_some_ne_of_isAncestor hx hxa
    exact h.tendsto_norm_smul_sub_apply_of_parent_eq_some hδ hb hy hby hya
      (h.tendsto_smul_center_add_smul_sub_center hx hw) (hw' y hy).symm
  · -- `e a₀` has no children, so it is not a strict ancestor of `x`.
    rcases isAncestor_iff_eq_or_exists_parent_eq_some.1 hax with e | ⟨d, hd, -⟩
    exacts [absurd ⟨a₀, e⟩ hx, absurd hd (h.parent_ne_some_apply a₀ d)]
  · exact h.tendsto_norm_smul_sub_apply_of_parent_eq_some hδ hb hb' hbb' hb'a
      (h.tendsto_smul_center_add_smul_sub_center_of_isAncestor hb hbx hx hw)
      fun e ↦ hbb' (T.injOn_w m hb hb' e)

/-- **A scale at which one point is far from the others is small against the levels above it.**
Let the differences of each `z a`, `a ≠ a₀`, and `z a₀`, divided by `δ`, tend to infinity in norm
along `φ`. For every constant level `x` above `e a₀`, the ratio `δ ν / ε x (φ ν)` tends to `0`.

The level `x` has a child `y` above `e a₀` and a second child. The points `z a₀ + ε x • (1, 0)`,
rescaled at `x`, tend to `T.w y + (1, 0) ≠ T.w y`, so by
`tendsto_norm_smul_sub_apply_of_parent_eq_some` the norms of `(δ ν)⁻¹ • ε x (φ ν) • (1, 0)` tend
to infinity. -/
theorem tendsto_div_scale_of_isAncestor (h : T.IsRescalingTree z q φ e c ε)
    {δ : ℕ → ℝ} {a₀ : s}
    (hδ : ∀ a ≠ a₀, Tendsto (fun ν ↦ ‖(δ ν)⁻¹ • (z a (φ ν) - z a₀ (φ ν))‖) atTop atTop)
    {x : T.ι} (hx : x ∉ range e) (hxa : IsAncestor T.parent x (e a₀)) :
    Tendsto (fun ν ↦ δ ν / ε x (φ ν)) atTop (𝓝 0) := by
  obtain ⟨y, b, hy, hya, hb, hby⟩ := h.exists_parent_eq_some_ne_of_isAncestor hx hxa
  have hε (ν : ℕ) : ε x (φ ν) ≠ 0 := (h.scale_pos hx (φ ν)).ne'
  -- The points `z a₀ + ε x • (1, 0)`, rescaled at `x`, tend to `T.w y + (1, 0) ≠ T.w y`, so
  -- they are far from `z a₀` at the scale `δ`.
  have hP := h.tendsto_norm_smul_sub_apply_of_parent_eq_some hδ hb hy hby hya
    (P := fun ν ↦ z a₀ (φ ν) + ε x (φ ν) • ((1 : ℝ), (0 : ℝ)))
    (((h.tendsto_smul_apply_sub_center_of_isAncestor hy hya).add_const ((1 : ℝ), (0 : ℝ))).congr
      fun ν ↦ by rw [add_sub_right_comm, smul_add, inv_smul_smul₀ (hε ν)])
    (by simp)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hP.inv_tendsto_atTop.congr fun ν ↦ ?_
  rw [Pi.inv_apply, add_sub_cancel_left, norm_smul, norm_inv, norm_smul, norm_div, mul_inv,
    inv_inv, div_eq_mul_inv]
  simp [Prod.norm_mk]

end IsRescalingTree

/-- **Pinning the root of a tree of rescaled differences elsewhere.** `T.recenter w₁` is a tree
of rescaled differences exactly when `T` is one, with the same points, centres and scales. -/
@[simp]
theorem isRescalingTree_recenter_iff {T : BubbleLevelTree w₀} {z : s → ℕ → ℝ × ℝ}
    {q : ℝ × ℝ} {φ : ℕ → ℕ} {e : s ↪ T.ι} {c : T.ι → ℕ → ℝ × ℝ} {ε : T.ι → ℕ → ℝ}
    (w₁ : ℝ × ℝ) :
    (T.recenter w₁).IsRescalingTree z q φ e c ε ↔ T.IsRescalingTree z q φ e c ε :=
  ⟨fun h ↦ by convert h.recenter w₀; simp, fun h ↦ h.recenter w₁⟩

end BubbleLevelTree

/-- **The tree of rescaled differences.** Let `z a ν`, for `a` in a finite type `s` with at least
two elements, be points of the plane, pairwise distinct for each `ν`, that all tend to `q`. Along a
subsequence `φ` there are a rooted tree of bubble levels `T`, an embedding `e` of `s` into its
levels, and for each level `j` centres `c j ν` and scales `ε j ν`, that form a tree of rescaled
differences of `z` (`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`). -/
theorem exists_strictMono_bubbleLevelTree_of_tendsto {s : Type} [Finite s] [Nontrivial s]
    {z : s → ℕ → ℝ × ℝ} (hz : ∀ ν, Injective (z · ν)) {q : ℝ × ℝ}
    (hq : ∀ a, Tendsto (z a) atTop (𝓝 q)) (w₀ : ℝ × ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (T : BubbleLevelTree w₀) (e : s ↪ T.ι)
      (c : T.ι → ℕ → ℝ × ℝ) (ε : T.ι → ℕ → ℝ), T.IsRescalingTree z q φ e c ε := by
  classical
  have := Fintype.ofFinite s
  have hs : 1 < Fintype.card s := Fintype.one_lt_card
  obtain ⟨φ, hφ, 𝒞, h𝒞, -, huniv⟩ :=
    exists_strictMono_isGhostTree (S := (Finset.univ : Finset s)) fun ν ↦ (hz ν).injOn
  replace huniv := huniv (by rwa [Finset.card_univ])
  have hlam := h𝒞.nestedOrDisjoint
  choose! ζ hζlim hζone hζiff using h𝒞.exists_tendsto
  have htwo : ∀ C ∈ 𝒞, 1 < #C := fun C hC ↦ by
    obtain ⟨k, hk, l, hl, h⟩ := hζone C hC
    refine Finset.one_lt_card.2 ⟨k, hk, l, hl, fun hkl ↦ ?_⟩
    rw [hkl, sub_self, norm_zero] at h
    exact zero_ne_one h
  have hne : ∀ C ∈ 𝒞, C.Nonempty := fun C hC ↦ Finset.card_pos.1 (zero_lt_one.trans (htwo C hC))
  set T := clusterTree hs hlam htwo hne huniv (fun P hP k hk l hl ↦ (hζiff P hP k hk l hl).1) w₀
  -- The constant levels are the clusters, and the elements of `s` are the other levels.
  let e : s ↪ T.ι := ⟨Sum.inr, Sum.inr_injective⟩
  have hrange (i : T.ι) : i ∉ range e ↔ ∃ C, i = .inl C := by
    -- The levels of `T` are those of `ClusterLevel 𝒞` by definition, and `e` is `Sum.inr`.
    rcases i with C | a
    · exact ⟨fun _ ↦ ⟨C, rfl⟩, fun _ ⟨a, ha⟩ ↦ Sum.inr_ne_inl ha⟩
    · exact ⟨fun h ↦ absurd ⟨a, rfl⟩ h, fun ⟨_, hC⟩ ↦ (Sum.inr_ne_inl hC).elim⟩
  let c : T.ι → ℕ → ℝ × ℝ := fun i ν ↦ z (levelRep hne i) ν
  let ε : T.ι → ℕ → ℝ := fun i ν ↦ diam ((z · ν) '' (levelSet i : Set s))
  -- The rescaled difference of the representatives of a child and of its parent.
  have hlim {i : ClusterLevel 𝒞} {P : {C // C ∈ 𝒞}} (hi : levelParent i = some (.inl P)) :
      Tendsto (fun ν ↦ (ε (.inl P) (φ ν))⁻¹ • (z (levelRep hne i) (φ ν) - c (.inl P) (φ ν)))
        atTop (𝓝 (T.w i)) := by
    rw [clusterTree_w, levelW_of_levelParent_eq_some hi]
    exact hζlim P.val P.property _ (((levelParent_eq_some_iff hlam htwo).1 hi).1.subset
      (levelRep_mem hne i)) _ (levelRep_mem hne _)
  -- The scales of a cluster are positive and tend to `0`.
  have hscale {j : T.ι} (hj : j ∉ range e) :
      (∀ ν, 0 < ε j ν) ∧ Tendsto (fun ν ↦ ε j (φ ν)) atTop (𝓝 0) := by
    obtain ⟨C, rfl⟩ := (hrange j).1 hj
    obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.1 (htwo C.val C.property)
    refine ⟨fun ν ↦ diam_pos ⟨z k ν, mem_image_of_mem _ hk, z l ν, mem_image_of_mem _ hl,
      fun h ↦ hkl (hz ν h)⟩ (C.val.finite_toSet.image _).isBounded, ?_⟩
    exact (tendsto_diam_image_finset_of_tendsto fun a _ ↦ hq a).comp hφ.tendsto_atTop
  -- A cluster is found on its parent at the limit of its rescaled centres, at a smaller scale.
  have hchild {i : T.ι} (hi : i ∉ range e) {j : T.ι} (h : T.parent i = some j) :
      Tendsto (fun ν ↦ (ε j (φ ν))⁻¹ • (c i (φ ν) - c j (φ ν))) atTop (𝓝 (T.w i)) ∧
        Tendsto (fun ν ↦ ε i (φ ν) / ε j (φ ν)) atTop (𝓝 0) := by
    replace h := (clusterTree_parent _).symm.trans h
    obtain ⟨C, rfl⟩ := (hrange i).1 hi
    obtain ⟨P, rfl⟩ := levelParent_eq_some_inl h
    exact ⟨hlim h, h𝒞.tendsto_diam_div_diam_of_ssubset P.property C.property
      ((levelParent_eq_some_iff hlam htwo).1 h).1⟩
  refine ⟨φ, hφ, T, e, c, ε, (hrange _).2 ⟨_, clusterTree_root⟩, fun a i h ↦ ?_,
    fun hj ↦ (hscale hj).1, fun hj ↦ (hscale hj).2,
    (hq _).comp hφ.tendsto_atTop, fun hi _ h ↦ (hchild hi h).1, fun hi _ h ↦ (hchild hi h).2,
    fun {a j} h ↦ ?_, fun {j} hj ↦ ?_⟩
  · replace h := (clusterTree_parent _).symm.trans h
    obtain ⟨P, hP⟩ := levelParent_eq_some_inl h
    exact Sum.inr_ne_inl hP
  · replace h := (clusterTree_parent _).symm.trans h
    obtain ⟨P, rfl⟩ := levelParent_eq_some_inl h
    exact hlim h
  · -- Two points of the cluster at distance one on its configuration lie in distinct children.
    obtain ⟨P, rfl⟩ := (hrange j).1 hj
    obtain ⟨k, hk, l, hl, hkl⟩ := hζone P.val P.property
    obtain ⟨i₁, hi₁, hk₁⟩ := exists_levelParent_eq_some_mem hlam htwo P hk
    obtain ⟨i₂, hi₂, hl₂⟩ := exists_levelParent_eq_some_mem hlam htwo P hl
    refine two_le_natCard_of_parent_eq_some ?_ ((clusterTree_parent i₁).trans hi₁)
      ((clusterTree_parent i₂).trans hi₂)
    rintro rfl
    have hζ : ∀ P ∈ 𝒞, ∀ k ∈ P, ∀ l ∈ P, (∃ U ∈ 𝒞, U ⊂ P ∧ k ∈ U ∧ l ∈ U) → ζ P k = ζ P l :=
      fun P hP k hk l hl h ↦ (hζiff P hP k hk l hl).2 (.inr h)
    rw [apply_eq_apply_levelRep hlam htwo hne hζ hi₁ hk₁,
      apply_eq_apply_levelRep hlam htwo hne hζ hi₁ hl₂, sub_self, norm_zero] at hkl
    exact zero_ne_one hkl

/-- **The tree of rescaled differences of points that are eventually distinct.** As
`exists_strictMono_bubbleLevelTree_of_tendsto`, for points `z a ν` that are pairwise distinct only
for all large `ν`. -/
theorem exists_strictMono_bubbleLevelTree_of_eventually_injective {s : Type} [Finite s]
    [Nontrivial s] {z : s → ℕ → ℝ × ℝ} (hz : ∀ᶠ ν in atTop, Injective (z · ν)) {q : ℝ × ℝ}
    (hq : ∀ a, Tendsto (z a) atTop (𝓝 q)) (w₀ : ℝ × ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (T : BubbleLevelTree w₀) (e : s ↪ T.ι)
      (c : T.ι → ℕ → ℝ × ℝ) (ε : T.ι → ℕ → ℝ), T.IsRescalingTree z q φ e c ε := by
  -- The points shifted by `N` are distinct at every `ν`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 hz
  obtain ⟨φ, hφ, T, e, c, ε, h⟩ := exists_strictMono_bubbleLevelTree_of_tendsto
    (z := fun a ν ↦ z a (ν + N)) (fun ν ↦ hN _ (Nat.le_add_left N ν))
    (fun a ↦ (hq a).comp (tendsto_add_atTop_nat N)) w₀
  exact ⟨_, fun _ _ hab ↦ Nat.add_lt_add_right (hφ hab) N, T, e, _, _,
    h.of_comp (φ₀ := (· + N)) (add_left_injective N)⟩

/-- **Trees of rescaled differences of finitely many configurations, along one subsequence.**
Let `κ` be a finite type and, for each `k : κ`, let `z k a ν`, for `a` in a finite type `α k` with
at least two elements, be points of the plane, pairwise distinct for each `ν`, that all tend to
`q k`. Then along one subsequence `φ` there are, for every `k`, a rooted tree of bubble levels
`P` pinned at `q k`, an embedding `e` of `α k` into its levels, and centres `c` and scales `ε` of
its levels that form a tree of rescaled differences of `z k`. -/
theorem exists_strictMono_forall_bubbleLevelTree_of_tendsto {κ : Type*} [Finite κ]
    {α : κ → Type} [∀ k, Finite (α k)] [∀ k, Nontrivial (α k)] {z : (k : κ) → α k → ℕ → ℝ × ℝ}
    (hz : ∀ k ν, Injective (z k · ν)) {q : κ → ℝ × ℝ}
    (hq : ∀ k a, Tendsto (z k a) atTop (𝓝 (q k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ (P : BubbleLevelTree (q k)) (e : α k ↪ P.ι)
      (c : P.ι → ℕ → ℝ × ℝ) (ε : P.ι → ℕ → ℝ), P.IsRescalingTree (z k) (q k) φ e c ε := by
  -- Find each tree with `exists_strictMono_bubbleLevelTree_of_tendsto` along nested
  -- subsequences, and pass to one subsequence with `extraction_forall_of_finite`.
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_finite
    (P := fun k φ ↦ ∃ (P : BubbleLevelTree (q k)) (e : α k ↪ P.ι) (c : P.ι → ℕ → ℝ × ℝ)
      (ε : P.ι → ℕ → ℝ), P.IsRescalingTree (z k) (q k) φ e c ε)
    (fun k ψ hψ ↦ by
      obtain ⟨ψ', hψ', P, e, c, ε, h⟩ :=
        exists_strictMono_bubbleLevelTree_of_tendsto (z := fun a ν ↦ z k a (ψ ν))
          (fun ν ↦ hz k (ψ ν)) (fun a ↦ (hq k a).comp hψ.tendsto_atTop) (q k)
      exact ⟨ψ', hψ', P, e, _, _, h.of_comp hψ.injective⟩)
    fun _ _ _ hψ ⟨P, e, c, ε, h⟩ ↦ ⟨P, e, c, ε, h.comp_strictMono hψ⟩
  exact ⟨φ, hφ, hP⟩

end SymplecticGeometry.Floer

end
