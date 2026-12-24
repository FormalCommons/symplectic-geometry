/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus
public import SymplecticGeometry.Data.Fintype.Option
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.PreTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Punctures
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.Analysis.Convex.OrderPolytope
import SymplecticGeometry.Order.Filter.Ultrafilter

/-!
# Marked pre-trajectories, their domains in the universal curve and their graphs

A marked pre-trajectory `SymplecticGeometry.Floer.MarkedPreTrajectory σ γx γy β r` is a Floer
pre-trajectory (`SymplecticGeometry.Floer.PreTrajectory`) together with `r` further marks on its
domain, pairwise distinct, distinct from the marks `x⁻` and `x⁺` and away from the nodes, such
that the domain with all `2 + r` marks is a stable tree of spheres. The marks are labelled by
`Fin 2 ⊕ Fin r`: the label `inl l` is the mark `l` of the domain (`x⁻` for `0`, `x⁺` for `1`), and
the label `inr i` the `i`-th extra mark. Nothing here uses the Floer equations: the marked Floer
trajectories of `SymplecticGeometry.Floer.MarkedTrajectory`, which define the Gromov topology,
are marked pre-trajectories, and so are the marked thickened trajectories, which solve perturbed
equations.

The extra marks lie in the punctured domain (`MarkedPreTrajectory.markPoint`), and stability
forces `1 ≤ r` (`MarkedPreTrajectory.one_le`). The domain with all marks,
`MarkedPreTrajectory.markedDomain`, has the components, nodes and gluing data of the domain
(`StableCurve.TreeCurve.withMarking`), and forgetting the extra marks gives back the domain
(`MarkedPreTrajectory.reindex_inl_markedDomain`). Its glued curve is the fibre of the universal
curve `StableCurve.Moduli (Option (Fin 2 ⊕ Fin r))` over the point of the marked domain, through
`StableCurve.TreeCurve.fiberHomeomorph`; this gives the map `MarkedPreTrajectory.toCurve`.

The graph of a marked pre-trajectory, for compact `M`, is the closure of the points
`(toCurve z, w z)` for `z` in the punctured domain, with `w = PreTrajectory.map`. Over the
punctures `y_j` of the domain (`TrajectoryDomain.puncture`) it adds the loops
`PreTrajectory.punctureLoop j` and nothing else. The proof splits a point of the closure by the
point of the glued curve below it: off the punctures `w` is continuous there, and at a puncture
the punctured neighbourhoods are the ends of the cylinders that meet there
(`TrajectoryDomain.nhdsNE_puncture`), where the cluster points of `w` are the points of the loop.
The projection of the graph to the universal curve is the fibre over the point of the marked
domain (`MarkedPreTrajectory.image_fst_graph`), so two marked pre-trajectories with the same graph
have isomorphic marked domains (`StableCurve.TreeCurve.nonempty_iso_iff_toModuli_eq`), by an
isomorphism that intertwines their maps `w`
(`MarkedPreTrajectory.exists_markedDomainIso_of_graph_eq`).

For `e : Fin m ↪ Fin r`, acting on the labels of the marks as `markLabelEmbedding e`, a marked
pre-trajectory can keep only its extra marks `e i` when its domain stays stable with them
(`MarkedPreTrajectory.restrictMarks`), and conversely a marking of the domain that relabels to the
marks of a marked pre-trajectory, and with which the domain is stable, adds marks to it
(`MarkedPreTrajectory.extendMarks`). Forgetting marks on the universal curves sends `toCurve` to
`toCurve` of the marked pre-trajectory with fewer marks, since on the fibre over a tree that stays
stable with the kept marks it is the identity
(`StableCurve.TreeCurve.forget_fiberHomeomorph_of_isStable_reindex`). As graphs are compact, the
image of the closure is the closure of the image, so forgetting marks, times the identity of the
target, carries the graph onto the graph with fewer marks
(`MarkedPreTrajectory.graph_restrictMarks`). The markings of two marked pre-trajectories
with isomorphic pre-trajectories merge, through the isomorphism of domains, into one marking of
the domain of the first with which it stays stable
(`MarkedPreTrajectory.exists_extendMarks_of_iso`, from
`TauCeti.NodalGluing.Marking.exists_reindex_sumMap_eq_and_eq`). None of this uses the Floer
equations; the marked Floer trajectories of `SymplecticGeometry.Floer.MarkedTrajectory` keep
and add marks through it.

Every trajectory domain has extra marks with which it is stable, and they can be made to pass
through any finite set of points of its normalization that are neither flag points nor marks of
the domain (`StableCurve.TreeCurve.exists_marking_isStable_subset_range`, by dot notation on the
tree of spheres of the domain): three new marks on every component are enough.

## Main definitions

* `SymplecticGeometry.Floer.MarkedPreTrajectory`: the marked pre-trajectories of type
  `(σ, γx, γy, β)` with `r` extra marks.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.markedDomain`: the domain with all its marks, a
  stable tree of spheres (the field `MarkedPreTrajectory.isStable_markedDomain`).
* `SymplecticGeometry.Floer.MarkedPreTrajectory.toCurve`: the glued curve of the domain, sent onto
  the fibre of the universal curve over the point of the marked domain.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.graph`: the graph of a marked pre-trajectory, a
  nonempty compact subset of the product of the universal curve with `M × S¹ × Δⁿ`, for
  compact `M`.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.domainIsoOfMarkedDomainIso`: an isomorphism of
  marked domains, with the extra marks forgotten, as an isomorphism of domains.
* `SymplecticGeometry.Floer.markLabelEmbedding`: the embedding of the labels of the marks given by
  an embedding of the labels of the extra marks.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.restrictMarks`: the marked pre-trajectory with only
  the extra marks `e i` kept, when its domain with them is stable.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.extendMarks`: the marked pre-trajectory with the
  same pre-trajectory and more extra marks, given by a marking of the domain.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.KeepsExtraMarks`: an arrow of pre-trajectories
  keeps the extra marks, and `KeepsExtraMarks.markedDomainIso`, its isomorphism of marked
  domains. The isomorphisms of marked Floer trajectories and of marked thickened trajectories are
  built on it.

## Main results

* `SymplecticGeometry.Floer.MarkedPreTrajectory.toCurve_injective`,
  `SymplecticGeometry.Floer.MarkedPreTrajectory.continuous_toCurve` and
  `SymplecticGeometry.Floer.MarkedPreTrajectory.range_toCurve`: `toCurve` is a continuous
  injection whose range is the fibre of `StableCurve.proj` over the point of the marked domain. It
  sends each mark to the value of its section of the universal curve
  (`MarkedPreTrajectory.toCurve_mk_marking_point`), and the points of the fibre off the node locus
  and off the sections of `x⁻` and `x⁺` come from the punctured domain
  (`MarkedPreTrajectory.exists_toCurve_eq_of_notMem_nodeLocus`).
* `SymplecticGeometry.Floer.MarkedPreTrajectory.mem_graph_iff`: for compact Hausdorff `M`, the
  points of the graph are the points `(toCurve z, w z)` and, over each puncture, the points of the
  loop over it.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.toCurve_gluedCurveHomeomorph_of_iso`: `toCurve`
  is compatible with isomorphisms of marked domains, from
  `StableCurve.TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph`, and so with arrows that
  keep the extra marks (`MarkedPreTrajectory.KeepsExtraMarks.toCurve_gluedCurveHomeomorph`).
* `SymplecticGeometry.Floer.MarkedPreTrajectory.KeepsExtraMarks.graph_eq`: for compact `M`, an
  arrow of pre-trajectories that keeps the extra marks preserves the graph, and the point of the
  marked domain (`MarkedPreTrajectory.KeepsExtraMarks.toModuli_markedDomain_eq`).
* `SymplecticGeometry.Floer.MarkedPreTrajectory.hom_ext_of_keepsExtraMarks`: there is at most one
  arrow of pre-trajectories that keeps the extra marks, since a stable tree of spheres has no
  automorphism but the identity (`StableCurve.TreeCurve.Iso.subsingleton_of_isStable`).
* `SymplecticGeometry.Floer.MarkedPreTrajectory.exists_markedDomainIso_of_graph_eq`: for compact
  Hausdorff `M`, marked pre-trajectories with the same graph have isomorphic marked domains, by an
  isomorphism that intertwines their maps `w`.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.tendsto_toCurve_restrictMarks`: points of the
  universal curve that tend to a point of the fibre over a stable tree give, with fewer marks,
  points that tend to its image under the contraction and an isomorphism.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.graph_restrictMarks`: for compact Hausdorff `M`,
  forgetting marks on the universal curves, times the identity of the target, carries the graph
  onto the graph of the marked pre-trajectory with fewer marks.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.exists_restrictMarks_eq`: a marked pre-trajectory
  whose marked domain is isomorphic to a stable tree with more marks, with those forgotten, is the
  marked pre-trajectory with fewer marks of one whose marked domain has the point of that tree.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.exists_extendMarks_of_iso`: the markings of two
  marked pre-trajectories with isomorphic pre-trajectories merge into one marking of the domain
  of the first.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.2.3 and the description after
  Definition 9.1.3, for the marked domains and the graphs that define the Gromov topology.
* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26: forgetting
  some of the added marks where the remaining ones keep the domain stable, which its proof uses.
-/

public noncomputable section

open CategoryTheory Set Filter Topology TauCeti NodalGluing

namespace SymplecticGeometry.Floer

open StableCurve

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- **A marked pre-trajectory** of type `(σ, γx, γy, β)` with `r` extra marks: a pre-trajectory
together with marks on its domain labelled by `Fin 2 ⊕ Fin r`, such that

* the mark of `inl l` is the mark `l` of the domain (`x⁻` for `l = 0`, `x⁺` for `l = 1`);
* the domain with all these marks is a stable tree of spheres.

Being a `Marking`, the marks are pairwise distinct and none of them is a node point; the extra
marks `inr i` therefore lie in the punctured domain (`markPoint`). -/
structure MarkedPreTrajectory (σ : JHSimplex ω n)
    (γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1)
    (γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1)
    (β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)) (r : ℕ) : Type 1
    extends PreTrajectory σ γx γy β where
  /-- The marks of the domain: its two marks `x⁻` and `x⁺`, and the extra ones. -/
  marking : Marking domain.data (Fin 2 ⊕ Fin r)
  /-- The marks of the labels `inl l` are those of the domain. -/
  marking_point_inl : ∀ l, marking.point (.inl l) = domain.marking.point l
  /-- The domain with all the marks is stable. -/
  isStable_markedDomain : (domain.toTreeCurve.withMarking marking).IsStable

namespace MarkedPreTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {r : ℕ} (x : MarkedPreTrajectory σ γx γy β r)

/-- **Extensionality of marked pre-trajectories.** Two marked pre-trajectories with the same
pre-trajectory and the same marks are equal. The marks lie on the domains of the pre-trajectories,
so their equality is heterogeneous. -/
theorem ext {x y : MarkedPreTrajectory σ γx γy β r} (h : x.toPreTrajectory = y.toPreTrajectory)
    (hm : HEq x.marking y.marking) : x = y := by
  obtain ⟨x, P, _, _⟩ := x
  obtain ⟨y, Q, _, _⟩ := y
  cases h
  cases hm
  rfl

/-! ### The marked domain -/

/-- **The marked domain** of a marked pre-trajectory: its domain, with the same components, nodes
and gluing data, and with all `2 + r` marks. It is reducible so that its components and its glued
curve are seen to be those of the domain. -/
abbrev markedDomain : TreeCurve (Fin 2 ⊕ Fin r) :=
  x.domain.toTreeCurve.withMarking x.marking

/-- The marks of the marked domain are the marks of the marked pre-trajectory. -/
theorem marking_markedDomain : x.markedDomain.marking = x.marking :=
  (rfl)

/-- Forgetting the extra marks of the marking of a marked pre-trajectory gives the marking of its
domain. -/
@[simp]
theorem marking_reindex_inl :
    x.marking.reindex .inl = x.domain.marking :=
  Marking.reindex_eq_iff.2 x.marking_point_inl

/-- **Forgetting the extra marks** of the marked domain, without contracting, gives back the
domain of the pre-trajectory. -/
@[simp]
theorem reindex_inl_markedDomain :
    x.markedDomain.reindex .inl = x.domain.toTreeCurve :=
  TreeCurve.reindex_withMarking_of_point_eq _ x.marking_point_inl

/-- A marked pre-trajectory has at least three marks, its two ends and its extra marks: its marked
domain is a stable tree of spheres. -/
theorem three_le_card (x : MarkedPreTrajectory σ γx γy β r) : 3 ≤ Fintype.card (Fin 2 ⊕ Fin r) :=
  x.markedDomain.three_le_card_of_isStable x.isStable_markedDomain

/-- A marked pre-trajectory has at least one extra mark: a stable tree of spheres has at least three
marks. -/
theorem one_le (x : MarkedPreTrajectory σ γx γy β r) : 1 ≤ r := by
  have h := x.three_le_card
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

/-- There are no marked pre-trajectories without extra marks (`MarkedPreTrajectory.one_le`). -/
instance : IsEmpty (MarkedPreTrajectory σ γx γy β 0) :=
  ⟨fun x ↦ by simpa using x.one_le⟩

/-- **The `i`-th extra mark**, as a point of the punctured domain. -/
def markPoint (i : Fin r) : x.domain.punctured :=
  ⟨Quotient.mk _ (x.marking.point (.inr i)),
    x.domain.mk_point_mem_punctured x.marking fun l h ↦
      Sum.inr_ne_inl (x.marking.point_injective (h.trans (x.marking_point_inl l).symm))⟩

@[simp]
theorem coe_markPoint (i : Fin r) :
    (x.markPoint i : GluedCurve x.domain.data) = Quotient.mk _ (x.marking.point (.inr i)) :=
  (rfl)

/-- The extra marks are pairwise distinct points of the punctured domain. -/
theorem markPoint_injective : Function.Injective x.markPoint := fun i j h ↦ by
  have h' := congrArg Subtype.val h
  rw [coe_markPoint, coe_markPoint, Marking.mk_eq_mk_point_iff] at h'
  exact Sum.inr_injective (x.marking.point_injective h')

/-- No extra mark is a node. -/
theorem markPoint_notMem_nodeSet (i : Fin r) :
    (x.markPoint i : GluedCurve x.domain.data) ∉ nodeSet x.domain.data := by
  rw [coe_markPoint, mk_mem_nodeSet_iff]
  exact x.marking.point_notMem_flagPointSet _

/-! ### The domain as a fibre of the universal curve -/

/-- **The domain of a marked pre-trajectory in the universal curve.** The glued curve of the domain,
which is that of the marked domain, sent by `StableCurve.TreeCurve.fiberHomeomorph` onto the fibre
of the universal curve `StableCurve.Moduli (Option (Fin 2 ⊕ Fin r))` over the point of the marked
domain (`range_toCurve`): the point `z` goes to the point of the marked domain with one more mark
at `z`. -/
def toCurve (z : GluedCurve x.domain.data) : StableCurve.Moduli (Option (Fin 2 ⊕ Fin r)) :=
  TreeCurve.fiberHomeomorph x.isStable_markedDomain z

theorem toCurve_def (z : GluedCurve x.domain.data) :
    x.toCurve z = TreeCurve.fiberHomeomorph x.isStable_markedDomain z :=
  (rfl)

/-- `toCurve` is `fiberHomeomorph` of the marked domain followed by the inclusion of the fibre. -/
theorem toCurve_eq_comp :
    x.toCurve = Subtype.val ∘ TreeCurve.fiberHomeomorph x.isStable_markedDomain :=
  funext x.toCurve_def

/-- `toCurve` is a closed embedding: `fiberHomeomorph` of the marked domain, followed by the
inclusion of a fibre of `StableCurve.proj`, which is closed. -/
theorem isClosedEmbedding_toCurve : Topology.IsClosedEmbedding x.toCurve := by
  rw [toCurve_eq_comp]
  exact (Topology.IsClosedEmbedding.subtypeVal
    (isClosed_singleton.preimage (continuous_proj _))).comp
    (TreeCurve.fiberHomeomorph x.isStable_markedDomain).isClosedEmbedding

/-- The map `toCurve` is injective. -/
theorem toCurve_injective : Function.Injective x.toCurve :=
  x.isClosedEmbedding_toCurve.injective

/-- The map `toCurve` is continuous. -/
@[fun_prop]
theorem continuous_toCurve : Continuous x.toCurve :=
  x.isClosedEmbedding_toCurve.continuous

/-- **The range of `toCurve`** is the fibre of the universal curve over the point of the marked
domain. -/
theorem range_toCurve : range x.toCurve =
    proj x.three_le_card ⁻¹' {x.markedDomain.toModuli x.isStable_markedDomain} := by
  rw [toCurve_eq_comp, range_comp, (TreeCurve.fiberHomeomorph _).range_coe, image_univ,
    Subtype.range_coe]

/-- Every point in the range of `toCurve` lies over the point of the marked domain. -/
@[simp]
theorem proj_toCurve (z : GluedCurve x.domain.data) :
    proj x.three_le_card (x.toCurve z) =
      x.markedDomain.toModuli x.isStable_markedDomain := by
  rw [toCurve_def, TreeCurve.proj_fiberHomeomorph]

/-- **`toCurve` sends each mark to its section.** The mark of a label `l` goes to the value of
the section `StableCurve.markSection l` of the universal curve at the point of the marked
domain. -/
theorem toCurve_mk_marking_point (l : Fin 2 ⊕ Fin r) :
    x.toCurve (Quotient.mk _ (x.marking.point l)) =
      markSection l (x.markedDomain.toModuli x.isStable_markedDomain) :=
  TreeCurve.fiberHomeomorph_mark x.isStable_markedDomain l

/-- **The points of the fibre that come from the punctured domain.** A point of the fibre of the
universal curve over the point of the marked domain that is neither in the node locus nor the
value of the section of `x⁻` or `x⁺` is the image under `toCurve` of a point of the punctured
domain. -/
theorem exists_toCurve_eq_of_notMem_nodeLocus {u : StableCurve.Moduli (Option (Fin 2 ⊕ Fin r))}
    (hu : proj x.three_le_card u = x.markedDomain.toModuli x.isStable_markedDomain)
    (hun : u ∉ nodeLocus _)
    (hum : ∀ l : Fin 2,
      u ≠ markSection (.inl l) (x.markedDomain.toModuli x.isStable_markedDomain)) :
    ∃ y : x.domain.punctured, x.toCurve y = u := by
  obtain ⟨y, rfl⟩ : u ∈ range x.toCurve := by rw [range_toCurve]; exact hu
  by_cases hy : y ∈ x.domain.punctured
  · exact ⟨⟨y, hy⟩, rfl⟩
  rcases x.domain.mem_nodeSet_or_eq_mk_marking_point_of_notMem_punctured hy with hy | ⟨l, rfl⟩
  · rw [toCurve_def, TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff] at hun
    exact (hun hy).elim
  · exact (hum l (by rw [← marking_point_inl, toCurve_mk_marking_point])).elim

/-! ### The graph -/

/-- **The graph of a marked pre-trajectory is compact**, for compact `M`: the closure of the points
`(toCurve z, w z)`, for `z` in the punctured domain, is a closed subset of the product of the
universal curve with `M × S¹ × Δⁿ`, which is compact once `M` is. -/
theorem isCompact_graph [CompactSpace M] :
    IsCompact (closure (range fun z : x.domain.punctured ↦ (x.toCurve z, x.map z))) :=
  isClosed_closure.isCompact

/-- **The graph of a marked pre-trajectory**, for compact `M`: the closure in the product of the
universal curve `StableCurve.Moduli (Option (Fin 2 ⊕ Fin r))` with `M × S¹ × Δⁿ` of the points
`(toCurve z, w z)` for `z` in the punctured domain (`coe_graph`). For Hausdorff `M`, it consists
of these points and, over each puncture, of the points of the loop over it (`mem_graph_iff`). -/
def graph [CompactSpace M] : TopologicalSpace.NonemptyCompacts
    (StableCurve.Moduli (Option (Fin 2 ⊕ Fin r)) ×
      (M × AddCircle (1 : ℝ) × orderPolytope (Fin n))) where
  carrier := closure (range fun z : x.domain.punctured ↦ (x.toCurve z, x.map z))
  isCompact' := x.isCompact_graph
  nonempty' := ⟨_, subset_closure (mem_range_self (x.markPoint ⟨0, x.one_le⟩))⟩

/-- The graph of a marked pre-trajectory, as a set, is the closure of the points
`(toCurve z, w z)`. -/
theorem coe_graph [CompactSpace M] :
    (x.graph : Set (StableCurve.Moduli (Option (Fin 2 ⊕ Fin r)) ×
      (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)))) =
      closure (range fun z : x.domain.punctured ↦ (x.toCurve z, x.map z)) :=
  (rfl)

/-- **The points of the graph over the punctured domain.** For a point `z` of the punctured
domain, `(toCurve z, w z)` lies in the graph. -/
theorem mk_toCurve_map_mem_graph [CompactSpace M] (z : x.domain.punctured) :
    (x.toCurve z, x.map z) ∈ x.graph := by
  rw [← SetLike.mem_coe, coe_graph]
  exact subset_closure (mem_range_self z)

/-- **A point of the graph over a puncture lies on the loop over it.** For Hausdorff `M`, if
`(toCurve y_j, y)` lies in the closure of the points `(toCurve z, w z)`, for `z` in the punctured
domain, then `y` lies on the loop `PreTrajectory.punctureLoop j`. The punctured neighbourhoods of
`y_j` are the ends of the cylinders that meet there (`TrajectoryDomain.nhdsNE_puncture`), and the
cluster points of `w` along such an end are the points of the loop
(`PreTrajectory.mapClusterPt_map_cylinderPoint_atBot_iff`,
`PreTrajectory.mapClusterPt_map_cylinderPoint_atTop_iff`). -/
theorem mem_range_punctureLoop_of_mem_closure [T2Space M] {j : Fin (x.domain.length + 2)}
    {y : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)}
    (h : (x.toCurve (x.domain.puncture j), y) ∈
      closure (range fun z : x.domain.punctured ↦ (x.toCurve z, x.map z))) :
    y ∈ range (x.punctureLoop j) := by
  rw [mem_closure_iff_clusterPt, ← map_top, ← mapClusterPt_def,
    mapClusterPt_iff_ultrafilter] at h
  obtain ⟨U, -, hU⟩ := h
  have hy : Tendsto x.map U (𝓝 y) := (continuous_snd.tendsto _).comp hU
  have hne : Tendsto (fun z : x.domain.punctured ↦ (z : GluedCurve x.domain.data)) U
      (𝓝[≠] (x.domain.puncture j)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (x.isClosedEmbedding_toCurve.isInducing.tendsto_nhds_iff.2
        ((continuous_fst.tendsto _).comp hU))
      (.of_forall fun z h ↦ x.domain.puncture_notMem_punctured j (h ▸ z.property))
  rw [Tendsto, x.domain.nhdsNE_puncture, ← Ultrafilter.coe_map] at hne
  -- `Ultrafilter.coe_map` goes last: it removes the coercion that the other two lemmas match.
  simp only [Ultrafilter.le_sup_iff, Ultrafilter.le_iSup_iff] at hne
  simp only [Ultrafilter.coe_map] at hne
  -- `U` lies on an end of a cylinder that meets the puncture, so `y` is a cluster point of `w`
  -- along that end.
  have hcl {l : Filter (ℝ × ℝ)} {i : Fin (x.domain.length + 1)}
      (hi : map (fun z : x.domain.punctured ↦ (z : GluedCurve x.domain.data)) U ≤
        map (fun z ↦ (x.domain.cylinderPoint i z : GluedCurve x.domain.data)) l) :
      MapClusterPt y l (fun z ↦ x.map (x.domain.cylinderPoint i z)) := by
    have hi' : (U : Filter x.domain.punctured) ≤ map (x.domain.cylinderPoint i) l :=
      (map_le_map_iff Subtype.val_injective).1 (by rwa [map_map])
    exact hy.mapClusterPt.mono ((map_mono hi').trans_eq map_map)
  rcases hne with ⟨i, rfl, hi⟩ | ⟨i, rfl, hi⟩
  exacts [(x.mapClusterPt_map_cylinderPoint_atBot_iff i y).1 (hcl hi),
    (x.mapClusterPt_map_cylinderPoint_atTop_iff i y).1 (hcl hi)]

/-- **The loop over a puncture lies in the graph.** If `y` lies on the loop
`PreTrajectory.punctureLoop j`, then `(toCurve y_j, y)` lies in the closure of the points
`(toCurve z, w z)`, for `z` in the punctured domain: it is their limit along the end at `y_j` of
a cylinder that meets there. -/
theorem mem_closure_of_mem_range_punctureLoop {j : Fin (x.domain.length + 2)}
    {y : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)} (hy : y ∈ range (x.punctureLoop j)) :
    (x.toCurve (x.domain.puncture j), y) ∈
      closure (range fun z : x.domain.punctured ↦ (x.toCurve z, x.map z)) := by
  obtain ⟨t, rfl⟩ := hy
  -- The limit along an end of the cylinder `i` lies in the closure.
  have key {l : Filter ℝ} [l.NeBot] {i : Fin (x.domain.length + 1)}
      {g : GluedCurve x.domain.data} {v : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)}
      (hc : Tendsto (fun z ↦ (x.domain.cylinderPoint i z : GluedCurve x.domain.data))
        (l ×ˢ ⊤) (𝓝[≠] g))
      (hv : Tendsto (fun z ↦ x.map (x.domain.cylinderPoint i z)) (l ×ˢ 𝓝 (t : ℝ)) (𝓝 v)) :
      (x.toCurve g, v) ∈
        closure (range fun z : x.domain.punctured ↦ (x.toCurve z, x.map z)) :=
    mem_closure_of_tendsto (((x.continuous_toCurve.tendsto g).comp
      ((hc.mono_left (prod_mono le_rfl le_top)).mono_right nhdsWithin_le_nhds)).prodMk_nhds hv)
      (.of_forall fun z ↦ mem_range_self (x.domain.cylinderPoint i z))
  obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
  · exact key (x.domain.tendsto_cylinderPoint_atBot i) (x.tendsto_map_cylinderPoint_atBot i t)
  · have := key (x.domain.tendsto_cylinderPoint_atTop (Fin.last _))
      (x.tendsto_map_cylinderPoint_atTop (Fin.last _) t)
    rwa [Fin.succ_last] at this

/-- **The points of the graph.** For compact Hausdorff `M`, a point `(c, y)` lies in the graph of
a marked pre-trajectory exactly when it is `(toCurve z, w z)` for a point `z` of the punctured
domain, or when `c` is `toCurve` of a puncture and `y` lies on the loop over that puncture
(`PreTrajectory.punctureLoop`). The punctures are the marks `x⁻`, `x⁺` and the nodes between
consecutive cylinders; the two directions over a puncture are
`mem_range_punctureLoop_of_mem_closure` and `mem_closure_of_mem_range_punctureLoop`. -/
theorem mem_graph_iff [CompactSpace M] [T2Space M]
    {c : StableCurve.Moduli (Option (Fin 2 ⊕ Fin r))}
    {y : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)} :
    (c, y) ∈ x.graph ↔ (∃ z : x.domain.punctured, x.toCurve z = c ∧ x.map z = y) ∨
      ∃ j, c = x.toCurve (x.domain.puncture j) ∧ y ∈ range (x.punctureLoop j) := by
  rw [← SetLike.mem_coe, coe_graph]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' := h
    rw [mem_closure_iff_clusterPt, ← map_top, ← mapClusterPt_def,
      mapClusterPt_iff_ultrafilter] at h'
    obtain ⟨U, -, hU⟩ := h'
    have h1 := (continuous_fst.tendsto _).comp hU
    obtain ⟨g, rfl⟩ : c ∈ range x.toCurve :=
      x.isClosedEmbedding_toCurve.isClosed_range.mem_of_tendsto h1
        (.of_forall fun z ↦ mem_range_self _)
    by_cases hgp : g ∈ x.domain.punctured
    · refine .inl ⟨⟨g, hgp⟩, rfl, tendsto_nhds_unique ((x.continuous_map.tendsto _).comp ?_)
        ((continuous_snd.tendsto _).comp hU)⟩
      exact Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2
        (x.isClosedEmbedding_toCurve.isInducing.tendsto_nhds_iff.2 h1)
    · obtain ⟨j, rfl⟩ : g ∈ range x.domain.puncture := x.domain.compl_coe_punctured ▸ hgp
      exact .inr ⟨j, rfl, x.mem_range_punctureLoop_of_mem_closure h⟩
  · rintro (⟨z, rfl, rfl⟩ | ⟨j, rfl, hy⟩)
    exacts [subset_closure (mem_range_self z), x.mem_closure_of_mem_range_punctureLoop hy]

/-- **The isomorphism of domains** given by an isomorphism `f` of the marked domains of `x` and `y`
with their extra marks forgotten, where `x` has `r` extra marks and `y` has `s`: `f`, with the
same isomorphism of nodal curves, as an isomorphism of the domains of the pre-trajectories, which
carries `x⁻` and `x⁺` to themselves. Its source and target are those of `f` only up to the
equality `reindex_inl_markedDomain`, so it is built from the same isomorphism of nodal curves. -/
def domainIsoOfReindexIso {s : ℕ} {y : MarkedPreTrajectory σ γx γy β s}
    (f : (x.markedDomain.reindex .inl).Iso (y.markedDomain.reindex .inl)) :
    x.domain.toTreeCurve.Iso y.domain.toTreeCurve :=
  TreeCurve.Iso.mk' f.toIso fun l ↦ by
    have h := f.apply_point l
    rwa [TreeCurve.marking_reindex, TreeCurve.marking_reindex, marking_markedDomain,
      marking_markedDomain, marking_reindex_inl, marking_reindex_inl, ← AuxiliaryIso.coe_toIso]
      at h

/-- Forgetting the extra marks keeps the isomorphism of nodal curves. -/
@[simp]
theorem toIso_domainIsoOfReindexIso {s : ℕ} {y : MarkedPreTrajectory σ γx γy β s}
    (f : (x.markedDomain.reindex .inl).Iso (y.markedDomain.reindex .inl)) :
    (x.domainIsoOfReindexIso f).toIso = f.toIso :=
  TreeCurve.Iso.toIso_mk' ..

/-- **Forgetting the extra marks of a composite.** Let `f₁ : D₁ ≅ x.markedDomain` and
`f₂ : D₂ ≅ y.markedDomain`, and let `g` be an isomorphism of `D₁` and `D₂` with the extra marks
forgotten. On glued curves, the isomorphism of domains given by `f₁⁻¹`, `g` and `f₂` sends the
image under `f₁` of a point `z` to the image under `f₂` of the image of `z` under `g`. -/
theorem gluedCurveHomeomorph_domainIsoOfReindexIso_trans {s : ℕ}
    {y : MarkedPreTrajectory σ γx γy β s}
    {D₁ : TreeCurve (Fin 2 ⊕ Fin r)} {D₂ : TreeCurve (Fin 2 ⊕ Fin s)} (f₁ : D₁.Iso x.markedDomain)
    (g : (D₁.reindex .inl).Iso (D₂.reindex .inl)) (f₂ : D₂.Iso y.markedDomain)
    (z : GluedCurve D₁.data) :
    (x.domainIsoOfReindexIso (((f₁.reindex .inl).symm.trans g).trans
        (f₂.reindex .inl))).toIso.gluedCurveHomeomorph (f₁.toIso.gluedCurveHomeomorph z) =
      f₂.toIso.gluedCurveHomeomorph (g.toIso.gluedCurveHomeomorph z) := by
  set F := ((f₁.reindex .inl).symm.trans g).trans (f₂.reindex .inl)
  have hF : F.toIso.gluedCurveHomeomorph ((f₁.reindex .inl).toIso.gluedCurveHomeomorph z) =
      (f₂.reindex .inl).toIso.gluedCurveHomeomorph (g.toIso.gluedCurveHomeomorph z) := by
    rw [AuxiliaryIso.toIso_trans, AuxiliaryIso.toIso_trans, AuxiliaryIso.toIso_symm,
      Iso.gluedCurveHomeomorph_trans, Iso.gluedCurveHomeomorph_trans, Homeomorph.trans_apply,
      Homeomorph.trans_apply, Iso.gluedCurveHomeomorph_symm]
    exact congrArg ((f₂.reindex .inl).toIso.gluedCurveHomeomorph ∘ g.toIso.gluedCurveHomeomorph)
      (Homeomorph.symm_apply_apply _ _)
  -- The glued curves of `D₁` and `D₂` with the extra marks forgotten are theirs before
  -- forgetting, and `f₁` and `f₂` act on them as their reindexings do.
  exact (congrArg (·.gluedCurveHomeomorph (f₁.toIso.gluedCurveHomeomorph z))
    (x.toIso_domainIsoOfReindexIso F)).trans <|
    (congrArg F.toIso.gluedCurveHomeomorph
      (congrArg (·.gluedCurveHomeomorph z) (f₁.toIso_reindex .inl)).symm).trans <|
    hF.trans (congrArg (·.gluedCurveHomeomorph (g.toIso.gluedCurveHomeomorph z))
      (f₂.toIso_reindex .inl))

/-- **Forgetting the extra marks** of an isomorphism of marked domains: `domainIsoOfReindexIso`
of the isomorphism `f.reindex .inl` of `StableCurve.TreeCurve.Iso.reindex`, with the same
isomorphism of nodal curves, as an isomorphism of the domains of the pre-trajectories. -/
def domainIsoOfMarkedDomainIso {y : MarkedPreTrajectory σ γx γy β r}
    (f : x.markedDomain.Iso y.markedDomain) : x.domain.toTreeCurve.Iso y.domain.toTreeCurve :=
  x.domainIsoOfReindexIso (f.reindex .inl)

/-- Forgetting the extra marks keeps the isomorphism of nodal curves. -/
@[simp]
theorem toIso_domainIsoOfMarkedDomainIso {y : MarkedPreTrajectory σ γx γy β r}
    (f : x.markedDomain.Iso y.markedDomain) : (x.domainIsoOfMarkedDomainIso f).toIso = f.toIso :=
  (x.toIso_domainIsoOfReindexIso _).trans (TreeCurve.Iso.toIso_reindex ..)

/-- Forgetting the extra marks, the isomorphism acts on points as before. -/
@[simp]
theorem coe_domainIsoOfMarkedDomainIso {y : MarkedPreTrajectory σ γx γy β r}
    (f : x.markedDomain.Iso y.markedDomain) : ⇑(x.domainIsoOfMarkedDomainIso f) = ⇑f := by
  rw [← AuxiliaryIso.coe_toIso, toIso_domainIsoOfMarkedDomainIso, AuxiliaryIso.coe_toIso]

variable {x} in
/-- An isomorphism of the marked domains of two marked pre-trajectories keeps the index of the
cylinder to which the mark of each label is attached
(`TrajectoryDomain.attachedIndex_vertexEquiv`). -/
theorem val_attachedIndex_marking_point {y : MarkedPreTrajectory σ γx γy β r}
    (f : x.markedDomain.Iso y.markedDomain) (l : Fin 2 ⊕ Fin r) :
    (y.domain.attachedIndex (y.marking.point l).1 : ℕ) =
      x.domain.attachedIndex (x.marking.point l).1 := by
  have hl := TreeCurve.Iso.vertexEquiv_fst_point f l
  rw [← toIso_domainIsoOfMarkedDomainIso] at hl
  rw [← hl, TrajectoryDomain.attachedIndex_vertexEquiv,
    TrajectoryDomain.val_cylinderIndexEquiv_apply]

/-! ### Arrows of pre-trajectories that keep the extra marks -/

/-- An arrow `f : x.toPreTrajectory ⟶ y.toPreTrajectory` of pre-trajectories **keeps the extra
marks** when its isomorphism of domains carries the `i`-th extra mark of `x` to the `i`-th extra
mark of `y`, for every `i`. It carries the marks `x⁻` and `x⁺` to themselves already
(`KeepsExtraMarks.apply_marking_point`). The isomorphisms of marked Floer trajectories and of
marked thickened trajectories are the arrows whose arrows of pre-trajectories keep the extra
marks. -/
structure KeepsExtraMarks (x y : MarkedPreTrajectory σ γx γy β r)
    (f : x.toPreTrajectory ⟶ y.toPreTrajectory) : Prop where
  /-- The isomorphism of domains carries each extra mark to the extra mark of the same label. -/
  apply_marking_point_inr (i : Fin r) :
    PreTrajectory.Iso.domainIso f (x.marking.point (.inr i)) = y.marking.point (.inr i)

namespace KeepsExtraMarks

variable {x} {y z : MarkedPreTrajectory σ γx γy β r}

variable (x) in
/-- The identity keeps the extra marks. -/
protected theorem id : KeepsExtraMarks x x (𝟙 x.toPreTrajectory) :=
  ⟨fun _ ↦ by simp⟩

/-- A composite of arrows that keep the extra marks keeps them. -/
protected theorem comp {f : x.toPreTrajectory ⟶ y.toPreTrajectory}
    {g : y.toPreTrajectory ⟶ z.toPreTrajectory} (hf : KeepsExtraMarks x y f)
    (hg : KeepsExtraMarks y z g) : KeepsExtraMarks x z (f ≫ g) :=
  ⟨fun i ↦ by
    rw [PreTrajectory.domainIso_comp, AuxiliaryIso.trans_apply, hf.apply_marking_point_inr,
      hg.apply_marking_point_inr]⟩

/-- The inverse of an arrow that keeps the extra marks keeps them. -/
protected theorem inv {f : x.toPreTrajectory ⟶ y.toPreTrajectory} (hf : KeepsExtraMarks x y f) :
    KeepsExtraMarks y x (CategoryTheory.inv f) :=
  ⟨fun i ↦ by
    rw [PreTrajectory.domainIso_inv, ← hf.apply_marking_point_inr, AuxiliaryIso.symm_apply_apply]⟩

variable {f : x.toPreTrajectory ⟶ y.toPreTrajectory}

/-- An arrow that keeps the extra marks carries the mark of each label to the mark of the same
label. -/
theorem apply_marking_point (hf : KeepsExtraMarks x y f) (l : Fin 2 ⊕ Fin r) :
    PreTrajectory.Iso.domainIso f (x.marking.point l) = y.marking.point l := by
  rcases l with l | i
  · rw [x.marking_point_inl, y.marking_point_inl]
    exact TreeCurve.Iso.apply_point _ l
  · exact hf.apply_marking_point_inr i

/-- **The isomorphism of marked domains** of an arrow that keeps the extra marks: its isomorphism
of domains, which carries every mark of `x` to the mark of the same label of `y`. -/
def markedDomainIso (hf : KeepsExtraMarks x y f) : x.markedDomain.Iso y.markedDomain :=
  TreeCurve.Iso.mk' (PreTrajectory.Iso.domainIso f).toIso fun l ↦ by
    rw [AuxiliaryIso.coe_toIso]
    exact hf.apply_marking_point l

/-- The isomorphism of marked domains has the isomorphism of nodal curves of the isomorphism of
domains. -/
@[simp]
theorem toIso_markedDomainIso (hf : KeepsExtraMarks x y f) :
    hf.markedDomainIso.toIso = (PreTrajectory.Iso.domainIso f).toIso :=
  TreeCurve.Iso.toIso_mk' ..

end KeepsExtraMarks

/-- **Arrows that keep the extra marks are unique.** Two arrows of pre-trajectories from `x` to
`y` that keep the extra marks are equal, since their isomorphisms of marked domains are
isomorphisms of stable trees of spheres (`StableCurve.TreeCurve.Iso.subsingleton_of_isStable`). -/
theorem hom_ext_of_keepsExtraMarks {x y : MarkedPreTrajectory σ γx γy β r}
    {f g : x.toPreTrajectory ⟶ y.toPreTrajectory} (hf : KeepsExtraMarks x y f)
    (hg : KeepsExtraMarks x y g) : f = g := by
  have := TreeCurve.Iso.subsingleton_of_isStable (C' := y.markedDomain) x.isStable_markedDomain
  have h := congrArg AuxiliaryIso.toIso (Subsingleton.elim hf.markedDomainIso hg.markedDomainIso)
  rw [KeepsExtraMarks.toIso_markedDomainIso, KeepsExtraMarks.toIso_markedDomainIso] at h
  exact PreTrajectory.hom_ext (AuxiliaryIso.toIso_injective h)

/-- **`toCurve` is compatible with isomorphisms of marked domains.** For an isomorphism
`f` from the marked domain of `x` to that of `y`, `toCurve` of `y` at the image of a point `w` of
the glued curve of `x` under `f` is `toCurve` of `x` at `w`. -/
theorem toCurve_gluedCurveHomeomorph_of_iso {x y : MarkedPreTrajectory σ γx γy β r}
    (f : x.markedDomain.Iso y.markedDomain) (w : GluedCurve x.domain.data) :
    y.toCurve (f.toIso.gluedCurveHomeomorph w) = x.toCurve w := by
  rw [toCurve_def, toCurve_def]
  exact TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph f _ _ w

namespace KeepsExtraMarks

variable {x} {y : MarkedPreTrajectory σ γx γy β r} {f : x.toPreTrajectory ⟶ y.toPreTrajectory}

/-- **`toCurve` is compatible with arrows that keep the extra marks.** For an arrow `f` of
pre-trajectories from `x` to `y` that keeps the extra marks, `toCurve` of `y` at the image of a
point `w` of the glued curve of `x` under the isomorphism of domains of `f` is `toCurve` of `x`
at `w`. -/
theorem toCurve_gluedCurveHomeomorph (hf : KeepsExtraMarks x y f)
    (w : GluedCurve x.domain.data) :
    y.toCurve ((PreTrajectory.Iso.domainIso f).toIso.gluedCurveHomeomorph w) = x.toCurve w := by
  rw [← hf.toIso_markedDomainIso]
  exact toCurve_gluedCurveHomeomorph_of_iso hf.markedDomainIso w

/-- If an arrow of pre-trajectories from `x` to `y` keeps the extra marks, the marked domains of
`x` and `y` have the same point in the space of stable curves. -/
theorem toModuli_markedDomain_eq (hf : KeepsExtraMarks x y f) :
    x.markedDomain.toModuli x.isStable_markedDomain =
      y.markedDomain.toModuli y.isStable_markedDomain :=
  TreeCurve.toModuli_eq_of_iso _ hf.markedDomainIso _ _

/-- If an arrow of pre-trajectories from `x` to `y` keeps the extra marks, `toCurve` of `x` and
of `y` have the same range: the fibre of the universal curve over the common point of their marked
domains. -/
theorem range_toCurve_eq (hf : KeepsExtraMarks x y f) : range x.toCurve = range y.toCurve := by
  rw [range_toCurve, range_toCurve, hf.toModuli_markedDomain_eq]

/-- **Marked pre-trajectories related by an arrow that keeps the extra marks have the same
graph**, for compact `M`. -/
theorem graph_eq [CompactSpace M] (hf : KeepsExtraMarks x y f) : x.graph = y.graph := by
  -- The isomorphism of domains carries the punctured domain of `x` onto that of `y`
  -- (`TrajectoryDomain.puncturedHomeomorph`), compatibly with `toCurve` and with the maps `w`.
  refine TopologicalSpace.NonemptyCompacts.ext ?_
  rw [coe_graph, coe_graph, ← (TrajectoryDomain.puncturedHomeomorph
    (PreTrajectory.Iso.domainIso f)).surjective.range_comp]
  refine congrArg (closure ∘ range) (funext fun z ↦ ?_)
  rw [Function.comp_apply, TrajectoryDomain.coe_puncturedHomeomorph_apply,
    hf.toCurve_gluedCurveHomeomorph, PreTrajectory.Iso.map_puncturedHomeomorph]

end KeepsExtraMarks

/-- **The projection of the graph** to the universal curve is the range of `toCurve`, for compact
Hausdorff `M`. -/
theorem image_fst_graph [CompactSpace M] [T2Space M] :
    Prod.fst '' (x.graph : Set (StableCurve.Moduli (Option (Fin 2 ⊕ Fin r)) ×
      (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)))) = range x.toCurve := by
  -- Over a point `z` of the punctured domain lies `(toCurve z, w z)`, and over a puncture the
  -- loop at it.
  ext c
  constructor
  · rintro ⟨⟨c, y⟩, h, rfl⟩
    rcases x.mem_graph_iff.1 h with ⟨z, rfl, -⟩ | ⟨j, rfl, -⟩
    exacts [mem_range_self _, mem_range_self _]
  · rintro ⟨g, rfl⟩
    by_cases hg : g ∈ x.domain.punctured
    · exact ⟨_, x.mk_toCurve_map_mem_graph ⟨g, hg⟩, rfl⟩
    · obtain ⟨j, rfl⟩ : g ∈ range x.domain.puncture := x.domain.compl_coe_punctured ▸ hg
      exact ⟨_, x.mem_graph_iff.2 (.inr ⟨j, rfl, mem_range_self 0⟩), rfl⟩

section GraphEq

variable {x} {y : MarkedPreTrajectory σ γx γy β r}

/-- Marked pre-trajectories with the same graph have marked domains with the same point in the
space of stable curves: the projections of their graphs are the fibres of the universal curve over
these points. -/
private theorem toModuli_markedDomain_eq_of_graph_eq [CompactSpace M] [T2Space M]
    (h : x.graph = y.graph) :
    x.markedDomain.toModuli x.isStable_markedDomain =
      y.markedDomain.toModuli y.isStable_markedDomain := by
  have hr : range x.toCurve = range y.toCurve := by
    rw [← image_fst_graph, ← image_fst_graph, h]
  obtain ⟨g, hg⟩ : x.toCurve (x.markPoint ⟨0, x.one_le⟩) ∈ range y.toCurve :=
    hr ▸ mem_range_self _
  rw [← proj_toCurve x (x.markPoint ⟨0, x.one_le⟩), ← hg, proj_toCurve]

/-- **Marked pre-trajectories with the same graph have isomorphic marked domains**, for compact
Hausdorff `M`: there is an isomorphism `f` of their marked domains such that `w_y ∘ f = w_x` on
the punctured domain of `x`, for the maps `w = PreTrajectory.map`. -/
theorem exists_markedDomainIso_of_graph_eq [CompactSpace M] [T2Space M]
    (h : x.graph = y.graph) :
    ∃ f : x.markedDomain.Iso y.markedDomain, ∀ z,
      y.map (TrajectoryDomain.puncturedHomeomorph (x.domainIsoOfMarkedDomainIso f) z) =
        x.map z := by
  -- The marked domains have the same point in the space of stable curves, so they are
  -- isomorphic, by an isomorphism `f` compatible with `toCurve`. At a point `z` of the punctured
  -- domain of `x`, the point `(toCurve z, w z)` of the graph of `y` lies over the image of `z`,
  -- which is not a puncture, so `mem_graph_iff` gives that `w` of `y` takes the value `w z` there.
  obtain ⟨f⟩ := (TreeCurve.nonempty_iso_iff_toModuli_eq x.isStable_markedDomain
    y.isStable_markedDomain).2 (toModuli_markedDomain_eq_of_graph_eq h)
  refine ⟨f, fun z ↦ ?_⟩
  have hc := toCurve_gluedCurveHomeomorph_of_iso f z
  rw [← toIso_domainIsoOfMarkedDomainIso, ← TrajectoryDomain.coe_puncturedHomeomorph_apply] at hc
  have hz : (x.toCurve z, x.map z) ∈ y.graph := h ▸ x.mk_toCurve_map_mem_graph z
  rcases y.mem_graph_iff.1 hz with ⟨z', hz', hw⟩ | ⟨j, hj, -⟩
  · rwa [← Subtype.ext (y.toCurve_injective (hz'.trans hc.symm))]
  · rw [← hc] at hj
    exact (y.domain.puncture_notMem_punctured j (y.toCurve_injective hj ▸
      (TrajectoryDomain.puncturedHomeomorph (x.domainIsoOfMarkedDomainIso f) z).property)).elim

end GraphEq

end MarkedPreTrajectory

/-! ### Keeping and adding extra marks -/

/-- The embedding of the labels of the marks of a marked pre-trajectory with `m` extra marks into
those of one with `r` extra marks given by `e : Fin m ↪ Fin r`: it keeps the marks `x⁻` and `x⁺`
and sends the `i`-th extra mark to the `e i`-th. -/
abbrev markLabelEmbedding {m r : ℕ} (e : Fin m ↪ Fin r) : Fin 2 ⊕ Fin m ↪ Fin 2 ⊕ Fin r :=
  Function.Embedding.sumMap (.refl _) e

namespace MarkedPreTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {m r : ℕ} (x : MarkedPreTrajectory σ γx γy β r) (e : Fin m ↪ Fin r)

/-- **Keeping only some of the extra marks.** For `e : Fin m ↪ Fin r` such that the domain with
only the marks `x⁻`, `x⁺` and the extra marks `e i` is stable, the marked pre-trajectory with the
same pre-trajectory and only these marks, the `i`-th extra mark being the `e i`-th of `x`. -/
@[expose] def restrictMarks (h : (x.markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    MarkedPreTrajectory σ γx γy β m where
  toPreTrajectory := x.toPreTrajectory
  marking := x.marking.reindex (markLabelEmbedding e)
  marking_point_inl l := by
    rw [Marking.point_reindex]
    exact x.marking_point_inl l
  isStable_markedDomain := h

variable {x e} (h : (x.markedDomain.reindex (markLabelEmbedding e)).IsStable)

/-- The marked pre-trajectory with fewer marks has the pre-trajectory of `x`. -/
@[simp]
theorem toPreTrajectory_restrictMarks :
    (x.restrictMarks e h).toPreTrajectory = x.toPreTrajectory :=
  (rfl)

/-- The marks of the marked pre-trajectory with fewer marks are those of `x` with the labels in
the range of `markLabelEmbedding e`. -/
@[simp]
theorem marking_restrictMarks :
    (x.restrictMarks e h).marking = x.marking.reindex (markLabelEmbedding e) :=
  (rfl)

/-- An arrow of pre-trajectories that keeps the extra marks of `x` and `y` keeps those of the
marked pre-trajectories with only the extra marks `e i` kept. -/
theorem KeepsExtraMarks.restrictMarks {y : MarkedPreTrajectory σ γx γy β r}
    {f : x.toPreTrajectory ⟶ y.toPreTrajectory} (hf : KeepsExtraMarks x y f)
    (hy : (y.markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    KeepsExtraMarks (x.restrictMarks e h) (y.restrictMarks e hy) f :=
  ⟨fun i ↦ by
    rw [marking_restrictMarks, marking_restrictMarks, Marking.point_reindex,
      Marking.point_reindex]
    exact hf.apply_marking_point_inr (e i)⟩

/-- The marked domain of the marked pre-trajectory with fewer marks is the marked domain with the
other marks forgotten, without contracting. -/
theorem markedDomain_restrictMarks :
    (x.restrictMarks e h).markedDomain = x.markedDomain.reindex (markLabelEmbedding e) :=
  (rfl)

/-- **Forgetting marks on the universal curve sends `toCurve` to `toCurve`.** Forgetting along
`(markLabelEmbedding e).optionMap` sends the point of the universal curve of a point `z` of the
domain to the point of `z` for the marked pre-trajectory with only the marks `e i` kept. -/
theorem forget_toCurve (z : GluedCurve x.domain.data) :
    StableCurve.forget (markLabelEmbedding e).optionMap
        (Fintype.three_le_card_option_fin_two_sum (Fin m)) (x.toCurve z) =
      (x.restrictMarks e h).toCurve z := by
  rw [toCurve_def, TreeCurve.forget_fiberHomeomorph_of_isStable_reindex _ _ h,
    (x.restrictMarks e h).toCurve_def z]
  -- The marked domain of `x.restrictMarks e h` is `x.markedDomain.reindex (markLabelEmbedding e)`
  -- by definition (`markedDomain_restrictMarks`), and the proofs of stability are equal.
  rfl

/-- **Points of the universal curve through the contraction.** Let `ys i` be marked
pre-trajectories with `k` extra marks whose kept marks along `e` are stable, let `C` be a stable
tree, and let `f` be an isomorphism from `C` with the marks outside the range of
`markLabelEmbedding e` forgotten to the marked domain of `x`. If the points `zs i` of the domains
of `ys i` have images on the universal curve that tend to the point of `z` in the fibre over `C`,
then their images for the marked pre-trajectories with only the marks along `e` kept tend to
`x.toCurve` at the image of `z` under the contraction `C.contraction (markLabelEmbedding e)`
followed by `f`. -/
theorem tendsto_toCurve_restrictMarks {m k : ℕ} {e : Fin m ↪ Fin k} {ι : Type*}
    {l : Filter ι} {ys : ι → MarkedPreTrajectory σ γx γy β k}
    (hys : ∀ i, ((ys i).markedDomain.reindex (markLabelEmbedding e)).IsStable)
    {C : TreeCurve (Fin 2 ⊕ Fin k)} {hC : C.IsStable} {x : MarkedPreTrajectory σ γx γy β m}
    (f : (C.forget (markLabelEmbedding e)).Iso x.markedDomain) {z : GluedCurve C.data}
    {zs : ∀ i, GluedCurve (ys i).domain.data}
    (hz : Filter.Tendsto (fun i ↦ (ys i).toCurve (zs i)) l (𝓝 (TreeCurve.fiberHomeomorph hC z))) :
    Filter.Tendsto (fun i ↦ ((ys i).restrictMarks e (hys i)).toCurve (zs i)) l
      (𝓝 (x.toCurve (f.toIso.gluedCurveHomeomorph (C.contraction (markLabelEmbedding e) z)))) := by
  have h' := Fintype.le_card_option_of_le_card x.three_le_card
  have h := ((continuous_forget (markLabelEmbedding e).optionMap h').tendsto _).comp hz
  rw [TreeCurve.forget_fiberHomeomorph _ hC x.three_le_card] at h
  rw [toCurve_def, TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph f
    (C.isStable_forget _ x.three_le_card)]
  exact h.congr fun i ↦ forget_toCurve (hys i) (zs i)

/-- **The points of the graph of the marked pre-trajectory with fewer marks over the punctured
domain.** For a point `z` of the punctured domain of `x`, the point of `z` on the universal curve
of `x.restrictMarks e h`, paired with the value of `w` of `x` at `z`, lies in the graph of
`x.restrictMarks e h`. -/
theorem mk_toCurve_map_mem_graph_restrictMarks [CompactSpace M] (z : x.domain.punctured) :
    ((x.restrictMarks e h).toCurve (z : GluedCurve x.domain.data), x.map z) ∈
      (x.restrictMarks e h).graph :=
  -- `x.restrictMarks e h` has the pre-trajectory of `x` by definition
  -- (`toPreTrajectory_restrictMarks`), so the same punctured domain and the same map `w`.
  (x.restrictMarks e h).mk_toCurve_map_mem_graph z

/-- **The graph of the marked pre-trajectory with fewer marks.** For compact Hausdorff `M`,
forgetting marks on the universal curves along `(markLabelEmbedding e).optionMap`, times the
identity of `M × S¹ × Δⁿ`, carries the graph of a marked pre-trajectory onto the graph of the
marked pre-trajectory with only the extra marks `e i` kept. -/
theorem graph_restrictMarks [CompactSpace M] [T2Space M] :
    (x.restrictMarks e h).graph = x.graph.map
      (Prod.map (StableCurve.forget (markLabelEmbedding e).optionMap
        (Fintype.three_le_card_option_fin_two_sum (Fin m))) id)
      ((continuous_forget _ (Fintype.three_le_card_option_fin_two_sum (Fin m))).prodMap
        continuous_id) := by
  refine TopologicalSpace.NonemptyCompacts.ext ?_
  rw [TopologicalSpace.NonemptyCompacts.coe_map, coe_graph, coe_graph,
    image_closure_of_isCompact x.isCompact_graph
      ((continuous_forget _ _).prodMap continuous_id).continuousOn, ← range_comp]
  congr 2
  funext z
  -- The second components agree since `x.restrictMarks e h` has the pre-trajectory of `x`, so
  -- the same map `w`, by definition (`toPreTrajectory_restrictMarks`).
  exact Prod.ext (forget_toCurve h z.val).symm rfl

/-- **Adding extra marks.** The marked pre-trajectory with the pre-trajectory of `y` and the marks
`P`, a marking of the domain of `y` labelled by `Fin 2 ⊕ Fin r` whose relabelling along
`markLabelEmbedding e` is the marking of `y` and with which the domain is stable. -/
@[expose] def extendMarks (y : MarkedPreTrajectory σ γx γy β m)
    (P : Marking y.domain.data (Fin 2 ⊕ Fin r)) (hP : P.reindex (markLabelEmbedding e) = y.marking)
    (hst : (y.domain.toTreeCurve.withMarking P).IsStable) : MarkedPreTrajectory σ γx γy β r where
  toPreTrajectory := y.toPreTrajectory
  marking := P
  marking_point_inl l := by
    rw [← y.marking_point_inl, ← hP, Marking.point_reindex, Function.Embedding.coe_sumMap,
      Sum.map_inl, Function.Embedding.refl_apply]
  isStable_markedDomain := hst

section extendMarks

variable {y : MarkedPreTrajectory σ γx γy β m} {P : Marking y.domain.data (Fin 2 ⊕ Fin r)}
  (hP : P.reindex (markLabelEmbedding e) = y.marking)
  (hst : (y.domain.toTreeCurve.withMarking P).IsStable)

/-- The marked pre-trajectory with added marks has the pre-trajectory of `y`. -/
@[simp]
theorem toPreTrajectory_extendMarks :
    (y.extendMarks P hP hst).toPreTrajectory = y.toPreTrajectory :=
  (rfl)

/-- The marks of the marked pre-trajectory with added marks are `P`. -/
@[simp]
theorem marking_extendMarks : (y.extendMarks P hP hst).marking = P :=
  (rfl)

/-- The marked domain of the marked pre-trajectory with added marks is the domain of `y` with the
marks `P`. -/
theorem markedDomain_extendMarks :
    (y.extendMarks P hP hst).markedDomain = y.domain.toTreeCurve.withMarking P :=
  (rfl)

/-- Forgetting the added marks of the marked domain gives back the marked domain of `y`. -/
theorem reindex_markedDomain_extendMarks :
    (y.extendMarks P hP hst).markedDomain.reindex (markLabelEmbedding e) = y.markedDomain := by
  rw [markedDomain_extendMarks, TreeCurve.reindex_withMarking, hP]

/-- The marked domain of the marked pre-trajectory with added marks stays stable when the added
marks are forgotten. -/
theorem isStable_reindex_markedDomain_extendMarks :
    ((y.extendMarks P hP hst).markedDomain.reindex (markLabelEmbedding e)).IsStable :=
  (reindex_markedDomain_extendMarks hP hst) ▸ y.isStable_markedDomain

/-- Keeping only the extra marks `e i` of the marked pre-trajectory with added marks gives `y`. -/
@[simp]
theorem restrictMarks_extendMarks
    (h : ((y.extendMarks P hP hst).markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    (y.extendMarks P hP hst).restrictMarks e h = y :=
  ext (toPreTrajectory_restrictMarks h) <| by
    rw [marking_restrictMarks, marking_extendMarks]
    exact heq_of_eq hP

end extendMarks

/-- **Extra marks can be added along an isomorphism of domains.** Let `y` be a marked
pre-trajectory with `m` extra marks and `C` a stable tree of spheres with marks labelled by
`Fin 2 ⊕ Fin r` that stays stable with only the marks of the range of `markLabelEmbedding e`, and
that then has the point of the marked domain of `y`. Then `y` is the marked pre-trajectory with
only the extra marks `e i` kept of a marked pre-trajectory `x` with `r` extra marks whose marked
domain has the point of `C`. The marks of `x` are those of `C`, carried to the domain of `y` by
the isomorphism of `C.reindex (markLabelEmbedding e)` with the marked domain of `y`
(`StableCurve.TreeCurve.nonempty_iso_iff_toModuli_eq`,
`StableCurve.TreeCurve.exists_withMarking_iso_of_iso_reindex`). -/
theorem exists_restrictMarks_eq (y : MarkedPreTrajectory σ γx γy β m)
    {C : TreeCurve (Fin 2 ⊕ Fin r)} (hC : C.IsStable)
    (h : (C.reindex (markLabelEmbedding e)).IsStable)
    (hCy : (C.reindex (markLabelEmbedding e)).toModuli h =
      y.markedDomain.toModuli y.isStable_markedDomain) :
    ∃ (x : MarkedPreTrajectory σ γx γy β r)
      (hx : (x.markedDomain.reindex (markLabelEmbedding e)).IsStable),
      x.restrictMarks e hx = y ∧
        x.markedDomain.toModuli x.isStable_markedDomain = C.toModuli hC := by
  obtain ⟨f⟩ := (TreeCurve.nonempty_iso_iff_toModuli_eq h y.isStable_markedDomain).2 hCy
  -- The marks of `C`, carried to the domain of `y`.
  obtain ⟨P, hPy, ⟨g⟩⟩ := TreeCurve.exists_withMarking_iso_of_iso_reindex _ f
  rw [TreeCurve.marking_withMarking] at hPy
  have hPC : (y.domain.toTreeCurve.withMarking P).IsStable := g.isStable_iff.1 hC
  refine ⟨y.extendMarks P hPy hPC, isStable_reindex_markedDomain_extendMarks hPy hPC,
    restrictMarks_extendMarks hPy hPC _, ?_⟩
  simp only [markedDomain_extendMarks]
  exact ((TreeCurve.nonempty_iso_iff_toModuli_eq hC hPC).1 ⟨g⟩).symm

/-- **Two markings of one pre-trajectory merge into one.** Let `x` and `x'` be marked
pre-trajectories with `r` and `s` extra marks and `f` an isomorphism from the pre-trajectory of
`x'` to that of `x`. Then there are embeddings `e : Fin r ↪ Fin k` and `e' : Fin s ↪ Fin k`, whose
ranges cover `Fin k`, and a marking `R` of the domain of `x` labelled by `Fin 2 ⊕ Fin k`, with
which the domain is stable, whose relabelling along `markLabelEmbedding e` is the marking of `x`,
and whose relabelling along `markLabelEmbedding e'` is the marking of `x'` carried over by the
isomorphism of domains of `f`. The marked domain of `x.extendMarks R hRe hst` stays stable when
only the marks of the range of `markLabelEmbedding e'` are kept; with only those of the range of
`markLabelEmbedding e`, it is the marked domain of `x`
(`reindex_markedDomain_extendMarks`). -/
theorem exists_extendMarks_of_iso {s : ℕ} (x : MarkedPreTrajectory σ γx γy β r)
    (x' : MarkedPreTrajectory σ γx γy β s) (f : x'.toPreTrajectory ⟶ x.toPreTrajectory) :
    ∃ (k : ℕ) (e : Fin r ↪ Fin k) (e' : Fin s ↪ Fin k)
      (R : Marking x.domain.data (Fin 2 ⊕ Fin k))
      (hRe : R.reindex (markLabelEmbedding e) = x.marking)
      (hst : (x.domain.toTreeCurve.withMarking R).IsStable),
      (∀ l, PreTrajectory.Iso.domainIso f (x'.marking.point l) =
        (R.reindex (markLabelEmbedding e')).point l) ∧
      ((x.extendMarks R hRe hst).markedDomain.reindex (markLabelEmbedding e')).IsStable ∧
      ∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t := by
  -- The extra marks of `R` are the points of the domain of `x` that carry an extra mark of `x` or
  -- an extra mark of `x'` carried over by the isomorphism of domains `F`; an extra mark of `x` and
  -- one of `x'` may sit at the same point, so `k` can be less than `r + s`.
  set F := PreTrajectory.Iso.domainIso f
  have hP (l : Fin 2) :
      x.marking.point (.inl l) = (x'.marking.map F.toIso).point (.inl l) := by
    rw [Marking.point_map, AuxiliaryIso.coe_toIso, x'.marking_point_inl, x.marking_point_inl]
    exact (TreeCurve.Iso.apply_point _ l).symm
  obtain ⟨k, e, e', R, hRe, hRe', he⟩ := x.marking.exists_reindex_sumMap_eq_and_eq _ hP
  replace hRe : R.reindex (markLabelEmbedding e) = x.marking := hRe
  have hRe'' (l) : F (x'.marking.point l) = (R.reindex (markLabelEmbedding e')).point l := by
    rw [markLabelEmbedding, hRe', Marking.point_map, AuxiliaryIso.coe_toIso]
  -- The domain with all these marks is stable, since it is with fewer of them.
  have hst : (x.domain.toTreeCurve.withMarking R).IsStable := by
    refine TreeCurve.IsStable.of_reindex (e := markLabelEmbedding e) ?_
    rw [TreeCurve.reindex_withMarking, hRe]
    exact x.isStable_markedDomain
  refine ⟨k, e, e', R, hRe, hst, hRe'', ?_, he⟩
  -- The domain with the marks `e' j` is isomorphic to the marked domain of `x'`.
  rw [markedDomain_extendMarks, TreeCurve.reindex_withMarking]
  exact (TreeCurve.Iso.mk' (C := x'.markedDomain)
    (C' := x.domain.toTreeCurve.withMarking (R.reindex (markLabelEmbedding e'))) F.toIso
    fun l ↦ by rw [AuxiliaryIso.coe_toIso]; exact hRe'' l).isStable_iff.1 x'.isStable_markedDomain

end MarkedPreTrajectory

end SymplecticGeometry.Floer

end
