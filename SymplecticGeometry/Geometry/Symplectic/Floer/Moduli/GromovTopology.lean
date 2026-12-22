/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.UniversalCurve
public import SymplecticGeometry.CategoryTheory.Groupoid.InducedWide
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Punctures
public import SymplecticGeometry.Topology.Sets.VietorisTopology
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.Analysis.Convex.OrderPolytope
import SymplecticGeometry.CategoryTheory.InducedCategory
import SymplecticGeometry.Geometry.Manifold.IsManifold.SecondCountable
import SymplecticGeometry.Order.Filter.Ultrafilter

/-!
# Marked Floer trajectories and the Gromov topology

The Gromov topology on the moduli space of Floer trajectories is defined through trajectories
with extra marked points: once the domain carries enough marks to be a stable curve, it is a
fibre of the universal curve over the space of stable genus-zero curves, and trajectories can be
compared through their graphs in the product of the universal curve with the target. This file
introduces these marked trajectories, their graphs, their moduli space and its topology, and
through them the Gromov topology on the moduli space of trajectories.

A marked trajectory `SymplecticGeometry.Floer.MarkedTrajectory σ p q r` is a stable Floer
trajectory together with `r` further marks on its domain, pairwise distinct, distinct from the
marks `x⁻` and `x⁺` and away from the nodes, such that the domain with all `2 + r` marks is a
stable tree of spheres. The marks are labelled by `Fin 2 ⊕ Fin r`: the label `inl l` is the mark
`l` of the trajectory (`x⁻` for `0`, `x⁺` for `1`), and the label `inr i` the `i`-th extra mark.
The extra marks lie in the punctured domain (`MarkedTrajectory.markPoint`), and stability forces
`1 ≤ r` (`MarkedTrajectory.one_le`): there are no marked trajectories, and no classes of them,
without extra marks (the `IsEmpty` instances).

The domain with all marks, `MarkedTrajectory.markedDomain`, has the components, nodes and gluing
data of the domain of the trajectory (`StableCurve.TreeCurve.withMarking`), and forgetting the
extra marks gives back that domain (`MarkedTrajectory.reindex_inl_markedDomain`). Its glued
curve is the fibre of the universal curve `StableCurve.Moduli (Option (Fin 2 ⊕ Fin r))` over the
point of the marked domain, through `StableCurve.TreeCurve.fiberHomeomorph`; this gives the map
`MarkedTrajectory.toCurve`.

The graph of a marked trajectory, for compact `M`, is the closure of the points `(toCurve z, w z)`
for `z` in the punctured domain, with `w = PreTrajectory.map`. Over the punctures `y_j` of the
domain (`TrajectoryDomain.puncture`) it adds the loops `PreTrajectory.punctureLoop j` and nothing
else. The proof splits a point of the closure by the point of the glued curve below it: off the
punctures `w` is continuous there, and at a puncture the punctured neighbourhoods are the ends of
the cylinders that meet there (`TrajectoryDomain.nhdsNE_puncture`), where the cluster points of
`w` are the points of the loop.

Isomorphic marked trajectories have the same graph, so the graph is a function on classes,
`markedModuli.graph`, and a class is determined by its graph (`markedModuli.graph_injective`):
the projection of the graph to the universal curve is the fibre over the point of the marked
domain (`MarkedTrajectory.image_fst_graph`), so two marked trajectories with the same graph have
isomorphic marked domains (`StableCurve.TreeCurve.nonempty_iso_iff_crossRatios_eq`), and
`mem_graph_iff` shows that this isomorphism intertwines their maps `w`. The topology on
`markedModuli σ p q r` is induced by `graph` from the Vietoris topology on nonempty compact sets,
so it is defined without a metric. For any metrics on the universal curve and on the target that
induce their topologies, it is the topology of the Hausdorff distance of graphs
(`markedModuli.nhds_eq_hausdorff`), by Mathlib's `IsCompact.nhds_hausdorff_eq_nhds_vietoris`.

Forgetting the extra marks, `forgetMarks r`, sends the class of a marked trajectory to the class
of its trajectory in `trajectoryModuli σ p q`. The Gromov topology on `trajectoryModuli σ p q`
is the finest topology that makes all these maps continuous, the supremum over `r` of the
topologies that they coinduce: a set is open when its preimage under each `forgetMarks r` is.

## Main definitions

* `SymplecticGeometry.Floer.MarkedTrajectory`: the marked trajectories of type `(σ, p, q)` with
  `r` extra marks.
* `SymplecticGeometry.Floer.MarkedTrajectory.markedDomain`: the domain with all its marks, a
  stable tree of spheres (the field `MarkedTrajectory.isStable_markedDomain`).
* `SymplecticGeometry.Floer.MarkedTrajectory.toCurve`: the glued curve of the domain, sent onto
  the fibre of the universal curve over the point of the marked domain.
* `SymplecticGeometry.Floer.MarkedTrajectory.graph`: the graph of a marked trajectory, a nonempty
  compact subset of the product of the universal curve with `M × S¹ × Δⁿ`, for compact `M`.
* `SymplecticGeometry.Floer.MarkedTrajectory.Iso`: the isomorphisms of marked trajectories,
  isomorphisms of trajectories that carry each extra mark to the extra mark of the same label,
  with the isomorphism of marked domains `Iso.markedDomainIso`, and conversely the isomorphism
  `Iso.ofMarkedDomainIso` of an isomorphism of marked domains that intertwines the maps `w`.
  They are the arrows of a groupoid structure on marked trajectories, as for
  `SymplecticGeometry.Floer.Trajectory`.
* `SymplecticGeometry.Floer.markedModuli`: the isomorphism classes of marked trajectories, the
  quotient by `CategoryTheory.isIsomorphicSetoid`, with `markedModuli.mk`, `markedModuli.ind`
  and `markedModuli.lift`.
* `SymplecticGeometry.Floer.markedModuli.graph`: the graph of a class, for compact `M`, and the
  instance `TopologicalSpace (markedModuli σ p q r)` that it induces.
* `SymplecticGeometry.Floer.forgetMarks`: the map from classes of marked trajectories to classes
  of trajectories that forgets the extra marks, and the instance
  `TopologicalSpace (trajectoryModuli σ p q)`, the Gromov topology, for compact `M`.

## Main results

* `SymplecticGeometry.Floer.MarkedTrajectory.toCurve_injective`,
  `SymplecticGeometry.Floer.MarkedTrajectory.continuous_toCurve` and
  `SymplecticGeometry.Floer.MarkedTrajectory.range_toCurve`: `toCurve` is a continuous injection
  whose range is the fibre of `StableCurve.proj` over the point of the marked domain. It sends
  each mark to the value of its section of the universal curve
  (`MarkedTrajectory.toCurve_mk_marking_point`), and the points of the fibre off the node locus
  and off the sections of `x⁻` and `x⁺` come from the punctured domain
  (`MarkedTrajectory.exists_toCurve_eq_of_notMem_nodeLocus`).
* `SymplecticGeometry.Floer.MarkedTrajectory.mem_graph_iff`: for compact Hausdorff `M`, the
  points of the graph are the points `(toCurve z, w z)` and, over each puncture, the points of the
  loop over it. `SymplecticGeometry.Floer.MarkedTrajectory.isCompact_graph` gives the compactness
  that the definition of the graph needs, and `MarkedTrajectory.mk_toCurve_map_mem_graph` the
  points over the punctured domain, without the Hausdorff hypothesis.
* `SymplecticGeometry.Floer.MarkedTrajectory.Iso.toCurve_gluedCurveHomeomorph`: `toCurve` is
  compatible with isomorphisms, from
  `StableCurve.TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph`.
* `SymplecticGeometry.Floer.MarkedTrajectory.Iso.instSubsingleton`: there is at most one
  isomorphism between two marked trajectories, since a stable tree of spheres has no
  automorphism but the identity (`StableCurve.TreeCurve.Iso.subsingleton_of_isStable`); hence
  also `MarkedTrajectory.instSubsingletonHom` for the arrows of the groupoid.
* `SymplecticGeometry.Floer.markedModuli.mk_eq_mk_iff`: two marked trajectories have the same
  class exactly when they are isomorphic.
* `SymplecticGeometry.Floer.markedModuli.graph_injective`: for compact Hausdorff `M`, a class is
  determined by its graph, so that `graph` is an embedding (`markedModuli.isEmbedding_graph`)
  and the moduli space is Hausdorff. For compact `M` it is also second countable
  (`markedModuli.instSecondCountableTopology`), as a subspace of the nonempty compact subsets of
  a second countable space.
* `SymplecticGeometry.Floer.markedModuli.nhds_eq_hausdorff`: the topology does not depend on the
  metrics; for any of them, it is that of the Hausdorff distance of graphs.
* `SymplecticGeometry.Floer.isOpen_trajectoryModuli_iff`,
  `SymplecticGeometry.Floer.continuous_trajectoryModuli_iff` and
  `SymplecticGeometry.Floer.continuous_forgetMarks`: a set of classes of trajectories is open
  exactly when its preimage under every `forgetMarks r` is, a map out of these classes is
  continuous exactly when its composite with every `forgetMarks r` is, and these maps are
  continuous.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.2.3 and the description after
  Definition 9.1.3, for the Gromov topology on spaces of Floer trajectories.
* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Definition 2.23,
  for the analogous Gromov topology in that setting.
-/

public noncomputable section

open CategoryTheory Set Filter Topology TauCeti NodalGluing

namespace SymplecticGeometry.Floer

open StableCurve
open scoped OnePoint

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- **A marked Floer trajectory** of type `(σ, p, q)` with `r` extra marks: a stable Floer
trajectory together with marks on its domain labelled by `Fin 2 ⊕ Fin r`, such that

* the mark of `inl l` is the mark `l` of the domain (`x⁻` for `l = 0`, `x⁺` for `l = 1`);
* the domain with all these marks is a stable tree of spheres.

Being a `Marking`, the marks are pairwise distinct and none of them is a node point; the extra
marks `inr i` therefore lie in the punctured domain (`markPoint`). -/
structure MarkedTrajectory (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))) (r : ℕ) : Type 1
    extends Trajectory σ p q where
  /-- The trajectory is stable. -/
  isStable : toTrajectory.IsStable
  /-- The marks of the domain, the two marks of the trajectory and the extra ones. -/
  marking : Marking domain.data (Fin 2 ⊕ Fin r)
  /-- The marks of the labels `inl l` are those of the trajectory. -/
  marking_point_inl : ∀ l, marking.point (.inl l) = domain.marking.point l
  /-- The domain with all the marks is stable. -/
  isStable_markedDomain : (domain.toTreeCurve.withMarking marking).IsStable

namespace MarkedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {r : ℕ} (x : MarkedTrajectory σ p q r)

/-- **Extensionality of marked trajectories.** Two marked trajectories with the same trajectory
and the same marks are equal. The marks lie on the domains of the trajectories, so their equality
is heterogeneous. -/
theorem ext {x y : MarkedTrajectory σ p q r} (h : x.toTrajectory = y.toTrajectory)
    (hm : HEq x.marking y.marking) : x = y := by
  obtain ⟨x, _, P, _, _⟩ := x
  obtain ⟨y, _, Q, _, _⟩ := y
  cases h
  cases hm
  rfl

/-! ### The marked domain -/

/-- **The marked domain** of a marked trajectory: its domain, with the same components, nodes
and gluing data, and with all `2 + r` marks. It is reducible so that its components and its glued
curve are seen to be those of the domain. -/
abbrev markedDomain : TreeCurve (Fin 2 ⊕ Fin r) :=
  x.domain.toTreeCurve.withMarking x.marking

/-- The marks of the marked domain are the marks of the marked trajectory. -/
theorem marking_markedDomain : x.markedDomain.marking = x.marking :=
  (rfl)

/-- Forgetting the extra marks of the marking of a marked trajectory gives the marking of its
domain. -/
@[simp]
theorem marking_reindex_inl :
    x.marking.reindex .inl = x.domain.marking :=
  Marking.reindex_eq_iff.2 x.marking_point_inl

/-- **Forgetting the extra marks** of the marked domain, without contracting, gives back the
domain of the trajectory. -/
@[simp]
theorem reindex_inl_markedDomain :
    x.markedDomain.reindex .inl = x.domain.toTreeCurve :=
  TreeCurve.reindex_withMarking_of_point_eq _ x.marking_point_inl

/-- A marked trajectory has at least three marks, its two ends and its extra marks: its marked
domain is a stable tree of spheres. -/
theorem three_le_card (x : MarkedTrajectory σ p q r) : 3 ≤ Fintype.card (Fin 2 ⊕ Fin r) :=
  x.markedDomain.three_le_card_of_isStable x.isStable_markedDomain

/-- A marked trajectory has at least one extra mark: a stable tree of spheres has at least three
marks. -/
theorem one_le (x : MarkedTrajectory σ p q r) : 1 ≤ r := by
  have h := x.three_le_card
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

/-- There are no marked trajectories without extra marks (`MarkedTrajectory.one_le`). -/
instance : IsEmpty (MarkedTrajectory σ p q 0) :=
  ⟨fun x ↦ by simpa using x.one_le⟩

/-- The point of the domain carrying the `i`-th extra mark is neither the point `0` nor the point
`∞` of a cylinder: these are the marks `x⁻`, `x⁺` and node points. -/
theorem marking_point_inr_ne (i : Fin r) (j : Fin (x.domain.length + 1)) :
    x.marking.point (.inr i) ≠ ⟨x.domain.cylinders j, ((0 : ℂ) : OnePoint ℂ)⟩ ∧
      x.marking.point (.inr i) ≠ ⟨x.domain.cylinders j, ∞⟩ := by
  have key {z : OnePoint ℂ} (hz : z ∈ x.domain.marking.specialPoints (x.domain.cylinders j))
      (h : x.marking.point (.inr i) = ⟨x.domain.cylinders j, z⟩) : False := by
    rcases Marking.mem_specialPoints_iff.1 hz with hz | ⟨l, hl⟩
    · exact x.marking.point_notMem_flagPointSet _ (h ▸ hz)
    · rw [← x.marking_point_inl, ← h] at hl
      exact Sum.inl_ne_inr (x.marking.point_injective hl)
  exact ⟨key (x.domain.zero_mem_specialPoints_cylinders j),
    key (x.domain.infty_mem_specialPoints_cylinders j)⟩

/-- **The `i`-th extra mark**, as a point of the punctured domain. -/
def markPoint (i : Fin r) : x.domain.punctured :=
  ⟨Quotient.mk _ (x.marking.point (.inr i)),
    x.domain.mk_mem_punctured_iff.2 (x.marking_point_inr_ne i)⟩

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
  rw [coe_markPoint, ← Set.mem_preimage, preimage_nodeSet]
  exact x.marking.point_notMem_flagPointSet _

/-! ### The domain as a fibre of the universal curve -/

/-- **The domain of a marked trajectory in the universal curve.** The glued curve of the domain,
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

/-- **The graph of a marked trajectory is compact**, for compact `M`: the closure of the points
`(toCurve z, w z)`, for `z` in the punctured domain, is a closed subset of the product of the
universal curve with `M × S¹ × Δⁿ`, which is compact once `M` is. -/
theorem isCompact_graph [CompactSpace M] :
    IsCompact (closure (range fun z : x.domain.punctured ↦ (x.toCurve z, x.map z))) :=
  isClosed_closure.isCompact

/-- **The graph of a marked trajectory**, for compact `M`: the closure in the product of the
universal curve `StableCurve.Moduli (Option (Fin 2 ⊕ Fin r))` with `M × S¹ × Δⁿ` of the points
`(toCurve z, w z)` for `z` in the punctured domain (`coe_graph`). For Hausdorff `M`, it consists
of these points and, over each puncture, of the points of the loop over it (`mem_graph_iff`). -/
def graph [CompactSpace M] : TopologicalSpace.NonemptyCompacts
    (StableCurve.Moduli (Option (Fin 2 ⊕ Fin r)) ×
      (M × AddCircle (1 : ℝ) × orderPolytope (Fin n))) where
  carrier := closure (range fun z : x.domain.punctured ↦ (x.toCurve z, x.map z))
  isCompact' := x.isCompact_graph
  nonempty' := ⟨_, subset_closure (mem_range_self (x.markPoint ⟨0, x.one_le⟩))⟩

/-- The graph of a marked trajectory, as a set, is the closure of the points `(toCurve z, w z)`. -/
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
a marked trajectory exactly when it is `(toCurve z, w z)` for a point `z` of the punctured domain,
or when `c` is `toCurve` of a puncture and `y` lies on the loop over that puncture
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

/-! ### Isomorphisms of marked trajectories -/

/-- An arrow `f : x.toTrajectory ⟶ y.toTrajectory` of trajectories **keeps the extra marks** when
its isomorphism of domains carries the `i`-th extra mark of `x` to the `i`-th extra mark of `y`,
for every `i`. It carries the marks `x⁻` and `x⁺` to themselves already, as an isomorphism of
trajectories. -/
structure KeepsExtraMarks (x y : MarkedTrajectory σ p q r)
    (f : x.toTrajectory ⟶ y.toTrajectory) : Prop where
  /-- The isomorphism of domains carries each extra mark to the extra mark of the same label. -/
  apply_marking_point_inr (i : Fin r) :
    PreTrajectory.Iso.domainIso f (x.marking.point (.inr i)) = y.marking.point (.inr i)

/-- **The subgroupoid of the isomorphisms of marked trajectories**: the subgroupoid of the
groupoid of trajectories, induced on marked trajectories by `toTrajectory`, of the arrows that
keep the extra marks (`KeepsExtraMarks`). It is wide (`isWide_isoSubgroupoid`). -/
def isoSubgroupoid :
    Subgroupoid (InducedCategory (Trajectory σ p q) (toTrajectory (r := r))) where
  arrows x y := {f | KeepsExtraMarks x y f.hom}
  inv {_ _ f} hf := ⟨fun i ↦ by
    rw [Groupoid.inv_eq_inv, InducedCategory.hom_inv, Trajectory.hom_inv_def,
      PreTrajectory.domainIso_inv, ← hf.apply_marking_point_inr, AuxiliaryIso.symm_apply_apply]⟩
  mul {_ _ _ f} hf g hg := ⟨fun i ↦ by
    rw [InducedCategory.comp_hom, Trajectory.hom_comp_def, PreTrajectory.domainIso_comp,
      AuxiliaryIso.trans_apply, hf.apply_marking_point_inr, hg.apply_marking_point_inr]⟩

/-- An arrow of trajectories lies in `isoSubgroupoid` when it keeps the extra marks. -/
@[simp]
theorem mem_isoSubgroupoid_arrows_iff
    {x y : InducedCategory (Trajectory σ p q) (toTrajectory (r := r))} {f : x ⟶ y} :
    f ∈ isoSubgroupoid.arrows x y ↔ KeepsExtraMarks x y f.hom :=
  Iff.rfl

/-- The identities keep the extra marks, so `isoSubgroupoid` is wide. -/
theorem isWide_isoSubgroupoid : (isoSubgroupoid (σ := σ) (p := p) (q := q) (r := r)).IsWide :=
  ⟨fun _ ↦ mem_isoSubgroupoid_arrows_iff.2 ⟨fun _ ↦ by simp⟩⟩

/-- **An isomorphism of marked trajectories** from `x` to `y`: an isomorphism of the underlying
trajectories that keeps the extra marks (`KeepsExtraMarks`), an element of
`isoSubgroupoid.arrows x y`. -/
abbrev Iso (x y : MarkedTrajectory σ p q r) : Type :=
  isoSubgroupoid.arrows x y

/-- **The isomorphism of domains** given by an isomorphism `f` of the marked domains of `x` and `y`
with their extra marks forgotten, where `x` has `r` extra marks and `y` has `s`: `f`, with the
same isomorphism of nodal curves, as an isomorphism of the domains of the trajectories, which
carries `x⁻` and `x⁺` to themselves. Its source and target are those of `f` only up to the
equality `reindex_inl_markedDomain`, so it is built from the same isomorphism of nodal curves. -/
def domainIsoOfReindexIso {s : ℕ} {y : MarkedTrajectory σ p q s}
    (f : (x.markedDomain.reindex .inl).Iso (y.markedDomain.reindex .inl)) :
    x.domain.toTreeCurve.Iso y.domain.toTreeCurve :=
  TreeCurve.Iso.mk' f.toIso fun l ↦ by
    have h := f.apply_point l
    rwa [TreeCurve.marking_reindex, TreeCurve.marking_reindex, marking_markedDomain,
      marking_markedDomain, marking_reindex_inl, marking_reindex_inl, ← AuxiliaryIso.coe_toIso]
      at h

/-- Forgetting the extra marks keeps the isomorphism of nodal curves. -/
@[simp]
theorem toIso_domainIsoOfReindexIso {s : ℕ} {y : MarkedTrajectory σ p q s}
    (f : (x.markedDomain.reindex .inl).Iso (y.markedDomain.reindex .inl)) :
    (x.domainIsoOfReindexIso f).toIso = f.toIso :=
  TreeCurve.Iso.toIso_mk' ..

/-- **Forgetting the extra marks of a composite.** Let `f₁ : D₁ ≅ x.markedDomain` and
`f₂ : D₂ ≅ y.markedDomain`, and let `g` be an isomorphism of `D₁` and `D₂` with the extra marks
forgotten. On glued curves, the isomorphism of domains given by `f₁⁻¹`, `g` and `f₂` sends the
image under `f₁` of a point `z` to the image under `f₂` of the image of `z` under `g`. -/
theorem gluedCurveHomeomorph_domainIsoOfReindexIso_trans {s : ℕ} {y : MarkedTrajectory σ p q s}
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
isomorphism of nodal curves, as an isomorphism of the domains of the trajectories. -/
def domainIsoOfMarkedDomainIso {y : MarkedTrajectory σ p q r}
    (f : x.markedDomain.Iso y.markedDomain) : x.domain.toTreeCurve.Iso y.domain.toTreeCurve :=
  x.domainIsoOfReindexIso (f.reindex .inl)

/-- Forgetting the extra marks keeps the isomorphism of nodal curves. -/
@[simp]
theorem toIso_domainIsoOfMarkedDomainIso {y : MarkedTrajectory σ p q r}
    (f : x.markedDomain.Iso y.markedDomain) : (x.domainIsoOfMarkedDomainIso f).toIso = f.toIso :=
  (x.toIso_domainIsoOfReindexIso _).trans (TreeCurve.Iso.toIso_reindex ..)

/-- Forgetting the extra marks, the isomorphism acts on points as before. -/
@[simp]
theorem coe_domainIsoOfMarkedDomainIso {y : MarkedTrajectory σ p q r}
    (f : x.markedDomain.Iso y.markedDomain) : ⇑(x.domainIsoOfMarkedDomainIso f) = ⇑f := by
  rw [← AuxiliaryIso.coe_toIso, toIso_domainIsoOfMarkedDomainIso, AuxiliaryIso.coe_toIso]

namespace Iso

variable {x} {y z : MarkedTrajectory σ p q r}

/-- An isomorphism of marked trajectories carries the mark of each label to the mark of the same
label. -/
@[simp]
theorem apply_marking_point (e : x.Iso y) (l : Fin 2 ⊕ Fin r) :
    PreTrajectory.Iso.domainIso e.val.hom (x.marking.point l) = y.marking.point l := by
  rcases l with l | i
  · rw [x.marking_point_inl, y.marking_point_inl]
    exact TreeCurve.Iso.apply_point _ l
  · exact (mem_isoSubgroupoid_arrows_iff.1 e.property).apply_marking_point_inr i

/-- **The isomorphism of marked domains** of an isomorphism of marked trajectories: the
isomorphism of domains, which carries every mark of `x` to the mark of the same label of `y`. -/
def markedDomainIso (e : x.Iso y) : x.markedDomain.Iso y.markedDomain :=
  TreeCurve.Iso.mk' (PreTrajectory.Iso.domainIso e.val.hom).toIso fun l ↦ by
    rw [AuxiliaryIso.coe_toIso]
    exact e.apply_marking_point l

/-- The isomorphism of marked domains has the isomorphism of nodal curves of the isomorphism of
domains. -/
@[simp]
theorem toIso_markedDomainIso (e : x.Iso y) :
    e.markedDomainIso.toIso = (PreTrajectory.Iso.domainIso e.val.hom).toIso :=
  TreeCurve.Iso.toIso_mk' ..

/-- **An isomorphism of marked trajectories from one of marked domains.** An isomorphism `f` of
the marked domains such that `w_y ∘ f = w_x` on the punctured domain of `x`, for the maps
`w = PreTrajectory.map`, is an isomorphism of marked trajectories. It carries the extra marks of `x`
to those of `y`, since `f` carries every mark to the mark of the same label. This is the converse
of `markedDomainIso` (`markedDomainIso_ofMarkedDomainIso`). -/
def ofMarkedDomainIso (f : x.markedDomain.Iso y.markedDomain)
    (hf : ∀ z, y.map (TrajectoryDomain.puncturedHomeomorph (x.domainIsoOfMarkedDomainIso f) z) =
      x.map z) : x.Iso y :=
  ⟨InducedCategory.homMk ⟨x.domainIsoOfMarkedDomainIso f, hf⟩,
    mem_isoSubgroupoid_arrows_iff.2 ⟨fun i ↦ by
      rw [InducedCategory.homMk_hom, coe_domainIsoOfMarkedDomainIso]
      exact f.apply_point (.inr i)⟩⟩

/-- The isomorphism of trajectories of `ofMarkedDomainIso f hf` has the isomorphism of domains
that forgets the extra marks of `f`. -/
@[simp]
theorem domainIso_val_hom_ofMarkedDomainIso (f : x.markedDomain.Iso y.markedDomain)
    (hf : ∀ z, y.map (TrajectoryDomain.puncturedHomeomorph (x.domainIsoOfMarkedDomainIso f) z) =
      x.map z) :
    PreTrajectory.Iso.domainIso (ofMarkedDomainIso f hf).val.hom = x.domainIsoOfMarkedDomainIso f :=
  (rfl)

/-- The isomorphism of marked domains of `ofMarkedDomainIso f hf` is `f`. -/
@[simp]
theorem markedDomainIso_ofMarkedDomainIso (f : x.markedDomain.Iso y.markedDomain)
    (hf : ∀ z, y.map (TrajectoryDomain.puncturedHomeomorph (x.domainIsoOfMarkedDomainIso f) z) =
      x.map z) :
    (ofMarkedDomainIso f hf).markedDomainIso = f :=
  AuxiliaryIso.toIso_injective (by
    rw [toIso_markedDomainIso, domainIso_val_hom_ofMarkedDomainIso,
      toIso_domainIsoOfMarkedDomainIso])

/-- **Isomorphisms of marked trajectories are unique.** There is at most one isomorphism between
two marked trajectories, since their isomorphisms of marked domains are isomorphisms of stable
trees of spheres (`StableCurve.TreeCurve.Iso.subsingleton_of_isStable`). -/
instance instSubsingleton : Subsingleton (x.Iso y) where
  allEq e e' := by
    have := TreeCurve.Iso.subsingleton_of_isStable (C' := y.markedDomain) x.isStable_markedDomain
    have h := congrArg AuxiliaryIso.toIso (Subsingleton.elim e.markedDomainIso e'.markedDomainIso)
    rw [toIso_markedDomainIso, toIso_markedDomainIso] at h
    exact Subtype.ext (InducedCategory.hom_ext
      (Trajectory.hom_ext (AuxiliaryIso.toIso_injective h)))

end Iso

section Groupoid

variable {x} {y : MarkedTrajectory σ p q r}

/-- **The groupoid of marked trajectories** of type `(σ, p, q)` with `r` extra marks: its arrows
`x ⟶ y` are the isomorphisms of marked trajectories `MarkedTrajectory.Iso x y`, with the
identities, composites and inverses of the groupoid of trajectories
(`CategoryTheory.InducedWideGroupoid.val_hom_id`,
`CategoryTheory.InducedWideGroupoid.val_hom_comp`,
`CategoryTheory.InducedWideGroupoid.val_hom_inv`).
There is at most one arrow between two marked trajectories (`instSubsingletonHom`). -/
instance : Groupoid.{0} (MarkedTrajectory σ p q r) :=
  InducedWideGroupoid.groupoid isoSubgroupoid isWide_isoSubgroupoid

/-- There is at most one arrow between two marked trajectories. -/
instance instSubsingletonHom : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (x.Iso y))

end Groupoid

/-- **`toCurve` is compatible with isomorphisms of marked domains.** For an isomorphism
`f` from the marked domain of `x` to that of `y`, `toCurve` of `y` at the image of a point `w` of
the glued curve of `x` under `f` is `toCurve` of `x` at `w`. -/
theorem toCurve_gluedCurveHomeomorph_of_iso {x y : MarkedTrajectory σ p q r}
    (f : x.markedDomain.Iso y.markedDomain) (w : GluedCurve x.domain.data) :
    y.toCurve (f.toIso.gluedCurveHomeomorph w) = x.toCurve w := by
  rw [toCurve_def, toCurve_def]
  exact TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph f _ _ w

namespace Iso

variable {x} {y z : MarkedTrajectory σ p q r}

/-- **`toCurve` is compatible with isomorphisms.** For an isomorphism `e : x ⟶ y` of marked
trajectories, `toCurve` of `y` at the image of a point `z` of the glued curve of `x` under the
isomorphism of domains is `toCurve` of `x` at `z`. -/
@[simp]
theorem toCurve_gluedCurveHomeomorph (e : x ⟶ y) (w : GluedCurve x.domain.data) :
    y.toCurve ((PreTrajectory.Iso.domainIso e.val.hom).toIso.gluedCurveHomeomorph w) =
      x.toCurve w := by
  rw [← toIso_markedDomainIso]
  exact toCurve_gluedCurveHomeomorph_of_iso _ w

/-- Isomorphic marked trajectories have marked domains with the same point in the space of
stable curves. -/
theorem toModuli_markedDomain_eq (e : x ⟶ y) :
    x.markedDomain.toModuli x.isStable_markedDomain =
      y.markedDomain.toModuli y.isStable_markedDomain :=
  TreeCurve.toModuli_eq_of_iso _ (markedDomainIso e) _ _

/-- Isomorphic marked trajectories have the same range of `toCurve`, the fibre of the universal
curve over the common point of their marked domains. -/
theorem range_toCurve_eq (e : x ⟶ y) : range x.toCurve = range y.toCurve := by
  rw [range_toCurve, range_toCurve, toModuli_markedDomain_eq e]

end Iso

end MarkedTrajectory

/-! ### The moduli set of marked trajectories -/

/-- **The moduli set of marked Floer trajectories** of type `(σ, p, q)` with `r` extra marks: the
isomorphism classes of marked trajectories, whose underlying trajectories are stable: the quotient
by isomorphism in their groupoid (`CategoryTheory.isIsomorphicSetoid`). It lives in `Type 1`, as
`trajectoryModuli` does. -/
def markedModuli (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))) (r : ℕ) : Type 1 :=
  Quotient (isIsomorphicSetoid (MarkedTrajectory σ p q r))

namespace markedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {r : ℕ}

/-- There are no classes of marked trajectories without extra marks. -/
instance : IsEmpty (markedModuli σ p q 0) :=
  inferInstanceAs (IsEmpty (Quotient _))

/-- The class of a marked trajectory. -/
def mk (x : MarkedTrajectory σ p q r) : markedModuli σ p q r :=
  Quotient.mk _ x

/-- **Equality of classes.** Two marked trajectories have the same class exactly when they are
isomorphic. -/
theorem mk_eq_mk_iff {x y : MarkedTrajectory σ p q r} : mk x = mk y ↔ Nonempty (x ⟶ y) :=
  Quotient.eq.trans Groupoid.isIsomorphic_iff_nonempty_hom

/-- Isomorphic marked trajectories have the same class. -/
theorem mk_eq_mk_of_iso {x y : MarkedTrajectory σ p q r} (e : x ⟶ y) : mk x = mk y :=
  mk_eq_mk_iff.2 ⟨e⟩

/-- **Induction on classes**: a property of all classes holds once it holds for the class of each
marked trajectory. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : markedModuli σ p q r → Prop} (h : ∀ x, motive (mk x))
    (c : markedModuli σ p q r) : motive c :=
  Quotient.ind h c

/-- Every class is the class of a marked trajectory. -/
theorem exists_mk_eq (c : markedModuli σ p q r) : ∃ x, mk x = c :=
  ind (fun x ↦ ⟨x, rfl⟩) c

/-- A class of marked trajectories with `r` extra marks has at least three marks
(`MarkedTrajectory.three_le_card`). -/
theorem three_le_card (c : markedModuli σ p q r) : 3 ≤ Fintype.card (Fin 2 ⊕ Fin r) := by
  induction c with | h x => exact x.three_le_card

/-- **Functions on the moduli set**, from functions on marked trajectories that take the same
value at isomorphic ones. -/
def lift {β : Sort*} (f : MarkedTrajectory σ p q r → β)
    (hf : ∀ x y, (x ⟶ y) → f x = f y) : markedModuli σ p q r → β :=
  Quotient.lift f fun x y ⟨e⟩ ↦ hf x y e.hom

/-- The function `lift f hf` takes the value `f x` at the class of `x`. -/
@[simp]
theorem lift_mk {β : Sort*} (f : MarkedTrajectory σ p q r → β)
    (hf : ∀ x y, (x ⟶ y) → f x = f y) (x : MarkedTrajectory σ p q r) :
    lift f hf (mk x) = f x :=
  (rfl)

end markedModuli

/-! ### The graph of a class and the Gromov topology -/

namespace MarkedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {r : ℕ} {x y : MarkedTrajectory σ p q r}

/-- **Isomorphic marked trajectories have the same graph.** -/
theorem Iso.graph_eq [CompactSpace M] (e : x ⟶ y) : x.graph = y.graph := by
  -- The isomorphism carries the punctured domain of `x` onto that of `y`
  -- (`TrajectoryDomain.puncturedHomeomorph`), compatibly with `toCurve` and with the maps `w`.
  refine TopologicalSpace.NonemptyCompacts.ext ?_
  rw [coe_graph, coe_graph, ← (TrajectoryDomain.puncturedHomeomorph
    (PreTrajectory.Iso.domainIso e.val.hom)).surjective.range_comp]
  refine congrArg (closure ∘ range) (funext fun z ↦ ?_)
  rw [Function.comp_apply, TrajectoryDomain.coe_puncturedHomeomorph_apply,
    toCurve_gluedCurveHomeomorph, PreTrajectory.Iso.map_puncturedHomeomorph]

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

/-- Marked trajectories with the same graph have marked domains with the same point in the space
of stable curves: the projections of their graphs are the fibres of the universal curve over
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

/-- **Marked trajectories with the same graph are isomorphic**, for compact Hausdorff `M`. -/
theorem nonempty_iso_of_graph_eq [CompactSpace M] [T2Space M] (h : x.graph = y.graph) :
    Nonempty (x ⟶ y) := by
  -- The marked domains have the same point in the space of stable curves, so they are
  -- isomorphic, by an isomorphism `f` compatible with `toCurve`. At a point `z` of the punctured
  -- domain of `x`, the point `(toCurve z, w z)` of the graph of `y` lies over the image of `z`,
  -- which is not a puncture, so `mem_graph_iff` gives that `w` of `y` takes the value `w z` there.
  obtain ⟨f⟩ := (TreeCurve.nonempty_iso_iff_toModuli_eq x.isStable_markedDomain
    y.isStable_markedDomain).2 (toModuli_markedDomain_eq_of_graph_eq h)
  refine ⟨Iso.ofMarkedDomainIso f fun z ↦ ?_⟩
  have hc := toCurve_gluedCurveHomeomorph_of_iso f z
  rw [← toIso_domainIsoOfMarkedDomainIso, ← TrajectoryDomain.coe_puncturedHomeomorph_apply] at hc
  have hz : (x.toCurve z, x.map z) ∈ y.graph := h ▸ x.mk_toCurve_map_mem_graph z
  rcases y.mem_graph_iff.1 hz with ⟨z', hz', hw⟩ | ⟨j, hj, -⟩
  · rwa [← Subtype.ext (y.toCurve_injective (hz'.trans hc.symm))]
  · rw [← hc] at hj
    exact (y.domain.puncture_notMem_punctured j (y.toCurve_injective hj ▸
      (TrajectoryDomain.puncturedHomeomorph (x.domainIsoOfMarkedDomainIso f) z).property)).elim

end MarkedTrajectory

namespace markedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {r : ℕ} [CompactSpace M]

/-- **The graph of a class** of marked trajectories, for compact `M`: the graph of any of its
marked trajectories (`graph_mk`), which does not depend on the choice
(`MarkedTrajectory.Iso.graph_eq`). -/
def graph : markedModuli σ p q r → TopologicalSpace.NonemptyCompacts
    (StableCurve.Moduli (Option (Fin 2 ⊕ Fin r)) ×
      (M × AddCircle (1 : ℝ) × orderPolytope (Fin n))) :=
  lift (fun x ↦ x.graph) fun _ _ e ↦ MarkedTrajectory.Iso.graph_eq e

/-- The graph of the class of a marked trajectory is its graph. -/
@[simp]
theorem graph_mk (x : MarkedTrajectory σ p q r) : graph (mk x) = x.graph :=
  lift_mk ..

/-- **A class is determined by its graph**, for compact Hausdorff `M`
(`MarkedTrajectory.nonempty_iso_of_graph_eq`). -/
theorem graph_injective [T2Space M] : Function.Injective (graph : markedModuli σ p q r → _) := by
  intro c c' h
  induction c with | h x => ?_
  induction c' with | h y => ?_
  rw [graph_mk, graph_mk] at h
  exact mk_eq_mk_iff.2 (MarkedTrajectory.nonempty_iso_of_graph_eq h)

/-- **The Gromov topology on marked trajectories**, for compact `M`: the topology induced by the
graphs from the Vietoris topology on the nonempty compact subsets of the product of the universal
curve with `M × S¹ × Δⁿ`. It is defined without a metric; for any metrics on the two factors, it
is the topology of the Hausdorff distance of graphs (`nhds_eq_hausdorff`). -/
instance : TopologicalSpace (markedModuli σ p q r) :=
  .induced graph inferInstance

/-- The topology on the moduli space is induced by `graph`. -/
theorem isInducing_graph : Topology.IsInducing (graph : markedModuli σ p q r → _) :=
  ⟨rfl⟩

/-- The graph of a class depends continuously on it. -/
@[fun_prop]
theorem continuous_graph : Continuous (graph : markedModuli σ p q r → _) :=
  isInducing_graph.continuous

/-- For compact Hausdorff `M`, the graph is a topological embedding of the moduli space of marked
trajectories into the nonempty compact subsets of the product of the universal curve with
`M × S¹ × Δⁿ`. -/
theorem isEmbedding_graph [T2Space M] : Topology.IsEmbedding (graph : markedModuli σ p q r → _) :=
  ⟨isInducing_graph, graph_injective⟩

/-- For compact Hausdorff `M`, the moduli space of marked trajectories is Hausdorff. -/
instance [T2Space M] : T2Space (markedModuli σ p q r) :=
  isEmbedding_graph.t2Space

/-- For compact `M`, the moduli space of marked trajectories is second countable. The compact
manifold `M`, the universal curve, the circle and the simplex are second countable, hence so is
the space of nonempty compact subsets of their product in the Vietoris topology (Mathlib's
`TopologicalSpace.NonemptyCompacts` instance), and the topology is induced by `graph`. -/
instance instSecondCountableTopology : SecondCountableTopology (markedModuli σ p q r) :=
  haveI := I.secondCountableTopology_of_sigmaCompact M
  isInducing_graph.secondCountableTopology

/-- **The Gromov topology does not depend on the metrics.** For any pseudo-emetrics on the
universal curve `StableCurve.Moduli (Option (Fin 2 ⊕ Fin r))` and on `M × S¹ × Δⁿ` that induce
their topologies, the neighbourhoods of a class of marked trajectories are those of the Hausdorff
edistance of graphs, for the max-edistance on the product: the preimages under `graph` of the
neighbourhoods of its graph for `PseudoEMetricSpace.hausdorff`. -/
theorem nhds_eq_hausdorff (d₁ : PseudoEMetricSpace (StableCurve.Moduli (Option (Fin 2 ⊕ Fin r))))
    (h₁ : d₁.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (StableCurve.Moduli (Option (Fin 2 ⊕ Fin r)))))
    (d₂ : PseudoEMetricSpace (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)))
    (h₂ : d₂.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (M × AddCircle (1 : ℝ) × orderPolytope (Fin n))))
    (c : markedModuli σ p q r) :
    𝓝 c = comap (fun c' ↦ (graph c' : Set (StableCurve.Moduli (Option (Fin 2 ⊕ Fin r)) ×
      (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)))))
      (@nhds _ (@PseudoEMetricSpace.hausdorff _
        (@Prod.pseudoEMetricSpaceMax _ _ d₁ d₂)).toUniformSpace.toTopologicalSpace (graph c)) := by
  have h : (@Prod.pseudoEMetricSpaceMax _ _ d₁ d₂).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceProd :=
    -- The topology of the max-edistance is the product of the topologies of the factors.
    congrArg₂ (@instTopologicalSpaceProd _ _) h₁ h₂
  rw [isInducing_graph.nhds_eq_comap,
    TopologicalSpace.NonemptyCompacts.nhds_eq_comap_hausdorff _ h, comap_comap]
  -- `comap_comap` gives the comap along a composite, which is the map of the statement, and the
  -- uniform structure of `PseudoEMetricSpace.hausdorff` is `UniformSpace.hausdorff` by definition.
  rfl

end markedModuli

/-! ### Forgetting the marks and the Gromov topology on trajectories -/

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}

/-- **Forgetting the marks**: the map from the moduli set of marked trajectories with `r` extra
marks to the moduli space of trajectories that sends the class of a marked trajectory to the
class of its trajectory, which is stable. It is well defined since an isomorphism of marked
trajectories is an isomorphism of their trajectories. -/
def forgetMarks (r : ℕ) : markedModuli σ p q r → trajectoryModuli σ p q :=
  markedModuli.lift (fun x ↦ trajectoryModuli.mk x.toTrajectory x.isStable)
    fun _ _ e ↦ trajectoryModuli.mk_eq_mk_of_iso _ _ e.val.hom

/-- Forgetting the marks of the class of a marked trajectory gives the class of its
trajectory. -/
@[simp]
theorem forgetMarks_mk {r : ℕ} (x : MarkedTrajectory σ p q r) :
    forgetMarks r (markedModuli.mk x) = trajectoryModuli.mk x.toTrajectory x.isStable :=
  markedModuli.lift_mk ..

variable [CompactSpace M]

/-- **The Gromov topology on the moduli space of Floer trajectories**, for compact `M`: the
finest topology for which forgetting the marks is continuous on the moduli space of marked
trajectories with `r` extra marks, for every `r`. A set is open exactly when its preimage in
each of these spaces is open (`isOpen_trajectoryModuli_iff`). The space with `r = 0` is empty,
since a marked trajectory has at least one extra mark (`MarkedTrajectory.one_le`), so only
`1 ≤ r` counts.

Milestone: *Gromov topology on the space of Floer trajectories* (`96N76`, `4YYDM@2`), the
topology on the moduli space of trajectories. -/
instance trajectoryModuli.instTopologicalSpace : TopologicalSpace (trajectoryModuli σ p q) :=
  ⨆ r, .coinduced (forgetMarks r) inferInstance

theorem trajectoryModuli.topologicalSpace_def :
    (trajectoryModuli.instTopologicalSpace : TopologicalSpace (trajectoryModuli σ p q)) =
      ⨆ r, .coinduced (forgetMarks r) inferInstance :=
  (rfl)

/-- **Open sets of the Gromov topology.** A set of classes of trajectories is open exactly when,
for every `r`, its preimage under forgetting the marks is open in the moduli space of marked
trajectories with `r` extra marks. -/
theorem isOpen_trajectoryModuli_iff {s : Set (trajectoryModuli σ p q)} :
    IsOpen s ↔ ∀ r, IsOpen (forgetMarks r ⁻¹' s) := by
  rw [trajectoryModuli.topologicalSpace_def, isOpen_iSup_iff]
  exact forall_congr' fun _ ↦ isOpen_coinduced

/-- **Continuous maps out of the Gromov topology.** A map out of the moduli space of
trajectories is continuous exactly when, for every `r`, its composite with forgetting the marks
is continuous on the moduli space of marked trajectories with `r` extra marks. -/
theorem continuous_trajectoryModuli_iff {Y : Type*} [TopologicalSpace Y]
    {g : trajectoryModuli σ p q → Y} : Continuous g ↔ ∀ r, Continuous (g ∘ forgetMarks r) := by
  rw [trajectoryModuli.topologicalSpace_def, continuous_iSup_dom]
  exact forall_congr' fun _ ↦ continuous_coinduced_dom

/-- Forgetting the marks is continuous for the Gromov topologies. -/
@[fun_prop]
theorem continuous_forgetMarks (r : ℕ) :
    Continuous (forgetMarks r : markedModuli σ p q r → trajectoryModuli σ p q) :=
  continuous_trajectoryModuli_iff.1 continuous_id r

end SymplecticGeometry.Floer

end
