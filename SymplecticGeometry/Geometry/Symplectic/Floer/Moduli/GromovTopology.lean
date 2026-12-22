/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.UniversalCurve
public import SymplecticGeometry.CategoryTheory.Groupoid.InducedWide
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Marked
public import SymplecticGeometry.Topology.Sets.VietorisTopology
import SymplecticGeometry.CategoryTheory.InducedCategory
import SymplecticGeometry.Geometry.Manifold.IsManifold.SecondCountable

/-!
# Marked Floer trajectories and the Gromov topology

The Gromov topology on the moduli space of Floer trajectories is defined through trajectories
with extra marked points: once the domain carries enough marks to be a stable curve, it is a
fibre of the universal curve over the space of stable genus-zero curves, and trajectories can be
compared through their graphs in the product of the universal curve with the target. This file
introduces these marked trajectories, their graphs, their moduli space and its topology, and
through them the Gromov topology on the moduli space of trajectories.

A marked trajectory `SymplecticGeometry.Floer.MarkedTrajectory σ p q r` is a stable Floer
trajectory whose pre-trajectory is marked (`SymplecticGeometry.Floer.MarkedPreTrajectory`): it
carries `r` further marks on its domain, pairwise distinct, distinct from the marks `x⁻` and `x⁺`
and away from the nodes, such that the domain with all `2 + r` marks is a stable tree of spheres.
The marks are labelled by `Fin 2 ⊕ Fin r`: the label `inl l` is the mark `l` of the trajectory
(`x⁻` for `0`, `x⁺` for `1`), and the label `inr i` the `i`-th extra mark. Stability forces
`1 ≤ r` (`MarkedPreTrajectory.one_le`): there are no marked trajectories, and no classes of them,
without extra marks (the `IsEmpty` instance on `MarkedTrajectory σ p q 0`, which
`CategoryTheory.Groupoid.IsoClasses` passes on to `markedModuli σ p q 0`).

The marked domain, the map `toCurve` from the glued curve of the domain onto a fibre of the
universal curve, and the graph `MarkedPreTrajectory.graph` in the product of the universal curve
with the target, for compact `M`, are those of the marked pre-trajectory, in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Marked`: they do not use the Floer
equations.

Isomorphic marked trajectories have the same graph, so the graph is a function on classes,
`markedModuli.graph`, and a class is determined by its graph (`markedModuli.graph_injective`):
two marked trajectories with the same graph have isomorphic marked domains, by an isomorphism
that intertwines their maps `w` (`MarkedPreTrajectory.exists_markedDomainIso_of_graph_eq`), which
is therefore an isomorphism of marked trajectories. The topology on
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
* `SymplecticGeometry.Floer.MarkedTrajectory.Iso`: the isomorphisms of marked trajectories,
  isomorphisms of trajectories that carry each extra mark to the extra mark of the same label,
  with the isomorphism of marked domains `Iso.markedDomainIso`, and conversely the isomorphism
  `Iso.ofMarkedDomainIso` of an isomorphism of marked domains that intertwines the maps `w`.
  They are the arrows of a groupoid structure on marked trajectories, as for
  `SymplecticGeometry.Floer.Trajectory`.
* `SymplecticGeometry.Floer.markedModuli`: the isomorphism classes of marked trajectories, an
  abbreviation for `CategoryTheory.Groupoid.IsoClasses`, whose API (`mk`, `ind`, `lift`,
  `mk_eq_mk_iff`) it uses.
* `SymplecticGeometry.Floer.markedModuli.graph`: the graph of a class, for compact `M`, and the
  instance `TopologicalSpace (markedModuli σ p q r)` that it induces.
* `SymplecticGeometry.Floer.forgetMarks`: the map from classes of marked trajectories to classes
  of trajectories that forgets the extra marks, and the instance
  `TopologicalSpace (trajectoryModuli σ p q)`, the Gromov topology, for compact `M`.

## Main results

* `SymplecticGeometry.Floer.MarkedTrajectory.Iso.toCurve_gluedCurveHomeomorph`: `toCurve` is
  compatible with isomorphisms, from
  `StableCurve.TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph`.
* `SymplecticGeometry.Floer.MarkedTrajectory.Iso.instSubsingleton`: there is at most one
  isomorphism between two marked trajectories, since a stable tree of spheres has no
  automorphism but the identity (`StableCurve.TreeCurve.Iso.subsingleton_of_isStable`); hence
  also `MarkedTrajectory.instSubsingletonHom` for the arrows of the groupoid.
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
trajectory whose pre-trajectory is marked (`MarkedPreTrajectory`), that is, carries marks on its
domain labelled by `Fin 2 ⊕ Fin r`, such that

* the mark of `inl l` is the mark `l` of the domain (`x⁻` for `l = 0`, `x⁺` for `l = 1`);
* the domain with all these marks is a stable tree of spheres.

Being a `Marking`, the marks are pairwise distinct and none of them is a node point; the extra
marks `inr i` therefore lie in the punctured domain (`MarkedPreTrajectory.markPoint`). -/
structure MarkedTrajectory (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))) (r : ℕ) : Type 1
    extends Trajectory σ p q, MarkedPreTrajectory σ p q r where
  /-- The trajectory is stable. -/
  isStable : toTrajectory.IsStable

namespace MarkedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {r : ℕ} (x : MarkedTrajectory σ p q r)

/-- **Extensionality of marked trajectories.** Two marked trajectories with the same trajectory
and the same marks are equal. The marks lie on the domains of the trajectories, so their equality
is heterogeneous. -/
theorem ext {x y : MarkedTrajectory σ p q r} (h : x.toTrajectory = y.toTrajectory)
    (hm : HEq x.marking y.marking) : x = y := by
  obtain ⟨x, P, _, _, _⟩ := x
  obtain ⟨y, Q, _, _, _⟩ := y
  cases h
  cases hm
  rfl

/-- There are no marked trajectories without extra marks (`MarkedPreTrajectory.one_le`). -/
instance : IsEmpty (MarkedTrajectory σ p q 0) :=
  ⟨fun x ↦ isEmptyElim x.toMarkedPreTrajectory⟩

/-! ### Isomorphisms of marked trajectories -/

/-- An arrow `f : x.toTrajectory ⟶ y.toTrajectory` of trajectories **keeps the extra marks** when
its isomorphism of domains carries the `i`-th extra mark of `x` to the `i`-th extra mark of `y`,
for every `i`. It carries the marks `x⁻` and `x⁺` to themselves already, as an isomorphism of
trajectories. -/
structure KeepsExtraMarks (x y : MarkedTrajectory σ p q r)
    (f : x.toTrajectory ⟶ y.toTrajectory) : Prop where
  /-- The isomorphism of domains carries each extra mark to the extra mark of the same label. -/
  apply_marking_point_inr (i : Fin r) :
    PreTrajectory.Iso.domainIso f.hom (x.marking.point (.inr i)) = y.marking.point (.inr i)

/-- **The subgroupoid of the isomorphisms of marked trajectories**: the subgroupoid of the
groupoid of trajectories, induced on marked trajectories by `toTrajectory`, of the arrows that
keep the extra marks (`KeepsExtraMarks`). It is wide (`isWide_isoSubgroupoid`). -/
def isoSubgroupoid :
    Subgroupoid (InducedCategory (Trajectory σ p q) (toTrajectory (r := r))) where
  arrows x y := {f | KeepsExtraMarks x y f.hom}
  inv {_ _ f} hf := ⟨fun i ↦ by
    rw [Groupoid.inv_eq_inv, InducedCategory.hom_inv, InducedCategory.hom_inv,
      PreTrajectory.domainIso_inv, ← hf.apply_marking_point_inr, AuxiliaryIso.symm_apply_apply]⟩
  mul {_ _ _ f} hf g hg := ⟨fun i ↦ by
    rw [InducedCategory.comp_hom, InducedCategory.comp_hom, PreTrajectory.domainIso_comp,
      AuxiliaryIso.trans_apply, hf.apply_marking_point_inr, hg.apply_marking_point_inr]⟩

/-- An arrow of trajectories lies in `isoSubgroupoid` when it keeps the extra marks. -/
@[simp]
theorem mem_isoSubgroupoid_arrows_iff
    {x y : InducedCategory (Trajectory σ p q) (toTrajectory (r := r))} {f : x ⟶ y} :
    f ∈ isoSubgroupoid.arrows x y ↔ KeepsExtraMarks x y f.hom :=
  Iff.rfl

/-- The identities keep the extra marks, so `isoSubgroupoid` is wide. -/
theorem isWide_isoSubgroupoid : (isoSubgroupoid (σ := σ) (p := p) (q := q) (r := r)).IsWide :=
  ⟨fun _ ↦ mem_isoSubgroupoid_arrows_iff.2 ⟨fun _ ↦ by
    simp⟩⟩

/-- **An isomorphism of marked trajectories** from `x` to `y`: an isomorphism of the underlying
trajectories that keeps the extra marks (`KeepsExtraMarks`), an element of
`isoSubgroupoid.arrows x y`. -/
abbrev Iso (x y : MarkedTrajectory σ p q r) : Type :=
  isoSubgroupoid.arrows x y

namespace Iso

variable {x} {y z : MarkedTrajectory σ p q r}

/-- An isomorphism of marked trajectories carries the mark of each label to the mark of the same
label. -/
@[simp]
theorem apply_marking_point (e : x.Iso y) (l : Fin 2 ⊕ Fin r) :
    PreTrajectory.Iso.domainIso e.val.hom.hom (x.marking.point l) = y.marking.point l := by
  rcases l with l | i
  · rw [x.marking_point_inl, y.marking_point_inl]
    exact TreeCurve.Iso.apply_point _ l
  · exact (mem_isoSubgroupoid_arrows_iff.1 e.property).apply_marking_point_inr i

/-- **The isomorphism of marked domains** of an isomorphism of marked trajectories: the
isomorphism of domains, which carries every mark of `x` to the mark of the same label of `y`. -/
def markedDomainIso (e : x.Iso y) : x.markedDomain.Iso y.markedDomain :=
  TreeCurve.Iso.mk' (PreTrajectory.Iso.domainIso e.val.hom.hom).toIso fun l ↦ by
    rw [AuxiliaryIso.coe_toIso]
    exact e.apply_marking_point l

/-- The isomorphism of marked domains has the isomorphism of nodal curves of the isomorphism of
domains. -/
@[simp]
theorem toIso_markedDomainIso (e : x.Iso y) :
    e.markedDomainIso.toIso = (PreTrajectory.Iso.domainIso e.val.hom.hom).toIso :=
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
      rw [InducedCategory.homMk_hom, MarkedPreTrajectory.coe_domainIsoOfMarkedDomainIso]
      exact f.apply_point (.inr i)⟩⟩

/-- The isomorphism of trajectories of `ofMarkedDomainIso f hf` has the isomorphism of domains
that forgets the extra marks of `f`. -/
@[simp]
theorem domainIso_val_hom_hom_ofMarkedDomainIso (f : x.markedDomain.Iso y.markedDomain)
    (hf : ∀ z, y.map (TrajectoryDomain.puncturedHomeomorph (x.domainIsoOfMarkedDomainIso f) z) =
      x.map z) :
    PreTrajectory.Iso.domainIso (ofMarkedDomainIso f hf).val.hom.hom =
      x.domainIsoOfMarkedDomainIso f :=
  (rfl)

/-- The isomorphism of marked domains of `ofMarkedDomainIso f hf` is `f`. -/
@[simp]
theorem markedDomainIso_ofMarkedDomainIso (f : x.markedDomain.Iso y.markedDomain)
    (hf : ∀ z, y.map (TrajectoryDomain.puncturedHomeomorph (x.domainIsoOfMarkedDomainIso f) z) =
      x.map z) :
    (ofMarkedDomainIso f hf).markedDomainIso = f :=
  AuxiliaryIso.toIso_injective (by
    rw [toIso_markedDomainIso, domainIso_val_hom_hom_ofMarkedDomainIso,
      MarkedPreTrajectory.toIso_domainIsoOfMarkedDomainIso])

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
namespace Iso

variable {x} {y z : MarkedTrajectory σ p q r}

/-- **`toCurve` is compatible with isomorphisms.** For an isomorphism `e : x ⟶ y` of marked
trajectories, `toCurve` of `y` at the image of a point `z` of the glued curve of `x` under the
isomorphism of domains is `toCurve` of `x` at `z`. -/
@[simp]
theorem toCurve_gluedCurveHomeomorph (e : x ⟶ y) (w : GluedCurve x.domain.data) :
    y.toCurve ((PreTrajectory.Iso.domainIso e.val.hom.hom).toIso.gluedCurveHomeomorph w) =
      x.toCurve w := by
  rw [← toIso_markedDomainIso]
  exact MarkedPreTrajectory.toCurve_gluedCurveHomeomorph_of_iso (x := x.toMarkedPreTrajectory)
    (y := y.toMarkedPreTrajectory) _ w

/-- Isomorphic marked trajectories have marked domains with the same point in the space of
stable curves. -/
theorem toModuli_markedDomain_eq (e : x ⟶ y) :
    x.markedDomain.toModuli x.isStable_markedDomain =
      y.markedDomain.toModuli y.isStable_markedDomain :=
  TreeCurve.toModuli_eq_of_iso _ (markedDomainIso e) _ _

/-- Isomorphic marked trajectories have the same range of `toCurve`, the fibre of the universal
curve over the common point of their marked domains. -/
theorem range_toCurve_eq (e : x ⟶ y) : range x.toCurve = range y.toCurve := by
  rw [MarkedPreTrajectory.range_toCurve, MarkedPreTrajectory.range_toCurve,
    toModuli_markedDomain_eq e]

end Iso

end MarkedTrajectory

/-! ### The moduli set of marked trajectories -/

/-- **The moduli set of marked Floer trajectories** of type `(σ, p, q)` with `r` extra marks: the
isomorphism classes of marked trajectories, whose underlying trajectories are stable: the quotient
by isomorphism in their groupoid (`CategoryTheory.Groupoid.IsoClasses`), with the API of that
construction. It lives in `Type 1`, as `trajectoryModuli` does. -/
abbrev markedModuli (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))) (r : ℕ) : Type 1 :=
  Groupoid.IsoClasses (MarkedTrajectory σ p q r)

namespace markedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {r : ℕ}

/-- A class of marked trajectories with `r` extra marks has at least three marks
(`MarkedPreTrajectory.three_le_card`). -/
theorem three_le_card (c : markedModuli σ p q r) : 3 ≤ Fintype.card (Fin 2 ⊕ Fin r) := by
  induction c using Groupoid.IsoClasses.ind with | h x => exact x.three_le_card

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
  rw [MarkedPreTrajectory.coe_graph, MarkedPreTrajectory.coe_graph,
    ← (TrajectoryDomain.puncturedHomeomorph
      (PreTrajectory.Iso.domainIso e.val.hom.hom)).surjective.range_comp]
  refine congrArg (closure ∘ range) (funext fun z ↦ ?_)
  rw [Function.comp_apply, TrajectoryDomain.coe_puncturedHomeomorph_apply,
    toCurve_gluedCurveHomeomorph, PreTrajectory.Iso.map_puncturedHomeomorph]

/-- **Marked trajectories with the same graph are isomorphic**, for compact Hausdorff `M`: the
isomorphism of marked domains of `MarkedPreTrajectory.exists_markedDomainIso_of_graph_eq`
intertwines the maps `w`, so it is an isomorphism of marked trajectories. -/
theorem nonempty_iso_of_graph_eq [CompactSpace M] [T2Space M] (h : x.graph = y.graph) :
    Nonempty (x ⟶ y) :=
  let ⟨f, hf⟩ := MarkedPreTrajectory.exists_markedDomainIso_of_graph_eq h
  ⟨Iso.ofMarkedDomainIso f hf⟩

end MarkedTrajectory

namespace markedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {r : ℕ} [CompactSpace M]

open Groupoid.IsoClasses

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
  induction c using ind with | h x => ?_
  induction c' using ind with | h y => ?_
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
  Groupoid.IsoClasses.lift (fun x ↦ ObjectProperty.IsoClasses.mk x.toTrajectory x.isStable)
    fun _ _ e ↦ ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ e.val.hom

/-- Forgetting the marks of the class of a marked trajectory gives the class of its
trajectory. -/
@[simp]
theorem forgetMarks_mk {r : ℕ} (x : MarkedTrajectory σ p q r) :
    forgetMarks r (Groupoid.IsoClasses.mk x) =
      ObjectProperty.IsoClasses.mk x.toTrajectory x.isStable :=
  Groupoid.IsoClasses.lift_mk ..

variable [CompactSpace M]

/-- **The Gromov topology on the moduli space of Floer trajectories**, for compact `M`: the
finest topology for which forgetting the marks is continuous on the moduli space of marked
trajectories with `r` extra marks, for every `r`. A set is open exactly when its preimage in
each of these spaces is open (`isOpen_trajectoryModuli_iff`). The space with `r = 0` is empty,
since a marked trajectory has at least one extra mark (`MarkedPreTrajectory.one_le`), so only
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
