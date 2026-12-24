/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sets.VietorisTopology
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Action
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Marked
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.RepresentationTheory.Pi.External
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.CategoryTheory.InducedCategory
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.SegmentSymmetry
import SymplecticGeometry.Topology.Constructions.ISupCoinduced
import SymplecticGeometry.Topology.Sets.VietorisTopology

/-!
# Marked thickened Floer trajectories and the Gromov topology

The Gromov topology on a thickened space `Floer.thickenedModuli σ p q β h 𝔰 A` is defined, as on
the moduli space of trajectories, through trajectories with extra marks whose domains are stable
curves. This file introduces these marked thickened trajectories, their isomorphisms and their
isomorphism classes, their graphs, and the topologies that these graphs define.

A marked thickened trajectory `SymplecticGeometry.Floer.MarkedThickenedTrajectory σ p q β h 𝔰 A r'`
is a stable thickened trajectory (`Floer.ThickenedTrajectory`) together with a marking `marks`
of its whole domain by `Fin 2 ⊕ Fin r'`, whose labels `inl` are the marks `x⁻` and `x⁺` and which
makes the domain a stable tree of spheres: through it the thickened trajectory is a marked
pre-trajectory (`MarkedThickenedTrajectory.toMarkedPreTrajectory`), with the marked domain,
`toCurve` and the graph of `Floer.MarkedPreTrajectory`. Each extra mark of each datum is one of
these extra marks: the map `pos` sends the label `k` of the datum `α` to the label of the extra
mark of the domain at the image of `(marking α).point (.inr k)` under the inclusion of the
segment of `α` (`TrajectoryDomain.segmentIncl`). The extra marks of two data may coincide, so
`pos` need not be injective; it is determined by the rest (`MarkedThickenedTrajectory.ext`).

An isomorphism of marked thickened trajectories is an isomorphism of the thickened trajectories
that carries each extra mark of the domain to the extra mark of the same label. Since the marked
domain is a stable tree of spheres, there is at most one
(`MarkedThickenedTrajectory.Iso.instSubsingleton`), and the classes
`Floer.markedThickenedModuli σ p q β h 𝔰 A r'` map to the thickened space by forgetting the marks
(`Floer.thickenedModuli.forgetMarks`).

The graph of a marked thickened trajectory, `MarkedThickenedTrajectory.graph`, is the graph of its
marked pre-trajectory times the point `e` of the obstruction spaces of the data, a nonempty
compact subset of the product of the universal curve, `M × S¹ × Δⁿ` and these spaces. It does not
see the labels `pos`, so a class of marked thickened trajectories is sent to the pair of its labels
`pos` and its graph (`markedThickenedModuli.graph`): isomorphic marked thickened trajectories have
the same graph and the same labels (`MarkedThickenedTrajectory.Iso.graph_eq`,
`MarkedThickenedTrajectory.Iso.pos_eq`). A class has at least three marks
(`markedThickenedModuli.three_le_card`). The topology on `Floer.markedThickenedModuli` is induced
by the pair from the product of the discrete topology on the labels, a finite set, and the
Vietoris topology on nonempty compact sets, so the labels `pos` of a class are locally constant
(`markedThickenedModuli.isLocallyConstant_graph_fst`). The pair determines the class
(`markedThickenedModuli.graph_injective`): marked thickened trajectories with the same labels and
the same graph have isomorphic marked domains, by an isomorphism that intertwines their maps `w`
(`MarkedPreTrajectory.exists_markedDomainIso_of_graph_eq`), and with the same labels `pos` such
an isomorphism keeps the segments of the data and their extra marks, so it is an isomorphism of
marked thickened trajectories (`MarkedThickenedTrajectory.Iso.ofMarkedDomainIso`). So the space of
classes is Hausdorff. The Gromov topology on `Floer.thickenedModuli` is the
finest topology that makes all the maps `thickenedModuli.forgetMarks r'` continuous, the supremum
over `r'` of the topologies that they coinduce.

A family `γ` of permutations of the extra marks of the data acts on marked thickened trajectories:
on the thickened trajectory as `ThickenedTrajectory.smul` does, keeping the marked domain, and on
the labels by `(γ • x).pos ⟨α, k⟩ = x.pos ⟨α, (γ α)⁻¹ k⟩`. Arrows go to arrows, so this descends
to the classes, and on the pair of a class it composes the labels with this relabelling and moves
the compact set by the representation `ρ (γ α)` on the obstruction space of each datum `α`
(`markedThickenedModuli.graph_smul`); so it is an action by homeomorphisms. On the obstruction
spaces this is the continuous linear equivalence that Tau Ceti's
`Representation.toContinuousLinearEquiv` gives for the external product
`Representation.externalPi` of the representations. These statements and the proof of the
instance `ContinuousConstSMul` follow `SymplecticGeometry.StableMap.graph_smul` and
`SymplecticGeometry.StableMap.thickened.instContinuousConstSMul`.

The construction follows that of `Floer.MarkedTrajectory`, `Floer.MarkedTrajectory.Iso`,
`Floer.MarkedTrajectory.Iso.instSubsingleton`, `Floer.markedModuli`,
`Floer.markedModuli.three_le_card` and `Floer.forgetMarks` in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.GromovTopology`, with the groupoid of
thickened trajectories in place of that of trajectories. The graphs and the topologies follow
`Floer.markedModuli.graph`, `Floer.markedModuli.graph_mk`, `Floer.markedModuli.isInducing_graph`,
`Floer.markedModuli.continuous_graph`, `Floer.trajectoryModuli.instTopologicalSpace`,
`Floer.isOpen_trajectoryModuli_iff`, `Floer.continuous_trajectoryModuli_iff` and
`Floer.continuous_forgetMarks` in the same file, with the labels `pos` added to the graph of a
class. The proof that the pair determines the class follows
`Floer.MarkedTrajectory.Iso.ofMarkedDomainIso`, `Floer.MarkedTrajectory.nonempty_iso_of_graph_eq`,
`Floer.markedModuli.graph_injective`, `Floer.markedModuli.isEmbedding_graph` and the instance
`T2Space (Floer.markedModuli σ p.solution q.solution β r)` of that file.
`MarkedThickenedTrajectory.tendsto_graph_of_tendsto_mk` is
`Floer.MarkedTrajectory.tendsto_graph_of_tendsto_mk` of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.GraphLimit` for marked thickened
trajectories.

## Main definitions

* `SymplecticGeometry.Floer.MarkedThickenedTrajectory`: the marked thickened trajectories with
  `r'` extra marks, and `MarkedThickenedTrajectory.toMarkedPreTrajectory`, the marked
  pre-trajectory that they are.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.Iso`: their isomorphisms, the arrows of a
  groupoid: the isomorphisms of thickened trajectories whose isomorphisms of pre-trajectories keep
  the extra marks (`MarkedPreTrajectory.KeepsExtraMarks`).
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.Iso.ofMarkedDomainIso`: the isomorphism of
  marked thickened trajectories with the same labels `pos` and the same vectors `e` given by an
  isomorphism of their marked domains that intertwines their maps `w`. It is built by
  `MarkedThickenedTrajectory.toThickenedTrajectoryHom`: the arrow of thickened trajectories, for
  any numbers of extra marks, of an arrow of pre-trajectories that keeps the extra marks of the
  data.
* `SymplecticGeometry.Floer.markedThickenedModuli`: their isomorphism classes, an abbreviation
  for `CategoryTheory.Groupoid.IsoClasses`.
* `SymplecticGeometry.Floer.thickenedModuli.forgetMarks`: the map from these classes to the
  thickened space that forgets the marks.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.graph`: the graph of a marked thickened
  trajectory, and `SymplecticGeometry.Floer.markedThickenedModuli.graph`, the pair of the labels
  `pos` and the graph of a class, which induces the instance
  `TopologicalSpace (markedThickenedModuli σ p q β h 𝔰 A r')`.
* `SymplecticGeometry.Floer.markedThickenedModuli.obsVector`: the vectors of the obstruction
  spaces of a class, the last component of every point of its graph, which depend continuously
  on the class (`markedThickenedModuli.continuous_obsVector`).
* `SymplecticGeometry.Floer.thickenedModuli.instTopologicalSpace`: the Gromov topology on the
  thickened space.
* The actions of `(α : A) → Equiv.Perm (Fin α.val.2.r)` on marked thickened trajectories and on
  their classes, `SymplecticGeometry.Floer.markedThickenedModuli.smul_mk`.

## Main results

* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.Iso.instSubsingleton`: there is at most one
  isomorphism between two marked thickened trajectories
  (`StableCurve.TreeCurve.Iso.subsingleton_of_isStable`).
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.start_le_and_lt_stop_iff`: the cylinders
  of the segment of a datum are those to which one of its extra marks is attached. Since the
  marked segment is stable (`ThickenedTrajectory.isStable_markedSegment`), each of its cylinders
  carries a special point other than `0` and `∞`, the projection of a mark
  (`StableCurve.TreeCurve.exists_pointToward_eq`); the two marks of the segment project to
  `0` and `∞` (`TrajectoryDomain.pointToward_cylinders_zero`,
  `TrajectoryDomain.pointToward_cylinders_one`), and the components attached to other cylinders
  to `0` or `∞` (`TrajectoryDomain.flagPointToward_cylinders_of_attachedIndex_lt`,
  `TrajectoryDomain.flagPointToward_cylinders_of_lt_attachedIndex`).
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.Iso.graph_eq` and
  `SymplecticGeometry.Floer.MarkedThickenedTrajectory.Iso.pos_eq`: isomorphic marked thickened
  trajectories have the same graph and the same labels `pos`.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.nonempty_iso_of_pos_eq_of_graph_eq` and
  `SymplecticGeometry.Floer.markedThickenedModuli.graph_injective`: for compact Hausdorff `M`,
  marked thickened trajectories with the same labels `pos` and the same graph are isomorphic, so a
  class is determined by its pair; the pair is an embedding
  (`markedThickenedModuli.isEmbedding_graph`) and the space of classes is Hausdorff.
* `SymplecticGeometry.Floer.markedThickenedModuli.isLocallyConstant_graph_fst`: the labels `pos`
  of a class are locally constant.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.graph_map_fst_snd_fst`: dropping the factor
  of the obstruction spaces from the graph of a marked thickened trajectory gives the graph of its
  marked pre-trajectory.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.tendsto_graph_of_tendsto_mk` and
  `MarkedThickenedTrajectory.tendsto_graph_toMarkedPreTrajectory_of_tendsto_mk`: converging
  classes have converging graphs, and converging graphs of marked pre-trajectories.
* `SymplecticGeometry.Floer.isOpen_thickenedModuli_iff`,
  `SymplecticGeometry.Floer.continuous_thickenedModuli_iff` and
  `SymplecticGeometry.Floer.thickenedModuli.continuous_forgetMarks`: a set of classes of thickened
  trajectories is open exactly when its preimage under every `forgetMarks r'` is, a map out of
  them is continuous exactly when its composite with every `forgetMarks r'` is, and these maps
  are continuous.
* `SymplecticGeometry.Floer.isClosed_thickenedModuli_iff` and
  `SymplecticGeometry.Floer.continuous_thickenedModuli_subtype_iff`: the same for closed sets,
  and, on a closed set of a thickened space with the subspace topology, a map is continuous
  exactly when its composites with the maps `forgetMarks r'`, restricted to the preimages of
  that set, are.
* `SymplecticGeometry.Floer.markedThickenedModuli.graph_smul`: the pair of `γ • c`, and the
  instance `ContinuousConstSMul` on the classes of marked thickened trajectories that it gives.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 10.2.3 and 10.3.2, and the
  description after Definition 9.1.3, for the Gromov topology.
* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Definition 2.23,
  for the analogous Gromov topology in that setting.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing Set
open scoped OnePoint

namespace SymplecticGeometry.Floer

open StableCurve SemiSSet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

/-- **A marked thickened Floer trajectory** of type `(σ, p, q, β)` over the stratum `𝔰`, for the
finite set `A` of data, with `r'` extra marks: a stable thickened trajectory together with marks
`marks` on its domain labelled by `Fin 2 ⊕ Fin r'`, such that

* the mark of `inl l` is the mark `l` of the domain (`x⁻` for `l = 0`, `x⁺` for `l = 1`);
* the domain with all these marks is a stable tree of spheres;
* for each datum `α` and each label `k` of its extra marks, the extra mark `inr (pos ⟨α, k⟩)` of
  the domain is the extra mark `inr k` of `marking α`, carried into the domain by the inclusion of
  the segment of `α`.

Two data may have a common extra mark, so `pos` need not be injective. -/
structure MarkedThickenedTrajectory (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n)))
    (β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution))
    (h : TrajectoryActionLT hω harea σ p q)
    (𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h))
    (A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)) (r' : ℕ) : Type 1
    extends ThickenedTrajectory σ p q β h 𝔰 A where
  /-- The thickened trajectory is stable. -/
  isStable : toThickenedTrajectory.IsStable
  /-- The marks of the domain: its two marks `x⁻` and `x⁺`, and the extra ones. -/
  marks : Marking domain.data (Fin 2 ⊕ Fin r')
  /-- The marks of the labels `inl l` are those of the domain. -/
  marks_point_inl : ∀ l, marks.point (.inl l) = domain.marking.point l
  /-- The domain with all the marks is stable. -/
  isStable_markedDomain : (domain.toTreeCurve.withMarking marks).IsStable
  /-- The label of the extra mark of the domain that is a given extra mark of a datum. -/
  pos : (Σ α : A, Fin α.val.2.r) → Fin r'
  /-- The extra mark `inr (pos ⟨α, k⟩)` of the domain is the extra mark `inr k` of the datum `α`,
  carried into the domain by the inclusion of its segment. -/
  marks_point_inr_pos (α : A) (k : Fin α.val.2.r) :
    marks.point (.inr (pos ⟨α, k⟩)) =
      domain.segmentIncl (start α) (stop α) (start_lt_stop α) ((marking α).point (.inr k))

namespace MarkedThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {r' : ℕ}
  (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r')

/-- **The marked pre-trajectory** of a marked thickened trajectory: its pre-trajectory with the
marks `marks`. It gives the marked domain, `toCurve` and the graph. It is reducible so that its
domain is seen to be that of the thickened trajectory. -/
abbrev toMarkedPreTrajectory : MarkedPreTrajectory σ p.solution q.solution β r' where
  toPreTrajectory := x.toPreTrajectory
  marking := x.marks
  marking_point_inl := x.marks_point_inl
  isStable_markedDomain := x.isStable_markedDomain

/-- **The extra marks of the data in the glued curve.** In the glued curve of the domain, the
extra mark `inr (pos ⟨α, k⟩)` is the point of the extra mark `inr k` of `marking α`. -/
theorem mk_marks_point_inr_pos (α : A) (k : Fin α.val.2.r) :
    (Quotient.mk (gluedRelSetoid x.domain.data) (x.marks.point (.inr (x.pos ⟨α, k⟩)))) =
      Quotient.mk (gluedRelSetoid x.domain.data)
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))) := by
  rw [x.marks_point_inr_pos]

/-- **Extensionality of marked thickened trajectories.** Two marked thickened trajectories with
the same thickened trajectory and the same marks are equal: the labels `pos` are determined by the
marks, which are pairwise distinct. The marks lie on the domains, so their equality is
heterogeneous. -/
theorem ext {x y : MarkedThickenedTrajectory σ p q β h 𝔰 A r'}
    (hxy : x.toThickenedTrajectory = y.toThickenedTrajectory) (hm : HEq x.marks y.marks) :
    x = y := by
  obtain ⟨x, _, P, _, _, f, hf⟩ := x
  obtain ⟨y, _, Q, _, _, g, hg⟩ := y
  cases hxy
  cases hm
  obtain rfl : f = g := funext fun ⟨α, k⟩ ↦
    Sum.inr_injective (P.point_injective ((hf α k).trans (hg α k).symm))
  rfl

/-! ### The cylinders of the segment of a datum -/

/-- **The extra marks of a datum see every cylinder of its segment.** The cylinder `i` lies in the
segment of the datum `α`, `start α ≤ i < stop α`, exactly when some extra mark
`inr (pos ⟨α, k⟩)` of the domain lies on a component attached to the cylinder `i`. -/
theorem start_le_and_lt_stop_iff (α : A) (i : Fin (x.domain.length + 1)) :
    ((x.start α : ℕ) ≤ i ∧ (i : ℕ) < x.stop α) ↔
      ∃ k, x.domain.attachedIndex (x.marks.point (.inr (x.pos ⟨α, k⟩))).1 = i := by
  refine ⟨fun hi ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  swap
  · have hs := TrajectoryDomain.fst_segmentIncl_mem_segmentSet (x.start_lt_stop α)
      ((x.marking α).point (.inr k))
    rwa [← x.marks_point_inr_pos, TrajectoryDomain.mem_segmentSet_iff, hk] at hs
  have hw := TrajectoryDomain.cylinders_mem_segmentSet_iff.2 hi
  set w : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V := ⟨_, hw⟩
  -- The cylinder `i` carries a special point other than `0` and `∞`.
  obtain ⟨z, hz, hz0, hzi⟩ : ∃ z ∈ (x.marking α).specialPoints w,
      z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ z ≠ ∞ := by
    by_contra! H
    have h2 := (x.two_lt_encard_specialPoints_marking α w).trans_le
      ((encard_le_encard (fun z hz ↦ ?_)).trans_eq (encard_pair (OnePoint.coe_ne_infty 0)))
    · exact absurd h2 (lt_irrefl _)
    · by_cases h0 : z = ((0 : ℂ) : OnePoint ℂ)
      · exact .inl h0
      · exact .inr (H z hz h0)
  obtain ⟨l, hl⟩ := StableCurve.TreeCurve.exists_pointToward_eq (x.isStable_markedSegment α) hz
  rcases l with m | k
  · -- The marks `inl` lie on the end cylinders, at `0` and `∞`.
    exfalso
    have hw : (x.domain.segment _ _ (x.start_lt_stop α)).cylinders
        ⟨i - x.start α, by rw [TrajectoryDomain.length_segment]; lia⟩ = w :=
      Subtype.ext (TrajectoryDomain.cylinders_segment_sub (x.start_lt_stop α) hi)
    rw [← hw, StableCurve.TreeCurve.pointToward_withMarking_of_point_eq _
      (x.marking_point_inl α m)] at hl
    fin_cases m
    · exact hz0 (hl.symm.trans (TrajectoryDomain.pointToward_cylinders_zero _ _))
    · exact hzi (hl.symm.trans (TrajectoryDomain.pointToward_cylinders_one _ _))
  · -- An extra mark that projects onto the cylinder `i` away from `0` and `∞` is attached to it.
    rw [StableCurve.TreeCurve.pointToward_def] at hl
    refine ⟨k, ?_⟩
    rw [x.marks_point_inr_pos]
    generalize (x.marking α).point (.inr k) = q at hl ⊢
    obtain ⟨⟨u, hu⟩, z'⟩ := q
    rw [TrajectoryDomain.segmentIncl_mk]
    by_contra hne
    split_ifs at hl with huw
    · exact hne ((congrArg x.domain.attachedIndex (congrArg Subtype.val huw)).trans
        (x.domain.attachedIndex_cylinders i))
    rw [ThickenedTrajectory.flagPointToward_markedSegment] at hl
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact hz0 (hl.symm.trans (x.domain.flagPointToward_cylinders_of_attachedIndex_lt h'))
    · exact hzi (hl.symm.trans (x.domain.flagPointToward_cylinders_of_lt_attachedIndex h'))

/-- There are no marked thickened trajectories without extra marks
(`MarkedPreTrajectory.one_le`). -/
instance : IsEmpty (MarkedThickenedTrajectory σ p q β h 𝔰 A 0) :=
  ⟨fun x ↦ isEmptyElim x.toMarkedPreTrajectory⟩

/-! ### Isomorphisms -/

/-- **The subgroupoid of the isomorphisms of marked thickened trajectories**: the subgroupoid of
the groupoid of thickened trajectories, induced on marked thickened trajectories by
`toThickenedTrajectory`, of the arrows whose arrows of pre-trajectories keep the extra marks
(`MarkedPreTrajectory.KeepsExtraMarks`). It is wide (`isWide_isoSubgroupoid`). -/
def isoSubgroupoid : Subgroupoid
    (InducedCategory (ThickenedTrajectory σ p q β h 𝔰 A) (toThickenedTrajectory (r' := r'))) where
  arrows x y := {f | MarkedPreTrajectory.KeepsExtraMarks (toMarkedPreTrajectory x)
    (toMarkedPreTrajectory y) f.hom.val.hom}
  inv {_ _ f} hf := by
    rw [Set.mem_ofPred_eq, Groupoid.inv_eq_inv, InducedCategory.hom_inv,
      InducedWideGroupoid.val_hom_inv]
    exact hf.inv
  mul {_ _ _ f} hf g hg := by
    rw [Set.mem_ofPred_eq, InducedCategory.comp_hom, InducedWideGroupoid.val_hom_comp]
    exact hf.comp hg

/-- An arrow of thickened trajectories lies in `isoSubgroupoid` when its arrow of
pre-trajectories keeps the extra marks. -/
@[simp]
theorem mem_isoSubgroupoid_arrows_iff
    {x y : InducedCategory (ThickenedTrajectory σ p q β h 𝔰 A) (toThickenedTrajectory (r' := r'))}
    {f : x ⟶ y} : f ∈ isoSubgroupoid.arrows x y ↔ MarkedPreTrajectory.KeepsExtraMarks
      (toMarkedPreTrajectory x) (toMarkedPreTrajectory y) f.hom.val.hom :=
  Iff.rfl

/-- The identities keep the extra marks, so `isoSubgroupoid` is wide. -/
theorem isWide_isoSubgroupoid :
    (isoSubgroupoid (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰) (A := A)
      (r' := r')).IsWide :=
  ⟨fun x ↦ mem_isoSubgroupoid_arrows_iff.2 (by
    rw [InducedCategory.id_hom, InducedWideGroupoid.val_hom_id]
    exact .id (toMarkedPreTrajectory x))⟩

/-- **An isomorphism of marked thickened trajectories** from `x` to `y`: an isomorphism of the
underlying thickened trajectories whose isomorphism of pre-trajectories keeps the extra marks
(`MarkedPreTrajectory.KeepsExtraMarks`), an element of `isoSubgroupoid.arrows x y`. -/
abbrev Iso (x y : MarkedThickenedTrajectory σ p q β h 𝔰 A r') : Type :=
  isoSubgroupoid.arrows x y

namespace Iso

variable {x} {y : MarkedThickenedTrajectory σ p q β h 𝔰 A r'}

/-- The isomorphism of pre-trajectories of an isomorphism of marked thickened trajectories keeps
the extra marks; its isomorphism of marked domains is `(keepsExtraMarks e).markedDomainIso`
(`MarkedPreTrajectory.KeepsExtraMarks.markedDomainIso`). -/
theorem keepsExtraMarks (e : x.Iso y) :
    MarkedPreTrajectory.KeepsExtraMarks x.toMarkedPreTrajectory y.toMarkedPreTrajectory
      e.val.hom.val.hom :=
  mem_isoSubgroupoid_arrows_iff.1 e.property

/-- An isomorphism of marked thickened trajectories carries the mark of each label to the mark of
the same label (`MarkedPreTrajectory.KeepsExtraMarks.apply_marking_point`, with the marks of `x`
and `y`). -/
@[simp]
theorem apply_marks_point (e : x.Iso y) (l : Fin 2 ⊕ Fin r') :
    PreTrajectory.Iso.domainIso e.val.hom.val.hom (x.marks.point l) = y.marks.point l :=
  e.keepsExtraMarks.apply_marking_point l

/-- **Isomorphisms of marked thickened trajectories are unique.** There is at most one isomorphism
between two marked thickened trajectories, since their isomorphisms of marked domains are
isomorphisms of stable trees of spheres (`MarkedPreTrajectory.hom_ext_of_keepsExtraMarks`). -/
instance instSubsingleton : Subsingleton (x.Iso y) where
  allEq e e' := Subtype.ext (InducedCategory.hom_ext (InducedWideGroupoid.hom_ext
    (MarkedPreTrajectory.hom_ext_of_keepsExtraMarks e.keepsExtraMarks e'.keepsExtraMarks)))

end Iso

section Groupoid

variable {x} {y : MarkedThickenedTrajectory σ p q β h 𝔰 A r'}

/-- **The groupoid of marked thickened trajectories**: its arrows `x ⟶ y` are the isomorphisms of
marked thickened trajectories `MarkedThickenedTrajectory.Iso x y`, with the identities, composites
and inverses of the groupoid of thickened trajectories
(`CategoryTheory.InducedWideGroupoid.val_hom_id`,
`CategoryTheory.InducedWideGroupoid.val_hom_comp`,
`CategoryTheory.InducedWideGroupoid.val_hom_inv`). There is at most one arrow between two marked
thickened trajectories (`instSubsingletonHom`). -/
instance : Groupoid.{0} (MarkedThickenedTrajectory σ p q β h 𝔰 A r') :=
  InducedWideGroupoid.groupoid isoSubgroupoid isWide_isoSubgroupoid

/-- There is at most one arrow between two marked thickened trajectories. -/
instance instSubsingletonHom : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (x.Iso y))

end Groupoid

end MarkedThickenedTrajectory

/-! ### The classes of marked thickened trajectories -/

/-- **The classes of marked thickened trajectories** of type `(σ, p, q, β)` over the stratum `𝔰`,
for the finite set `A` of data, with `r'` extra marks: the quotient by isomorphism in their groupoid
(`CategoryTheory.Groupoid.IsoClasses`), with the API of that construction, as `markedModuli` is
for marked trajectories. -/
abbrev markedThickenedModuli (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n)))
    (β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution))
    (h : TrajectoryActionLT hω harea σ p q)
    (𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h))
    (A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)) (r' : ℕ) : Type 1 :=
  Groupoid.IsoClasses (MarkedThickenedTrajectory σ p q β h 𝔰 A r')

namespace markedThickenedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {r' : ℕ}

/-- A class of marked thickened trajectories with `r'` extra marks has at least three marks
(`MarkedPreTrajectory.three_le_card`). -/
theorem three_le_card (c : markedThickenedModuli σ p q β h 𝔰 A r') :
    3 ≤ Fintype.card (Fin 2 ⊕ Fin r') := by
  induction c using Groupoid.IsoClasses.ind with
  | h x => exact x.toMarkedPreTrajectory.three_le_card

end markedThickenedModuli

namespace thickenedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

/-- **Forgetting the marks**: the map from the classes of marked thickened trajectories with `r'`
extra marks to the thickened space that sends the class of a marked thickened trajectory to the
class of its thickened trajectory, which is stable. It is well defined since an isomorphism of
marked thickened trajectories is an isomorphism of their thickened trajectories. -/
def forgetMarks (r' : ℕ) : markedThickenedModuli σ p q β h 𝔰 A r' → thickenedModuli σ p q β h 𝔰 A :=
  Groupoid.IsoClasses.lift
    (fun x ↦ ObjectProperty.IsoClasses.mk x.toThickenedTrajectory x.isStable)
    fun _ _ e ↦ ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ e.val.hom

/-- Forgetting the marks of the class of a marked thickened trajectory gives the class of its
thickened trajectory. -/
@[simp]
theorem forgetMarks_mk {r' : ℕ} (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r') :
    forgetMarks r' (Groupoid.IsoClasses.mk x) =
      ObjectProperty.IsoClasses.mk x.toThickenedTrajectory x.isStable :=
  Groupoid.IsoClasses.lift_mk ..

end thickenedModuli

/-! ### The graph of a marked thickened trajectory -/

namespace MarkedThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {r' : ℕ}
  (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r')

/-- **The graph of a marked thickened trajectory**: the graph of its marked pre-trajectory
(`MarkedPreTrajectory.graph`) times the point `e` of the product `(α : A) → α.val.2.E` of the
obstruction spaces of the data, a nonempty compact subset of the product of the universal curve,
`M × S¹ × Δⁿ` and that product (`coe_graph`, `mem_graph_iff`). It does not see `pos`. -/
def graph : TopologicalSpace.NonemptyCompacts
    (StableCurve.Moduli (Option (Fin 2 ⊕ Fin r')) ×
      (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) × ((α : A) → α.val.2.E)) :=
  x.toMarkedPreTrajectory.graph.map (fun c ↦ (c.1, c.2, x.e)) (by fun_prop)

/-- The graph of a marked thickened trajectory, as a set, is the image of the graph of its marked
pre-trajectory under `(c, y) ↦ (c, y, e)`. -/
theorem coe_graph :
    (x.graph : Set (StableCurve.Moduli (Option (Fin 2 ⊕ Fin r')) ×
      (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) × ((α : A) → α.val.2.E))) =
      (fun c : StableCurve.Moduli (Option (Fin 2 ⊕ Fin r')) ×
        (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) ↦ (c.1, c.2, x.e)) ''
          x.toMarkedPreTrajectory.graph :=
  TopologicalSpace.NonemptyCompacts.coe_map _ _

/-- Dropping the factor of the obstruction spaces carries the graph of a marked thickened
trajectory onto the graph of its marked pre-trajectory. -/
theorem graph_map_fst_snd_fst (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r') :
    x.graph.map (fun c ↦ (c.1, c.2.1)) (by fun_prop) = x.toMarkedPreTrajectory.graph := by
  ext c
  rw [TopologicalSpace.NonemptyCompacts.coe_map, coe_graph, image_image, image_id']

/-- **The points of the graph.** A point `(c, y, v)` lies in the graph of a marked thickened
trajectory exactly when `(c, y)` lies in the graph of its marked pre-trajectory and `v = e`. -/
@[simp]
theorem mem_graph_iff {c : StableCurve.Moduli (Option (Fin 2 ⊕ Fin r'))}
    {y : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)} {v : (α : A) → α.val.2.E} :
    (c, y, v) ∈ x.graph ↔ (c, y) ∈ x.toMarkedPreTrajectory.graph ∧ v = x.e := by
  rw [← SetLike.mem_coe, coe_graph]
  constructor
  · rintro ⟨⟨c', y'⟩, hc, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨hc, rfl⟩
  · rintro ⟨hc, rfl⟩
    exact ⟨(c, y), hc, rfl⟩

namespace Iso

variable {x} {y : MarkedThickenedTrajectory σ p q β h 𝔰 A r'}

/-- **Isomorphic marked thickened trajectories have the same graph**: their marked
pre-trajectories have the same graph (`MarkedPreTrajectory.KeepsExtraMarks.graph_eq`), and their
vectors `e` agree (`ThickenedTrajectory.e_eq_of_hom`). -/
theorem graph_eq (f : x ⟶ y) : x.graph = y.graph := by
  refine TopologicalSpace.NonemptyCompacts.ext ?_
  rw [coe_graph, coe_graph, (keepsExtraMarks f).graph_eq,
    ThickenedTrajectory.e_eq_of_hom f.val.hom]

/-- **Isomorphic marked thickened trajectories have the same labels `pos`.** An isomorphism `f`
carries the extra mark `inr k` of each datum `α` of `x`, which is the mark `inr (pos ⟨α, k⟩)` of
`x` (`marks_point_inr_pos`), to that of `y`
(`ThickenedTrajectory.KeepsThickening.domainIso_segmentIncl_marking_point_inr`), which is the
mark `inr (pos ⟨α, k⟩)` of `y`; and it carries each mark of `x` to the mark of `y` of the same
label (`apply_marks_point`). The marks of `y` are pairwise distinct. -/
theorem pos_eq (f : x ⟶ y) : x.pos = y.pos := by
  funext ⟨α, k⟩
  refine Sum.inr_injective (y.marks.point_injective ?_)
  rw [← apply_marks_point f, x.marks_point_inr_pos,
    (ThickenedTrajectory.Iso.keepsThickening f.val.hom).domainIso_segmentIncl_marking_point_inr,
    y.marks_point_inr_pos]

end Iso

/-! ### A class is determined by its labels and its graph -/

/-- **The cylinders of the segment of a datum, as natural numbers.** A natural number `i` is the
index of the cylinder to which some extra mark `inr (pos ⟨α, k⟩)` of the domain is attached
exactly when `start α ≤ i < stop α` (`start_le_and_lt_stop_iff`). -/
theorem exists_val_attachedIndex_eq_iff (α : A) (i : ℕ) :
    (∃ k, (x.domain.attachedIndex (x.marks.point (.inr (x.pos ⟨α, k⟩))).1 : ℕ) = i) ↔
      (x.start α : ℕ) ≤ i ∧ i < x.stop α := by
  refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (x.start_le_and_lt_stop_iff α _).2 ⟨k, rfl⟩, fun hi ↦ ?_⟩
  obtain ⟨k, hk⟩ := (x.start_le_and_lt_stop_iff α ⟨i, by have := (x.stop α).isLt; lia⟩).1 hi
  exact ⟨k, congrArg Fin.val hk⟩

section DomainIso

variable {x} {s : ℕ} {y : MarkedThickenedTrajectory σ p q β h 𝔰 A s}

/-- An isomorphism of the domains that carries each extra mark of each datum of `x` to that of
`y` keeps the cylinders of the segment of each datum, as intervals of natural numbers
(`exists_val_attachedIndex_eq_iff`, `TrajectoryDomain.attachedIndex_vertexEquiv`). -/
private theorem Ico_start_stop_eq_of_domainIso (f : x.domain.toTreeCurve.Iso y.domain.toTreeCurve)
    (hf : ∀ α k, f (x.marks.point (.inr (x.pos ⟨α, k⟩))) = y.marks.point (.inr (y.pos ⟨α, k⟩)))
    (α : A) : Ico (y.start α : ℕ) (y.stop α) = Ico (x.start α : ℕ) (x.stop α) := by
  ext i
  rw [mem_Ico, mem_Ico, ← exists_val_attachedIndex_eq_iff, ← exists_val_attachedIndex_eq_iff]
  simp only [← hf, ← AuxiliaryIso.coe_toIso, NodalGluing.Iso.fst_apply,
    TrajectoryDomain.attachedIndex_vertexEquiv, TrajectoryDomain.val_cylinderIndexEquiv_apply]

/-- **An isomorphism of the domains keeps the starts of the segments** when it carries each extra
mark of each datum of `x` to that of `y`. -/
theorem val_start_eq_of_domainIso (f : x.domain.toTreeCurve.Iso y.domain.toTreeCurve)
    (hf : ∀ α k, f (x.marks.point (.inr (x.pos ⟨α, k⟩))) = y.marks.point (.inr (y.pos ⟨α, k⟩)))
    (α : A) : (y.start α : ℕ) = x.start α :=
  ((Ico_eq_Ico_iff (.inl (Fin.lt_def.1 (y.start_lt_stop α)))).1
    (Ico_start_stop_eq_of_domainIso f hf α)).1

/-- **An isomorphism of the domains keeps the stops of the segments** when it carries each extra
mark of each datum of `x` to that of `y`. -/
theorem val_stop_eq_of_domainIso (f : x.domain.toTreeCurve.Iso y.domain.toTreeCurve)
    (hf : ∀ α k, f (x.marks.point (.inr (x.pos ⟨α, k⟩))) = y.marks.point (.inr (y.pos ⟨α, k⟩)))
    (α : A) : (y.stop α : ℕ) = x.stop α :=
  ((Ico_eq_Ico_iff (.inl (Fin.lt_def.1 (y.start_lt_stop α)))).1
    (Ico_start_stop_eq_of_domainIso f hf α)).2

/-- **An arrow of thickened trajectories from one of pre-trajectories.** For marked thickened
trajectories `x` and `y`, with possibly different numbers of extra marks, and the same vectors
`e`, an arrow `f` of their pre-trajectories whose isomorphism of domains carries the extra mark
`inr (pos ⟨α, k⟩)` of `x` to the extra mark `inr (pos ⟨α, k⟩)` of `y`, for each extra mark `k` of
each datum `α`, is an arrow of their thickened trajectories: it keeps `start` and `stop`
(`val_start_eq_of_domainIso`, `val_stop_eq_of_domainIso`) and the extra marks of the data
(`marks_point_inr_pos`). -/
def toThickenedTrajectoryHom (f : x.toPreTrajectory ⟶ y.toPreTrajectory)
    (hf : ∀ α k, PreTrajectory.Iso.domainIso f (x.marks.point (.inr (x.pos ⟨α, k⟩))) =
      y.marks.point (.inr (y.pos ⟨α, k⟩)))
    (he : x.e = y.e) : x.toThickenedTrajectory ⟶ y.toThickenedTrajectory :=
  ⟨InducedCategory.homMk f, ThickenedTrajectory.mem_isoSubgroupoid_arrows_iff.2
    ⟨val_start_eq_of_domainIso _ hf, val_stop_eq_of_domainIso _ hf, fun α ↦ congrFun he.symm α,
      fun α k ↦ by
        rw [InducedCategory.homMk_hom, ← x.marks_point_inr_pos, ← y.marks_point_inr_pos]
        exact hf α k⟩⟩

/-- The arrow of pre-trajectories of `toThickenedTrajectoryHom f hf he` is `f`. -/
@[simp]
theorem val_hom_toThickenedTrajectoryHom (f : x.toPreTrajectory ⟶ y.toPreTrajectory)
    (hf : ∀ α k, PreTrajectory.Iso.domainIso f (x.marks.point (.inr (x.pos ⟨α, k⟩))) =
      y.marks.point (.inr (y.pos ⟨α, k⟩)))
    (he : x.e = y.e) : (toThickenedTrajectoryHom f hf he).val.hom = f :=
  InducedCategory.homMk_hom f

end DomainIso

section MarkedDomainIso

variable {x} {y : MarkedThickenedTrajectory σ p q β h 𝔰 A r'}

/-- **An isomorphism of marked thickened trajectories from one of marked domains.** For marked
thickened trajectories `x` and `y` with the same labels `pos` and the same vectors `e`, an
isomorphism `f` of the marked domains such that `w_y ∘ f = w_x` on the punctured domain of `x`,
for the maps `w = PreTrajectory.map`, is an isomorphism of marked thickened trajectories: its
arrow of thickened trajectories is `toThickenedTrajectoryHom`, since `f` carries each mark of `x`
to the mark of `y` of the same label. -/
def Iso.ofMarkedDomainIso
    (f : x.toMarkedPreTrajectory.markedDomain.Iso y.toMarkedPreTrajectory.markedDomain)
    (hf : ∀ z, y.map (TrajectoryDomain.puncturedHomeomorph
      (x.toMarkedPreTrajectory.domainIsoOfMarkedDomainIso f) z) = x.map z)
    (hpos : x.pos = y.pos) (he : x.e = y.e) : x.Iso y :=
  have hι (l : Fin 2 ⊕ Fin r') :
      x.toMarkedPreTrajectory.domainIsoOfMarkedDomainIso f (x.marks.point l) = y.marks.point l := by
    rw [MarkedPreTrajectory.coe_domainIsoOfMarkedDomainIso]
    exact TreeCurve.Iso.apply_point f l
  let g : x.toPreTrajectory ⟶ y.toPreTrajectory :=
    ⟨x.toMarkedPreTrajectory.domainIsoOfMarkedDomainIso f, hf⟩
  ⟨InducedCategory.homMk (toThickenedTrajectoryHom g (fun α k ↦ hpos ▸ hι (.inr _)) he),
    mem_isoSubgroupoid_arrows_iff.2 ⟨fun i ↦ by
      rw [InducedCategory.homMk_hom, val_hom_toThickenedTrajectoryHom]
      exact hι (.inr i)⟩⟩

/-- The isomorphism of pre-trajectories of `Iso.ofMarkedDomainIso f hf hpos he` has the
isomorphism of domains that forgets the extra marks of `f`. -/
@[simp]
theorem Iso.domainIso_val_hom_val_hom_ofMarkedDomainIso
    (f : x.toMarkedPreTrajectory.markedDomain.Iso y.toMarkedPreTrajectory.markedDomain)
    (hf : ∀ z, y.map (TrajectoryDomain.puncturedHomeomorph
      (x.toMarkedPreTrajectory.domainIsoOfMarkedDomainIso f) z) = x.map z)
    (hpos : x.pos = y.pos) (he : x.e = y.e) :
    PreTrajectory.Iso.domainIso (Iso.ofMarkedDomainIso f hf hpos he).val.hom.val.hom =
      x.toMarkedPreTrajectory.domainIsoOfMarkedDomainIso f :=
  (rfl)

/-- The isomorphism of marked domains of `Iso.ofMarkedDomainIso f hf hpos he` is `f`. -/
@[simp]
theorem Iso.markedDomainIso_ofMarkedDomainIso
    (f : x.toMarkedPreTrajectory.markedDomain.Iso y.toMarkedPreTrajectory.markedDomain)
    (hf : ∀ z, y.map (TrajectoryDomain.puncturedHomeomorph
      (x.toMarkedPreTrajectory.domainIsoOfMarkedDomainIso f) z) = x.map z)
    (hpos : x.pos = y.pos) (he : x.e = y.e) :
    (Iso.ofMarkedDomainIso f hf hpos he).keepsExtraMarks.markedDomainIso = f :=
  AuxiliaryIso.toIso_injective (by
    rw [MarkedPreTrajectory.KeepsExtraMarks.toIso_markedDomainIso,
      Iso.domainIso_val_hom_val_hom_ofMarkedDomainIso,
      MarkedPreTrajectory.toIso_domainIsoOfMarkedDomainIso])

end MarkedDomainIso

section GraphEq

variable {x} {y : MarkedThickenedTrajectory σ p q β h 𝔰 A r'}

/-- Marked thickened trajectories with the same graph have the same vectors `e`
(`mem_graph_iff`). -/
theorem e_eq_of_graph_eq (hg : x.graph = y.graph) : x.e = y.e := by
  obtain ⟨⟨c, z, v⟩, hv⟩ := x.graph.nonempty
  have hv' : (c, z, v) ∈ y.graph := hg ▸ hv
  exact (x.mem_graph_iff.1 hv).2.symm.trans (y.mem_graph_iff.1 hv').2

/-- Marked thickened trajectories with the same graph have marked pre-trajectories with the same
graph (`mem_graph_iff`, `e_eq_of_graph_eq`). -/
theorem graph_toMarkedPreTrajectory_eq_of_graph_eq (hg : x.graph = y.graph) :
    x.toMarkedPreTrajectory.graph = y.toMarkedPreTrajectory.graph := by
  have key (w : MarkedThickenedTrajectory σ p q β h 𝔰 A r') c z :
      (c, z) ∈ w.toMarkedPreTrajectory.graph ↔ (c, z, w.e) ∈ w.graph := by
    rw [mem_graph_iff, and_iff_left rfl]
  refine SetLike.ext fun ⟨c, z⟩ ↦ ?_
  rw [key, key, hg, e_eq_of_graph_eq hg]

/-- **Marked thickened trajectories with the same labels `pos` and the same graph are
isomorphic**, for compact Hausdorff `M`: the isomorphism of marked domains of
`MarkedPreTrajectory.exists_markedDomainIso_of_graph_eq` intertwines the maps `w`, so it is an
isomorphism of marked thickened trajectories (`Iso.ofMarkedDomainIso`). -/
theorem nonempty_iso_of_pos_eq_of_graph_eq (hpos : x.pos = y.pos) (hg : x.graph = y.graph) :
    Nonempty (x ⟶ y) :=
  let ⟨f, hf⟩ := MarkedPreTrajectory.exists_markedDomainIso_of_graph_eq
    (graph_toMarkedPreTrajectory_eq_of_graph_eq hg)
  ⟨Iso.ofMarkedDomainIso f hf hpos (e_eq_of_graph_eq hg)⟩

end GraphEq

end MarkedThickenedTrajectory

/-! ### The action of the symmetric groups on marked thickened trajectories -/

namespace MarkedThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {r' : ℕ}

/-- **The action of `Γ_A` on marked thickened trajectories.** A family `γ` of permutations of the
extra marks of the data acts on the thickened trajectory (`ThickenedTrajectory.smul`) and keeps
the marked domain; the extra mark `k` of the datum `α` of `γ • x` is the extra mark
`(γ α)⁻¹ k` of `x`, so its label is `x.pos ⟨α, (γ α)⁻¹ k⟩` (`smul_pos`). -/
instance : SMul ((α : A) → Equiv.Perm (Fin α.val.2.r)) (MarkedThickenedTrajectory σ p q β h 𝔰 A r')
    where
  smul γ x :=
    { toThickenedTrajectory := γ • x.toThickenedTrajectory
      isStable := (ThickenedTrajectory.isStable_smul_iff γ _).2 x.isStable
      marks := x.marks
      marks_point_inl := x.marks_point_inl
      isStable_markedDomain := x.isStable_markedDomain
      pos := fun l ↦ x.pos ⟨l.1, (γ l.1).symm l.2⟩
      marks_point_inr_pos := fun α k ↦ by
        -- `γ • x` has the domain, `start` and `stop` of `x` by definition
        -- (`ThickenedTrajectory.smul_toPreTrajectory`, `smul_start`, `smul_stop`).
        rw [x.marks_point_inr_pos, ThickenedTrajectory.point_smul_marking]
        rfl }

variable (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r')

@[simp]
theorem smul_toThickenedTrajectory :
    (γ • x).toThickenedTrajectory = γ • x.toThickenedTrajectory :=
  (rfl)

/-- The action keeps the marked pre-trajectory: the domain, its marks and the map. -/
@[simp]
theorem smul_toMarkedPreTrajectory : (γ • x).toMarkedPreTrajectory = x.toMarkedPreTrajectory :=
  (rfl)

@[simp]
theorem smul_pos (l : Σ α : A, Fin α.val.2.r) : (γ • x).pos l = x.pos ⟨l.1, (γ l.1).symm l.2⟩ :=
  (rfl)

/-- **The graph of `γ • x`** is the graph of `x` moved by the representation `ρ (γ α)` on the
obstruction space of each datum `α`. -/
theorem graph_smul :
    (γ • x).graph = x.graph.map
      (Prod.map id (Prod.map id
        ((Representation.externalPi fun α : A ↦ α.val.2.ρ).toContinuousLinearEquiv γ)))
      (by fun_prop) := by
  refine TopologicalSpace.NonemptyCompacts.ext ?_
  rw [TopologicalSpace.NonemptyCompacts.coe_map, coe_graph, coe_graph, smul_toMarkedPreTrajectory,
    Set.image_image, smul_toThickenedTrajectory]
  refine Set.image_congr fun z _ ↦ ?_
  simp only [Prod.map_apply, id_eq]
  refine congrArg (Prod.mk z.1) (congrArg (Prod.mk z.2) (funext fun α ↦ ?_))
  rw [ThickenedTrajectory.smul_e, Representation.toContinuousLinearEquiv_apply,
    Representation.externalPi_apply]

/-- An arrow `x ⟶ y` of marked thickened trajectories gives the arrow `γ • x ⟶ γ • y`, with the
same arrow of pre-trajectories (`ThickenedTrajectory.smulHom`). -/
def smulHom {x y : MarkedThickenedTrajectory σ p q β h 𝔰 A r'} (f : x ⟶ y) : γ • x ⟶ γ • y :=
  ⟨InducedCategory.homMk (ThickenedTrajectory.smulHom γ f.val.hom),
    mem_isoSubgroupoid_arrows_iff.2 (by
      rw [InducedCategory.homMk_hom, ThickenedTrajectory.val_hom_smulHom]
      exact mem_isoSubgroupoid_arrows_iff.1 f.property)⟩

end MarkedThickenedTrajectory

namespace markedThickenedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {r' : ℕ}

open Groupoid.IsoClasses

/-- **The action of `Γ_A` on the classes of marked thickened trajectories**: `γ` sends the class
of `x` to the class of `γ • x` (`smul_mk`). -/
instance : SMul ((α : A) → Equiv.Perm (Fin α.val.2.r)) (markedThickenedModuli σ p q β h 𝔰 A r')
    where
  smul γ := lift (fun x ↦ mk (γ • x)) fun _ _ f ↦
    mk_eq_mk_of_hom (MarkedThickenedTrajectory.smulHom γ f)

@[simp]
theorem smul_mk (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r') : γ • mk x = mk (γ • x) :=
  lift_mk ..

end markedThickenedModuli

/-! ### The topology on the classes of marked thickened trajectories -/

namespace markedThickenedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {r' : ℕ}

open Groupoid.IsoClasses

/-- **The graph of a class** of marked thickened trajectories: the pair of the labels `pos` and
the graph (`MarkedThickenedTrajectory.graph`) of any of its marked thickened trajectories
(`graph_mk`), which does not depend on the choice (`MarkedThickenedTrajectory.Iso.pos_eq`,
`MarkedThickenedTrajectory.Iso.graph_eq`). -/
def graph : markedThickenedModuli σ p q β h 𝔰 A r' →
    ((Σ α : A, Fin α.val.2.r) → Fin r') × TopologicalSpace.NonemptyCompacts
      (StableCurve.Moduli (Option (Fin 2 ⊕ Fin r')) ×
        (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) × ((α : A) → α.val.2.E)) :=
  lift (fun x ↦ (x.pos, x.graph)) fun _ _ f ↦
    Prod.ext (MarkedThickenedTrajectory.Iso.pos_eq f) (MarkedThickenedTrajectory.Iso.graph_eq f)

/-- The graph of the class of a marked thickened trajectory is the pair of its labels `pos` and
its graph. -/
@[simp]
theorem graph_mk (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r') :
    graph (mk x) = (x.pos, x.graph) :=
  lift_mk ..

/-- **A class is determined by its graph**, for compact Hausdorff `M`: classes with the same
labels `pos` and the same graph are equal
(`MarkedThickenedTrajectory.nonempty_iso_of_pos_eq_of_graph_eq`). -/
theorem graph_injective :
    Function.Injective (graph : markedThickenedModuli σ p q β h 𝔰 A r' → _) := by
  intro c c' hg
  induction c using ind with | h x => ?_
  induction c' using ind with | h y => ?_
  rw [graph_mk, graph_mk, Prod.mk.injEq] at hg
  exact mk_eq_mk_iff.2 (MarkedThickenedTrajectory.nonempty_iso_of_pos_eq_of_graph_eq hg.1 hg.2)

/-- **The Gromov topology on marked thickened trajectories**: the topology induced by `graph` from
the product of the topology of the labels `pos`, which is discrete since they form a finite set,
and the Vietoris topology on the nonempty compact subsets of the product of the universal curve,
`M × S¹ × Δⁿ` and the obstruction spaces of the data. -/
instance : TopologicalSpace (markedThickenedModuli σ p q β h 𝔰 A r') :=
  .induced graph inferInstance

/-- The topology on the classes of marked thickened trajectories is induced by `graph`. -/
theorem isInducing_graph :
    Topology.IsInducing (graph : markedThickenedModuli σ p q β h 𝔰 A r' → _) :=
  ⟨rfl⟩

/-- The graph of a class of marked thickened trajectories depends continuously on it. -/
@[fun_prop]
theorem continuous_graph : Continuous (graph : markedThickenedModuli σ p q β h 𝔰 A r' → _) :=
  isInducing_graph.continuous

/-- **The labels `pos` are locally constant** on the classes of marked thickened trajectories:
they are the first component of `graph`, which is continuous with values in a finite discrete
space. -/
theorem isLocallyConstant_graph_fst :
    IsLocallyConstant fun c : markedThickenedModuli σ p q β h 𝔰 A r' ↦ (graph c).1 :=
  (IsLocallyConstant.iff_continuous _).2 (continuous_fst.comp continuous_graph)

/-- For compact Hausdorff `M`, the graph is a topological embedding of the classes of marked
thickened trajectories into the product of the labels `pos` and the nonempty compact subsets of
the product of the universal curve, `M × S¹ × Δⁿ` and the obstruction spaces of the data. -/
theorem isEmbedding_graph :
    Topology.IsEmbedding (graph : markedThickenedModuli σ p q β h 𝔰 A r' → _) :=
  ⟨isInducing_graph, graph_injective⟩

/-- For compact Hausdorff `M`, the space of classes of marked thickened trajectories is
Hausdorff. -/
instance : T2Space (markedThickenedModuli σ p q β h 𝔰 A r') :=
  isEmbedding_graph.t2Space

/-- **The vectors of the obstruction spaces of a class**: the vectors `e` of any of its marked
thickened trajectories (`obsVector_mk`), which do not depend on the choice, since isomorphic marked
thickened trajectories have the same graph (`MarkedThickenedTrajectory.Iso.graph_eq`,
`MarkedThickenedTrajectory.e_eq_of_graph_eq`). -/
def obsVector : markedThickenedModuli σ p q β h 𝔰 A r' → (α : A) → α.val.2.E :=
  lift (fun x ↦ x.e) fun _ _ f ↦
    MarkedThickenedTrajectory.e_eq_of_graph_eq (MarkedThickenedTrajectory.Iso.graph_eq f)

@[simp]
theorem obsVector_mk (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r') :
    obsVector (mk x) = x.e :=
  lift_mk ..

/-- Every point of the compact set of the graph of a class has the vectors of the obstruction
spaces of the class as its last component. -/
theorem snd_snd_eq_obsVector_of_mem_graph {c : markedThickenedModuli σ p q β h 𝔰 A r'}
    {z : StableCurve.Moduli (Option (Fin 2 ⊕ Fin r')) ×
      (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) × ((α : A) → α.val.2.E)}
    (hz : z ∈ (graph c).2) : z.2.2 = obsVector c := by
  induction c using ind with | h x => ?_
  obtain ⟨d, y, v⟩ := z
  rw [graph_mk, MarkedThickenedTrajectory.mem_graph_iff] at hz
  rw [obsVector_mk, hz.2]

/-- **The compact set of the graph of a class** is its projection to the universal curve and
`M × S¹ × Δⁿ`, with the vectors of the obstruction spaces of the class added to each point
(`snd_snd_eq_obsVector_of_mem_graph`). -/
theorem graph_snd_eq_map_obsVector (c : markedThickenedModuli σ p q β h 𝔰 A r') :
    (graph c).2 = ((graph c).2.map (fun z ↦ (z.1, z.2.1)) (by fun_prop)).map
      (fun z ↦ (z.1, z.2, obsVector c)) (by fun_prop) := by
  refine TopologicalSpace.NonemptyCompacts.ext ?_
  rw [TopologicalSpace.NonemptyCompacts.coe_map, TopologicalSpace.NonemptyCompacts.coe_map,
    image_image]
  refine ((image_congr fun z hz ↦ ?_).trans (image_id _)).symm
  exact Prod.ext rfl (Prod.ext rfl (snd_snd_eq_obsVector_of_mem_graph hz).symm)

/-- **The vectors of the obstruction spaces depend continuously on the class**: they are the last
component of every point of the compact set of its graph (`snd_snd_eq_obsVector_of_mem_graph`),
which depends continuously on the class. -/
@[fun_prop]
theorem continuous_obsVector :
    Continuous (obsVector : markedThickenedModuli σ p q β h 𝔰 A r' → _) :=
  TopologicalSpace.NonemptyCompacts.continuous_of_forall_mem_eq
    (continuous_snd.comp continuous_graph) (continuous_snd.comp continuous_snd)
    fun _ _ hz ↦ snd_snd_eq_obsVector_of_mem_graph hz

/-- **The graph of `γ • c`**: its labels are those of `c` composed with `γ⁻¹` on the extra marks
of each datum, and its compact set is that of `c` moved by the representation `ρ (γ α)` on the
obstruction space of each datum `α` (`MarkedThickenedTrajectory.graph_smul`). -/
theorem graph_smul (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (c : markedThickenedModuli σ p q β h 𝔰 A r') :
    graph (γ • c) = ((fun l ↦ (graph c).1 ⟨l.1, (γ l.1).symm l.2⟩),
      (graph c).2.map (Prod.map id (Prod.map id
        ((Representation.externalPi fun α : A ↦ α.val.2.ρ).toContinuousLinearEquiv γ)))
        (by fun_prop)) := by
  induction c using ind with
  | h x =>
    rw [smul_mk, graph_mk, graph_mk, MarkedThickenedTrajectory.graph_smul]
    exact Prod.ext (funext (MarkedThickenedTrajectory.smul_pos γ x)) rfl

/-- **`Γ_A` acts by homeomorphisms** on the classes of marked thickened trajectories: through the
graph, `γ` composes the labels with a permutation and moves the compact set by a continuous
linear map (`graph_smul`). -/
instance : ContinuousConstSMul ((α : A) → Equiv.Perm (Fin α.val.2.r))
    (markedThickenedModuli σ p q β h 𝔰 A r') where
  continuous_const_smul γ := by
    refine isInducing_graph.continuous_iff.2 ?_
    simp only [Function.comp_def, graph_smul]
    have hρ :=
      ((Representation.externalPi fun α : A ↦ α.val.2.ρ).toContinuousLinearEquiv γ).continuous
    exact (continuous_pi fun l ↦ (continuous_apply _).comp
      (continuous_fst.comp continuous_graph)).prodMk
      ((continuous_id.prodMap (continuous_id.prodMap hρ)).nonemptyCompacts_map.comp
        (continuous_snd.comp continuous_graph))

end markedThickenedModuli

namespace MarkedThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {r' : ℕ}

variable {ι : Type*} {l : Filter ι}

open Filter Topology

/-- **Converging classes have converging graphs.** If the classes of the marked thickened
trajectories `xs i` tend to the class of `x` in `markedThickenedModuli`, then the graphs of the
`xs i` tend to the graph of `x`. -/
theorem tendsto_graph_of_tendsto_mk {xs : ι → MarkedThickenedTrajectory σ p q β h 𝔰 A r'}
    {x : MarkedThickenedTrajectory σ p q β h 𝔰 A r'}
    (hx : Tendsto (fun i ↦ Groupoid.IsoClasses.mk (xs i)) l (𝓝 (Groupoid.IsoClasses.mk x))) :
    Tendsto (fun i ↦ (xs i).graph) l (𝓝 x.graph) := by
  simpa only [Function.comp_def, markedThickenedModuli.graph_mk] using
    (continuous_snd.tendsto _).comp ((markedThickenedModuli.continuous_graph.tendsto _).comp hx)

/-- **Converging classes have converging graphs of marked pre-trajectories.** If the classes of
the marked thickened trajectories `xs i` tend to the class of `x` in `markedThickenedModuli`, then
the graphs of the marked pre-trajectories of the `xs i` tend to that of `x`
(`graph_map_fst_snd_fst`). -/
theorem tendsto_graph_toMarkedPreTrajectory_of_tendsto_mk
    {xs : ι → MarkedThickenedTrajectory σ p q β h 𝔰 A r'}
    {x : MarkedThickenedTrajectory σ p q β h 𝔰 A r'}
    (hx : Tendsto (fun i ↦ Groupoid.IsoClasses.mk (xs i)) l (𝓝 (Groupoid.IsoClasses.mk x))) :
    Tendsto (fun i ↦ (xs i).toMarkedPreTrajectory.graph) l (𝓝 x.toMarkedPreTrajectory.graph) := by
  simpa only [Function.comp_def, graph_map_fst_snd_fst] using
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).nonemptyCompacts_map.tendsto
      _).comp (tendsto_graph_of_tendsto_mk hx)

end MarkedThickenedTrajectory

/-! ### The Gromov topology on the thickened spaces -/

namespace thickenedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

/-- **The Gromov topology on the thickened space**: the finest topology for which forgetting the
marks is continuous on the classes of marked thickened trajectories with `r'` extra marks, for
every `r'`. A set is open exactly when its preimage in each of these spaces is open
(`isOpen_thickenedModuli_iff`). The space with `r' = 0` is empty, since a marked thickened
trajectory has at least one extra mark, so only `1 ≤ r'` counts.

Milestone: *Gromov topology on the space of Floer trajectories* (`96N76`, `4YYDM@2`), the
topology on the thickened spaces. -/
instance instTopologicalSpace : TopologicalSpace (thickenedModuli σ p q β h 𝔰 A) :=
  ⨆ r', .coinduced (forgetMarks r') inferInstance

/-- The Gromov topology on a thickened space is the supremum over `r'` of the topologies
coinduced by forgetting the marks. -/
theorem topologicalSpace_def :
    (instTopologicalSpace : TopologicalSpace (thickenedModuli σ p q β h 𝔰 A)) =
      ⨆ r', .coinduced (forgetMarks r') inferInstance :=
  (rfl)

end thickenedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

/-- **Open sets of the Gromov topology on a thickened space.** A set of classes of thickened
trajectories is open exactly when, for every `r'`, its preimage under forgetting the marks is open
in the space of classes of marked thickened trajectories with `r'` extra marks. -/
theorem isOpen_thickenedModuli_iff {s : Set (thickenedModuli σ p q β h 𝔰 A)} :
    IsOpen s ↔ ∀ r', IsOpen (thickenedModuli.forgetMarks r' ⁻¹' s) :=
  isOpen_iff_of_eq_iSup_coinduced thickenedModuli.topologicalSpace_def

/-- **Continuous maps out of the Gromov topology on a thickened space.** A map out of a thickened
space is continuous exactly when, for every `r'`, its composite with forgetting the marks is
continuous on the space of classes of marked thickened trajectories with `r'` extra marks. -/
theorem continuous_thickenedModuli_iff {Y : Type*} [TopologicalSpace Y]
    {g : thickenedModuli σ p q β h 𝔰 A → Y} :
    Continuous g ↔ ∀ r', Continuous (g ∘ thickenedModuli.forgetMarks r') :=
  continuous_iff_of_eq_iSup_coinduced thickenedModuli.topologicalSpace_def

/-- Forgetting the marks is continuous for the Gromov topologies. -/
@[fun_prop]
theorem thickenedModuli.continuous_forgetMarks (r' : ℕ) :
    Continuous (forgetMarks r' : markedThickenedModuli σ p q β h 𝔰 A r' →
      thickenedModuli σ p q β h 𝔰 A) :=
  continuous_of_eq_iSup_coinduced thickenedModuli.topologicalSpace_def r'

/-- **Closed sets of the Gromov topology on a thickened space.** A set of classes of thickened
trajectories is closed exactly when, for every `r'`, its preimage under forgetting the marks is
closed in the space of classes of marked thickened trajectories with `r'` extra marks. -/
theorem isClosed_thickenedModuli_iff {s : Set (thickenedModuli σ p q β h 𝔰 A)} :
    IsClosed s ↔ ∀ r', IsClosed (thickenedModuli.forgetMarks r' ⁻¹' s) :=
  isClosed_iff_of_eq_iSup_coinduced thickenedModuli.topologicalSpace_def

/-- **Continuous maps out of a closed set of a thickened space.** On a closed set `s` of classes
of thickened trajectories, with the subspace topology, a map is continuous exactly when, for every
`r'`, its composite with forgetting the marks is continuous on the preimage of `s` in the space of
classes of marked thickened trajectories with `r'` extra marks.
This is `IsClosed.continuous_iff_of_eq_iSup_coinduced` for the maps `forgetMarks r'`. -/
theorem continuous_thickenedModuli_subtype_iff {s : Set (thickenedModuli σ p q β h 𝔰 A)}
    (hs : IsClosed s) {Y : Type*} [TopologicalSpace Y] {g : s → Y} :
    Continuous g ↔ ∀ r', Continuous (g ∘ s.restrictPreimage (thickenedModuli.forgetMarks r')) :=
  hs.continuous_iff_of_eq_iSup_coinduced thickenedModuli.topologicalSpace_def

end SymplecticGeometry.Floer

end
