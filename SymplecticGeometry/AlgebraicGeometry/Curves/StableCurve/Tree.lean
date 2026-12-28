/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Perfect
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Connected
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Moduli
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ExtraMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Graph.Serre.Leaf
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Logic.Embedding.Option
import TauCeti.AlgebraicGeometry.Curves.NodalGluing.ComponentCount
import TauCeti.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

/-!
# Trees of spheres

A genus-zero nodal curve with marked points labelled by `L` is presented here by Tau Ceti's
gluing data with every normalization component the Riemann sphere `OnePoint ℂ`: a
`TreeCurve L` has a finite type `V` of components, a finite type `Flag` of nodes, the points of
the components that each node glues (`TauCeti.NodalGluing.FlagPairData`), pairwise distinct
marks away from the nodes (`TauCeti.NodalGluing.Marking`), and the condition that the Serre graph
of the components and nodes is a tree. The glued curve of a tree curve is connected.

A tree curve is stable when the dual graph of its components, all of genus zero, is stable in Tau
Ceti's sense; this says that every component carries at least three special points, nodes and
marks together (`TreeCurve.isStable_iff_forall_two_lt_encard`), and it is equivalent to the
finiteness of the group of automorphisms that fix every mark
(`TreeCurve.isStable_iff_finite_ordered`), and to its triviality
(`TreeCurve.isStable_iff_subsingleton_ordered`): on a stable tree, an automorphism fixing every
mark fixes every component and every node branch, so on each component it is a biholomorphism of
the sphere fixing three points, which is the identity. A tree of spheres has arithmetic genus
`0`. A stable tree has at least three labels (`TreeCurve.three_le_card_of_isStable`).

An isomorphism of tree curves, `TreeCurve.Iso`, is a biholomorphism of the normalizations that
matches the nodes and carries the mark of each label to the mark of the same label. It is Tau
Ceti's `TauCeti.NodalGluing.AuxiliaryIso` for marks labelled by `L ⊕ PEmpty`, with no auxiliary
labels, so identities, inverses and composites are Tau Ceti's `AuxiliaryIso.refl`,
`AuxiliaryIso.symm` and `AuxiliaryIso.trans`. They make isomorphism an equivalence relation on
the stable trees, `TreeCurve.isoSetoid`. Between stable trees there is at most one isomorphism
(`TreeCurve.Iso.subsingleton_of_isStable`), since two of them differ by an automorphism fixing
every label.

A configuration `p : L ↪ OnePoint ℂ` of distinct points gives the tree curve `TreeCurve.ofConfig p`
with one component and no node, which is stable exactly when `L` has at least three elements;
then the identity is its only automorphism fixing every mark.

For components `u ≠ w`, `TreeCurve.flagPointToward u w` is the flag point on `u` of the branch
`TreeCurve.dartToward` out of `u`, which starts the path in the tree from `u` to `w`: the branch
crossed from `u` to `w` as in `TauCeti.SerreGraph.Crosses`. A point `x` of the glued curve
projects onto a component `v`, `TreeCurve.pointTowardPoint v x`: to its position on `v` when it
lies on `v`, and otherwise to the flag point on `v` toward a component that it lies on. At a node
both ends give the same value, since the flag point on either end toward the other is the point of
the node on it. These projections determine the point
(`TreeCurve.eq_of_forall_pointTowardPoint_eq`): a point on `w` that projects onto `w` as a point
on `u ≠ w` does is the node of the branch out of `w` toward `u`, and the other end of that node is
one step closer to `u`. For a label `i`, `TreeCurve.pointToward v i` is the projection of the mark
of `i` onto `v`. Each special point of `v` is a flag point toward another component or the
projection of a mark onto it
(`TreeCurve.exists_flagPointToward_eq_or_exists_pointToward_eq`). Onto a
component that lies between the components of two marks, the projections of these marks are
distinct, so onto the median of the components of three marks
(`TauCeti.SerreGraph.IsTree.existsUnique_isBetween`) the three projections are pairwise distinct.
The flag points depend only on the gluing data, so a new marking `m` of the same components and
nodes, `TreeCurve.withMarking C m`, keeps them, and its projections are computed from the points
of `m` and the flag points of `C`. Extra marks, through any finite set of points of the
normalization that are neither flag points nor marks, make a tree of spheres stable
(`TreeCurve.exists_marking_isStable_subset_range`): three new marks on every component are enough.

The cross ratio `TreeCurve.crossRatios C q` of a quadruple `q` of distinct labels is the extended
cross ratio `OnePoint.crossRatioExtend` of the four projections onto a component on which at least
three of them are distinct: the cross ratio where the first three are distinct, and the limit
`OnePoint.crossRatioOfPair` at a coincidence among them. It does not depend on the component.
For two components `v ≠ w`, let `e` be the branch out of `v` towards `w` and `f` the branch out of
`w` towards `v`. Every mark projects onto `v` at the flag point of `e` or onto `w` at the flag
point of `f` (`SymplecticGeometry.StableCurve.TreeCurve.pointToward_eq_flagPoint_or`), and
`OnePoint.crossRatioExtend_eq_of_forall_or` gives the equality. On the curve of a configuration,
the cross ratios are those of the configuration.

A quadruple of labels of one tree of spheres has the same cross ratio as a quadruple of labels of
another as soon as there is a map of components along which the projections of their marks agree
up to an element of `PGL(2, ℂ)` on each component: compute both cross ratios on corresponding
components. The two quadruples need not come from an embedding of labels: forgetting marks,
contracting a tail, isomorphisms and clutching all follow from this one comparison.

An isomorphism `e : C.Iso C'` carries each component `v` onto the component
`e.toIso.vertexEquiv v` by a biholomorphism of the sphere
(`TauCeti.NodalGluing.Iso.componentDiffeomorph`), and the paths in the two trees correspond
(`TauCeti.NodalGluing.Iso.crosses_branchEquiv_iff`). So it carries the projections of the points
of the glued curve onto `v`, and in particular those of the marks, to the projections of their
images onto the image of `v`. Every biholomorphism of the sphere is a Möbius
transformation (`Diffeomorph.exists_coe_eq_smul`), which does not change `crossRatioExtend`
(`OnePoint.crossRatioExtend_smul`), so isomorphic trees of spheres have the same cross ratios by
the previous paragraph.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve`: trees of spheres with marks labelled by `L`.
* `SymplecticGeometry.StableCurve.TreeCurve.IsStable`: stability of a tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso`: isomorphisms of trees of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.isoSetoid`: isomorphism of stable trees of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.ofConfig`: the curve of a configuration of points.
* `SymplecticGeometry.StableCurve.TreeCurve.withMarking`: a tree of spheres with another marking
  of the same gluing data.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_marking_isStable_subset_range`: extra marks,
  through a given finite set of points that are neither flag points nor marks, with which a tree
  of spheres is stable.
* `SymplecticGeometry.StableCurve.TreeCurve.dartToward`: the branch out of a component toward
  another.
* `SymplecticGeometry.StableCurve.TreeCurve.pointTowardPoint`: the projection of a point of the
  glued curve onto a component.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward`: the projection of a mark onto a
  component.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios`: the cross ratios of a tree of spheres.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.isStable_iff_forall_two_lt_encard`: stability is the
  condition that every component has at least three special points.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_iff_finite_ordered`: stability is the
  finiteness of the automorphisms that fix every label.
* `SymplecticGeometry.StableCurve.TreeCurve.subsingleton_ordered_of_isStable`,
  `SymplecticGeometry.StableCurve.TreeCurve.isStable_iff_subsingleton_ordered`: stability is the
  condition that the identity is the only automorphism fixing every label.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.subsingleton_of_isStable`: there is at most one
  isomorphism from a stable tree of spheres to another tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.gluedCurveHomeomorph_mk_marking_point`: the map
  of glued curves of an isomorphism carries each mark to the mark with the same label.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.isStable_iff`: isomorphic trees of spheres are
  stable together.
* `SymplecticGeometry.StableCurve.TreeCurve.arithmeticGenus_dualGraph`: a tree of spheres has
  arithmetic genus `0`.
* `SymplecticGeometry.StableCurve.TreeCurve.isClosedEmbedding_mk_sigmaMk`: the sphere of each
  component of a tree of spheres embeds in its glued curve as a closed subset;
  `SymplecticGeometry.StableCurve.TreeCurve.eq_of_forall_mk_sigmaMk_eq`: two components whose
  spheres have the same image point by point are equal.
* `SymplecticGeometry.StableCurve.TreeCurve.three_le_card_of_isStable`: a stable tree has at
  least three labels.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_ofConfig_iff`: the curve of a configuration
  is stable exactly when there are at least three labels.
* `SymplecticGeometry.StableCurve.TreeCurve.subsingleton_ordered_ofConfig`: the curve of a
  configuration of at least three points has no automorphism fixing every mark but the identity.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_eq_flagPoint_iff`: the projection of a mark
  onto a component is the flag point of a branch exactly when the path towards the mark uses it.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPointToward_eq_apply_flagPointToward`: if a
  map of branches into another tree sends each branch out of `u` toward `w` to a branch out of `u'`
  toward `w'`, and its flag point to the new one's up to a map `h` of positions, then `h` carries
  the flag point on `u` toward `w` to the flag point on `u'` toward `w'`.
* `SymplecticGeometry.StableCurve.TreeCurve.isBetween_iff_flagPointToward_ne`: a component lies
  between two others exactly when its flag points toward them differ.
* `TreeCurve.exists_flagPointToward_eq_and_forall_flagPointToward_eq`:
  the components beyond a branch out of `v` include one with a single node, whose flag points
  toward all other components agree.
* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_forall_pointTowardPoint_eq`: a point of the
  glued curve is determined by its projections onto the components.
* `SymplecticGeometry.StableCurve.TreeCurve.three_le_encard_specialPoints_of_injective_pointToward`:
  a component onto which three marks project to pairwise distinct points has at least three
  special points.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_ne_of_isBetween`: projections onto a
  component between two marks are distinct.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_fst_ne`: distinct marks project to
  distinct points of the component of the first.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_injOn_compl_pointToward`: for four marks, there
  is a component onto which the projections of the first three are pairwise distinct.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_eq_flagPoint_or`: for two components
  `v ≠ w`, every mark projects onto `v` at the flag point of the branch towards `w`, or onto `w` at
  the flag point of the branch towards `v`.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_crossRatioExtend`: the cross ratios
  can be computed on any component on which three of the four projections are distinct.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_ofConfig`: the cross ratios of the curve
  of a configuration are those of the configuration.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_of_pointToward_eq_smul`: a quadruple
  of labels of one tree of spheres and a quadruple of labels of another have the same cross ratio
  when their projections agree up to Möbius transformations along a map of components.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_of_pointToward_eq`: the same when the
  projections agree; each step of forgetting marks keeps the cross ratios by this lemma.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.flagPointToward_vertexEquiv`: an isomorphism carries
  the flag point on a component toward another to the flag point on its image toward the image.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.pointTowardPoint_vertexEquiv`: an isomorphism
  carries the projections of the points of the glued curve onto a component to the projections of
  their images onto its image.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.pointToward_vertexEquiv`: an isomorphism carries
  the projections of the marks onto a component to their projections onto its image.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_of_iso`: isomorphic trees of spheres
  have the same cross ratios.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry.StableCurve

universe u

/-- **A tree of spheres with marks labelled by `L`.** It has a finite type `V` of components,
each a copy of the Riemann sphere `OnePoint ℂ`, a finite type `Flag` of nodes with the points of
the components that each node glues, pairwise distinct marks labelled by `L` that are not node
points, and the Serre graph of components and nodes is a tree. -/
structure TreeCurve (L : Type u) where
  /-- The components. -/
  V : Type
  /-- The nodes. -/
  Flag : Type
  /-- There are finitely many components. -/
  [fintypeV : Fintype V]
  /-- Equality of components is decidable. -/
  [decidableEqV : DecidableEq V]
  /-- There are finitely many nodes. -/
  [fintypeFlag : Fintype Flag]
  /-- Equality of nodes is decidable. -/
  [decidableEqFlag : DecidableEq Flag]
  /-- The gluing data: the two points that each node identifies. -/
  data : FlagPairData V Flag (fun _ ↦ OnePoint ℂ)
  /-- The marks. -/
  marking : Marking data L
  /-- The components and nodes form a tree. -/
  isTree : (serreGraph data).IsTree

namespace TreeCurve

attribute [instance] fintypeV decidableEqV fintypeFlag decidableEqFlag

variable {L : Type u} (C : TreeCurve L)

instance : Nonempty C.V :=
  ((serreGraph C.data).connected_iff.1 C.isTree.connected).1

/-- The glued curve of a tree of spheres is connected. -/
instance : ConnectedSpace (GluedCurve C.data) :=
  connectedSpace_gluedCurve_of_connected C.isTree.connected

/-! ### The components of a tree of spheres -/

section Components

variable {C}

/-- In a tree of spheres no node joins a component to itself. -/
theorem data_fst_ne_data_snd (f : C.Flag) : C.data.fst f ≠ C.data.snd f := by
  have h := C.isTree.isAcyclic.src_ne_tgt (f, false)
  rwa [serreGraph_src_false, serreGraph_tgt_false] at h

variable (C) in
/-- **A component of a tree of spheres embeds in its glued curve**, as a closed subset. -/
theorem isClosedEmbedding_mk_sigmaMk (w : C.V) :
    Topology.IsClosedEmbedding
      fun z : OnePoint ℂ ↦ (Quotient.mk _ ⟨w, z⟩ : GluedCurve C.data) :=
  NodalGluing.isClosedEmbedding_mk_sigmaMk (d := C.data) w fun f h ↦
    h ▸ (data_fst_ne_data_snd f).symm

/-- The glued curve of a tree of spheres has two distinct points: those of `0` and `∞` on the
sphere of any component. Being connected and `T1`, it is then a perfect space, in which the
complement of a finite set is dense. -/
instance : Nontrivial (GluedCurve C.data) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty C.V)
  exact ⟨⟨_, _, (C.isClosedEmbedding_mk_sigmaMk w).injective.ne (OnePoint.coe_ne_infty (0 : ℂ))⟩⟩

/-- The glued curve of a tree of spheres has no isolated points, being connected, `T1` and
nontrivial. Declared as an instance so that instance search finds it directly on large terms. -/
instance : PerfectSpace (GluedCurve C.data) := inferInstance

/-- No sphere of a tree of spheres collapses to a single point in its glued curve. -/
theorem not_forall_mk_sigmaMk_eq (w : C.V) (x : GluedCurve C.data) :
    ¬ ∀ z : OnePoint ℂ, (Quotient.mk _ ⟨w, z⟩ : GluedCurve C.data) = x := fun h ↦
  OnePoint.coe_ne_infty 0
    ((C.isClosedEmbedding_mk_sigmaMk w).injective ((h _).trans (h OnePoint.infty).symm))

/-- Two components of a tree of spheres whose spheres have the same image in the glued curve, point
by point, are equal. -/
theorem eq_of_forall_mk_sigmaMk_eq {v w : C.V}
    (h : ∀ z : OnePoint ℂ, (Quotient.mk _ ⟨v, z⟩ : GluedCurve C.data) = Quotient.mk _ ⟨w, z⟩) :
    v = w := by
  by_contra hvw
  -- Otherwise every point of the sphere of `v` would be a flag point.
  refine Set.infinite_univ (α := OnePoint ℂ) (((flagPointSet_finite C.data).preimage
    (sigma_mk_injective (i := v)).injOn).subset fun z _ ↦ ?_)
  rcases eq_or_mem_flagPointSet_of_gluedRel C.data
    ((gluedRelSetoid_r _ _ _).1 (Quotient.exact (h z))) with h | h
  exacts [(hvw (Sigma.mk.inj h).1).elim, h.1]

end Components

/-! ### Marks with no auxiliary labels -/

/-- The marks of `C` relabelled by `L ⊕ PEmpty`, as marks with no auxiliary labels in the sense of
Tau Ceti's `TauCeti.NodalGluing.AuxiliaryIso`. -/
def markingSumEmpty : Marking C.data (L ⊕ PEmpty.{1}) :=
  C.marking.reindex (Equiv.sumEmpty L PEmpty).toEmbedding

/-- The mark of `inl l` is the mark of `l`. -/
@[simp]
theorem markingSumEmpty_point_inl (l : L) :
    C.markingSumEmpty.point (.inl l) = C.marking.point l := by
  rw [markingSumEmpty, Marking.point_reindex, Equiv.coe_toEmbedding, Equiv.sumEmpty_apply_inl]

/-- Relabelling by `L ⊕ PEmpty` does not change the special points. -/
@[simp]
theorem specialPoints_markingSumEmpty (v : C.V) :
    C.markingSumEmpty.specialPoints v = C.marking.specialPoints v := by
  rw [markingSumEmpty, Marking.specialPoints_reindex]

/-! ### Stability -/

/-- **Stability of a tree of spheres**: the dual graph of the curve, every component having genus
zero, is stable, that is, every component has positive log-canonical degree. -/
def IsStable [Fintype L] : Prop :=
  (dualGraph (fun _ ↦ 0) C.marking).IsStable

/-- A tree of spheres is stable exactly when its dual graph, with every genus zero, is stable. -/
theorem isStable_def [Fintype L] : C.IsStable ↔ (dualGraph (fun _ ↦ 0) C.marking).IsStable :=
  .rfl

/-- A tree of spheres is stable exactly when every component carries at least three special
points, nodes and marks together. -/
theorem isStable_iff_forall_two_lt_encard [Fintype L] :
    C.IsStable ↔ ∀ v, 2 < (C.marking.specialPoints v).encard := by
  rw [IsStable, isStable_dualGraph_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← Marking.specialPoints_def, ← (C.marking.finite_specialPoints v).cast_ncard_eq]
  simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.ofNat_lt_cast]
  omega

/-- **Stability is finiteness of automorphisms.** A tree of spheres is stable exactly when the
group of its automorphisms that fix every mark is finite. -/
theorem isStable_iff_finite_ordered [Fintype L] :
    C.IsStable ↔ Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.markingSumEmpty) := by
  rw [AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard (by simp)
    (fun _ ↦ Diffeomorph.refl _ _ _), isStable_iff_forall_two_lt_encard]
  simp only [specialPoints_markingSumEmpty]

/-- **A tree of spheres has arithmetic genus zero**: its dual graph, every component having genus
zero, has arithmetic genus `0`. -/
theorem arithmeticGenus_dualGraph :
    (dualGraph (fun _ ↦ 0) C.marking).arithmeticGenus = 0 := by
  have h1 := arithmeticGenus_dualGraph_add_card (fun _ ↦ 0) C.marking
  have h2 := natCard_add_one_of_isTree C.isTree
  rw [nodeSet_eq_range_nodeOfFlag, ncard_range_of_injective (nodeOfFlag_injective _)] at h1
  simp only [Finset.sum_const_zero, Nat.card_eq_fintype_card] at h1 h2
  omega

/-- **A stable tree of spheres has at least three labels.** This is the stable range of a stable
dual graph of genus zero. -/
theorem three_le_card_of_isStable [Fintype L] (hC : C.IsStable) : 3 ≤ Fintype.card L := by
  have h := hC.two_mul_arithmeticGenus_sub_two_add_card_pos
  rw [C.arithmeticGenus_dualGraph] at h
  omega

/-- **A stable tree of spheres is rigid.** The identity is the only automorphism of a stable tree
of spheres that fixes every mark. -/
theorem subsingleton_ordered_of_isStable [Fintype L] (hC : C.IsStable) :
    Subsingleton (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.markingSumEmpty) := by
  have : Nonempty L := Fintype.card_pos_iff.1 (by grind [three_le_card_of_isStable C hC])
  exact AuxiliaryAut.subsingleton_ordered_of_isTree (by simp) (fun _ ↦ Diffeomorph.refl _ _ _)
    C.isTree fun v ↦ (specialPoints_markingSumEmpty C v).symm ▸
      (isStable_iff_forall_two_lt_encard C).1 hC v

/-- **Stability is triviality of automorphisms.** A tree of spheres is stable exactly when the
identity is its only automorphism that fixes every mark. -/
theorem isStable_iff_subsingleton_ordered [Fintype L] :
    C.IsStable ↔ Subsingleton (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.markingSumEmpty) :=
  ⟨C.subsingleton_ordered_of_isStable, fun _ ↦ C.isStable_iff_finite_ordered.2 inferInstance⟩

/-! ### Isomorphisms -/

/-- **An isomorphism of trees of spheres** `C ≅ C'`: a biholomorphism of the normalizations that
carries the two points of each node of `C` to the two points of a node of `C'` and the mark of
each label to the mark of the same label. It is Tau Ceti's `AuxiliaryIso` with no auxiliary
labels, whose `refl`, `symm` and `trans` give identities, inverses and composites. -/
abbrev Iso (C C' : TreeCurve L) : Type :=
  AuxiliaryIso 𝓘(ℂ) ∞ C.markingSumEmpty C'.markingSumEmpty

variable {C} {C' : TreeCurve L}

/-- An isomorphism of tree curves built from an isomorphism of the nodal curves that carries the
mark of each label to the mark of the same label. -/
def Iso.mk' (f : NodalGluing.Iso 𝓘(ℂ) ∞ C.data C'.data)
    (hf : ∀ l, f (C.marking.point l) = C'.marking.point l) : C.Iso C' :=
  AuxiliaryIso.ofIsEmpty f fun l ↦ by simp only [markingSumEmpty_point_inl, hf]

/-- The isomorphism built from `f` acts as `f`. -/
@[simp]
theorem Iso.coe_mk' (f : NodalGluing.Iso 𝓘(ℂ) ∞ C.data C'.data)
    (hf : ∀ l, f (C.marking.point l) = C'.marking.point l) : ⇑(Iso.mk' f hf) = f :=
  AuxiliaryIso.coe_ofIsEmpty ..

/-- The underlying isomorphism of nodal curves of the isomorphism built from `f` is `f`. -/
@[simp]
theorem Iso.toIso_mk' (f : NodalGluing.Iso 𝓘(ℂ) ∞ C.data C'.data)
    (hf : ∀ l, f (C.marking.point l) = C'.marking.point l) : (Iso.mk' f hf).toIso = f :=
  AuxiliaryIso.toIso_ofIsEmpty ..

/-- An isomorphism carries the mark of each label to the mark of the same label. -/
@[simp]
theorem Iso.apply_point (e : C.Iso C') (l : L) : e (C.marking.point l) = C'.marking.point l := by
  simpa only [markingSumEmpty_point_inl] using e.apply_inl l

/-- An isomorphism carries the component of the mark of each label to the component of the mark
of the same label. -/
@[simp]
theorem Iso.vertexEquiv_fst_point (e : C.Iso C') (l : L) :
    e.toIso.vertexEquiv (C.marking.point l).1 = (C'.marking.point l).1 := by
  rw [← NodalGluing.Iso.fst_apply, AuxiliaryIso.coe_toIso, Iso.apply_point]

/-- The map of glued curves of an isomorphism sends the point of the mark of each label to the
point of the mark of the same label. -/
theorem Iso.gluedCurveHomeomorph_mk_marking_point (e : C.Iso C') (l : L) :
    e.toIso.gluedCurveHomeomorph (Quotient.mk _ (C.marking.point l)) =
      Quotient.mk _ (C'.marking.point l) := by
  rw [NodalGluing.Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso, Iso.apply_point]

/-- **Isomorphisms of stable trees of spheres are unique.** If `C` is stable, there is at most one
isomorphism `C ≅ C'`: two of them differ by an automorphism of `C` that fixes every mark, which
is the identity (`subsingleton_ordered_of_isStable`). -/
theorem Iso.subsingleton_of_isStable [Fintype L] (hC : C.IsStable) : Subsingleton (C.Iso C') := by
  have := C.subsingleton_ordered_of_isStable hC
  infer_instance

/-- **Isomorphic trees of spheres are stable together.** An isomorphism `C ≅ C'` induces an
isomorphism of their dual graphs (Tau Ceti's `TauCeti.NodalGluing.Iso.toDualGraphIso`). -/
theorem Iso.isStable_iff [Fintype L] (e : C.Iso C') : C.IsStable ↔ C'.IsStable := by
  rw [isStable_def, isStable_def]
  exact (e.toIso.toDualGraphIso (g := fun _ ↦ 0) (g' := fun _ ↦ 0) (fun _ ↦ rfl) fun l ↦ by
    rw [AuxiliaryIso.coe_toIso, Iso.apply_point]).isStable_iff

variable (L) in
/-- **Isomorphism of stable trees of spheres**, as a setoid on the stable trees with marks labelled
by `L`: two of them are related when there is an isomorphism between them. -/
def isoSetoid [Fintype L] : Setoid {C : TreeCurve L // C.IsStable} where
  r C C' := Nonempty (C.val.Iso C'.val)
  iseqv := ⟨fun _ ↦ ⟨AuxiliaryIso.refl _ _ _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩

/-- Two stable trees of spheres are related by `isoSetoid` exactly when they are isomorphic. -/
theorem isoSetoid_apply [Fintype L] {C C' : {C : TreeCurve L // C.IsStable}} :
    isoSetoid L C C' ↔ Nonempty (C.val.Iso C'.val) :=
  Iff.rfl

/-! ### Curves with one component -/

/-- **The tree of spheres of a configuration.** For distinct points `p : L ↪ OnePoint ℂ`, the curve
with one component, no node, and the mark of `l` at `p l`. -/
def ofConfig (p : L ↪ OnePoint ℂ) : TreeCurve L where
  V := Unit
  Flag := Empty
  data := default
  marking :=
    { point l := ⟨(), p l⟩
      point_injective _ _ h := p.injective (eq_of_heq (Sigma.mk.inj h).2)
      point_notMem_flagPointSet _ := by simp }
  isTree := isTree_serreGraph_iff_of_isEmpty.2 ⟨inferInstance, inferInstance⟩

variable (p : L ↪ OnePoint ℂ)

/-- The curve of a configuration has no node. -/
instance : IsEmpty (ofConfig p).Flag :=
  inferInstanceAs (IsEmpty Empty)

/-- The curve of a configuration has one component. -/
instance : Unique (ofConfig p).V :=
  inferInstanceAs (Unique Unit)

/-- The mark of `l` on the curve of a configuration is `p l`, on its only component. -/
@[simp]
theorem marking_point_ofConfig (l : L) :
    (ofConfig p).marking.point l = ⟨default, p l⟩ :=
  (rfl)

/-- The special points of the component of the curve of a configuration are its points. -/
@[simp]
theorem specialPoints_ofConfig (v : (ofConfig p).V) :
    (ofConfig p).marking.specialPoints v = range p := by
  ext x
  rw [Marking.mem_specialPoints_iff]
  refine ⟨?_, fun ⟨l, hl⟩ ↦ Or.inr ⟨l, Sigma.ext (Subsingleton.elim _ _) (heq_of_eq hl)⟩⟩
  rintro (h | ⟨l, hl⟩)
  · simp at h
  · exact ⟨l, eq_of_heq (Sigma.mk.inj hl).2⟩

/-- **The curve of a configuration is stable exactly when there are at least three labels.** -/
theorem isStable_ofConfig_iff [Fintype L] : (ofConfig p).IsStable ↔ 3 ≤ Fintype.card L := by
  rw [isStable_iff_forall_two_lt_encard]
  simp only [specialPoints_ofConfig, p.injective.encard_range, ENat.card_eq_coe_fintype_card,
    Nat.ofNat_lt_cast, forall_const]
  omega

/-- The curve of a configuration of at least three points is stable. -/
theorem isStable_ofConfig [Fintype L] (h : 3 ≤ Fintype.card L) : (ofConfig p).IsStable :=
  (isStable_ofConfig_iff p).2 h

/-- **The curve of a configuration of at least three points has no automorphism but the
identity** that fixes every mark. -/
theorem subsingleton_ordered_ofConfig [Fintype L] (h : 3 ≤ Fintype.card L) :
    Subsingleton (AuxiliaryAut.ordered 𝓘(ℂ) ∞ (ofConfig p).markingSumEmpty) :=
  subsingleton_ordered_of_isStable _ (isStable_ofConfig p h)

/-! ### Another marking of a tree of spheres -/

section WithMarking

variable {L' : Type*} (m : Marking C.data L')

/-- **A tree of spheres with another marking.** For marks `m` labelled by `L'` on the gluing data
of `C`, the tree of spheres with the components, nodes and gluing data of `C` and the marks `m`.
It is reducible so that its components and nodes are seen to be those of `C`, also by
instances. -/
abbrev withMarking : TreeCurve L' where
  V := C.V
  Flag := C.Flag
  data := C.data
  marking := m
  isTree := C.isTree

/-- The tree with another marking has the gluing data of `C`. -/
theorem data_withMarking : (C.withMarking m).data = C.data :=
  (rfl)

/-- The marks of the tree with the marking `m` are `m`. -/
theorem marking_withMarking : (C.withMarking m).marking = m :=
  (rfl)

end WithMarking

/-- **Marking a tree of spheres stably, through given points.** For a finite set `S` of points of
the normalization of a tree of spheres `C`, none of them a flag point or a mark of `C`, there are
`r` extra marks, labelled through `Sum.inr`, among which every point of `S` is one, which together
with the marks of `C`, labelled through `Sum.inl`, make `C` a stable tree of spheres: three new
marks on every component are enough. -/
theorem exists_marking_isStable_subset_range [Fintype L] {S : Set (Σ _ : C.V, OnePoint ℂ)}
    (hS : S.Finite) (hSm : ∀ x ∈ S, x ∉ flagPointSet C.data ∧ ∀ l, x ≠ C.marking.point l) :
    ∃ (r : ℕ) (m : Marking C.data (L ⊕ Fin r)),
      (∀ l, m.point (.inl l) = C.marking.point l) ∧
        S ⊆ range (fun j ↦ m.point (.inr j)) ∧ (C.withMarking m).IsStable := by
  obtain ⟨r, m, hm, hSr, h3⟩ :=
    C.marking.exists_reindex_inl_eq_subset_range_le_encard_specialPoints hS hSm 3
  refine ⟨r, m, fun l ↦ ?_, hSr, (isStable_iff_forall_two_lt_encard _).2 fun v ↦
    lt_of_lt_of_le (by norm_num) (h3 v)⟩
  rw [← hm, Marking.point_reindex, Function.Embedding.inl_apply]

/-! ### Projections of the marks onto the components -/

section PointToward

/-- A component `u` other than `w` is the source of a branch on the path in the tree from `u` to
`w`. -/
theorem exists_crosses_of_ne {u w : C.V} (h : u ≠ w) :
    ∃ e, (serreGraph C.data).src e = u ∧ (serreGraph C.data).Crosses u w e := by
  obtain ⟨e, he, hs⟩ := SerreGraph.exists_crosses_of_isBetween
    (SerreGraph.isBetween_left (C.isTree.nonempty_path u w)) h
  exact ⟨e, hs, he⟩

variable (C) in
/-- **The branch toward a component.** For components `u ≠ w`, the branch out of `u` that starts
the path in the tree from `u` to `w` (`src_dartToward`, `crosses_dartToward`); there is only one
(`eq_dartToward`). -/
def dartToward {u w : C.V} (h : u ≠ w) : (serreGraph C.data).E :=
  (exists_crosses_of_ne h).choose

variable (C) in
/-- The definition of the branch toward a component. -/
theorem dartToward_def {u w : C.V} (h : u ≠ w) :
    C.dartToward h = (exists_crosses_of_ne h).choose :=
  (rfl)

/-- The branch toward `w` leaves `u`. -/
@[simp]
theorem src_dartToward {u w : C.V} (h : u ≠ w) : (serreGraph C.data).src (C.dartToward h) = u :=
  (exists_crosses_of_ne h).choose_spec.1

/-- The branch toward `w` lies on the path in the tree from `u` to `w`. -/
theorem crosses_dartToward {u w : C.V} (h : u ≠ w) :
    (serreGraph C.data).Crosses u w (C.dartToward h) :=
  (exists_crosses_of_ne h).choose_spec.2

/-- A branch out of `u` on the path in the tree from `u` to `w` is the branch toward `w`. -/
theorem eq_dartToward {u w : C.V} (h : u ≠ w) {e : (serreGraph C.data).E}
    (hs : (serreGraph C.data).src e = u) (he : (serreGraph C.data).Crosses u w e) :
    e = C.dartToward h :=
  C.isTree.isAcyclic.eq_of_crosses_of_src_eq he (crosses_dartToward h)
    (hs.trans (src_dartToward h).symm)

variable (C)

/-- **The flag point toward a component.** For two components `u ≠ w`, `C.flagPointToward u w`
is the flag point on `u` of the branch `C.dartToward` out of `u` that starts the path in the tree
from `u` to `w` (`flagPoint_dartToward`, `flagPointToward_eq_flagPoint_iff`). For `u = w` there is
no such branch, and its value `∞` carries no meaning. -/
def flagPointToward (u w : C.V) : OnePoint ℂ :=
  if h : u = w then OnePoint.infty else (flagPoint C.data (C.dartToward h)).2

/-- The definition of the flag point toward a component. -/
theorem flagPointToward_def (u w : C.V) : C.flagPointToward u w =
    if h : u = w then OnePoint.infty else (flagPoint C.data (C.dartToward h)).2 :=
  (rfl)

variable {C}

/-- The flag point of the branch toward `w` is the flag point on `u` toward `w`. -/
theorem flagPoint_dartToward {u w : C.V} (h : u ≠ w) :
    (flagPoint C.data (C.dartToward h)).2 = C.flagPointToward u w := by
  rw [flagPointToward_def, dite_eq_right h]

/-- The flag point of the branch toward `w` is the flag point on `u` toward `w`, as a point of the
component `u`. -/
theorem flagPoint_dartToward_eq_mk {u w : C.V} (h : u ≠ w) :
    flagPoint C.data (C.dartToward h) = ⟨u, C.flagPointToward u w⟩ := by
  rw [flagPoint_eq_mk_of_serreGraph_src_eq (src_dartToward h), flagPoint_dartToward h]

/-- If the branch `e` out of `u` lies on the path in the tree from `u` to `w`, the flag point on
`u` toward `w` is the flag point of `e`. -/
theorem flagPointToward_eq_flagPoint {u w : C.V} {e : (serreGraph C.data).E}
    (hu : (serreGraph C.data).src e = u) (he : (serreGraph C.data).Crosses u w e) :
    C.flagPointToward u w = (flagPoint C.data e).2 := by
  have huw : u ≠ w := by
    rintro rfl
    exact SerreGraph.not_crosses_self _ e he
  rw [← flagPoint_dartToward huw, ← eq_dartToward huw hu he]

/-- The target of the branch toward `w` lies between `u` and `w`. -/
theorem isBetween_tgt_dartToward {u w : C.V} (h : u ≠ w) :
    (serreGraph C.data).IsBetween u ((serreGraph C.data).tgt (C.dartToward h)) w :=
  (crosses_dartToward h).isBetween_tgt

/-- The target of the branch toward `w` is one step closer to `w` than `u` is. -/
theorem dist_tgt_dartToward {u w : C.V} (h : u ≠ w) :
    (serreGraph C.data).dist ((serreGraph C.data).tgt (C.dartToward h)) w + 1 =
      (serreGraph C.data).dist u w := by
  have h' := (crosses_dartToward h).dist_src_eq
  rw [src_dartToward] at h'
  exact h'.symm

/-- **The flag point toward a component is characterized by the path in the tree.** For
components `u ≠ w`, the flag point on `u` toward `w` is the flag point of a branch `e` out of `u`
exactly when `e` lies on the path in the tree from `u` to `w`. -/
theorem flagPointToward_eq_flagPoint_iff {u w : C.V} {e : (serreGraph C.data).E}
    (huw : u ≠ w) (hu : (serreGraph C.data).src e = u) :
    C.flagPointToward u w = (flagPoint C.data e).2 ↔ (serreGraph C.data).Crosses u w e := by
  refine ⟨fun h ↦ ?_, flagPointToward_eq_flagPoint hu⟩
  obtain rfl : C.dartToward huw = e := flagPoint_injective C.data <| by
    rw [flagPoint_dartToward_eq_mk huw, flagPoint_eq_mk_of_serreGraph_src_eq hu, h]
  exact crosses_dartToward huw

/-- **The flag point toward a component beyond another.** If a component `a ≠ x` lies between `x`
and `w`, the flag point on `x` toward `w` is the flag point on `x` toward `a`. -/
theorem flagPointToward_eq_of_isBetween {x a w : C.V} (hxa : x ≠ a)
    (h : (serreGraph C.data).IsBetween x a w) : C.flagPointToward x w = C.flagPointToward x a := by
  rw [← flagPoint_dartToward hxa, flagPointToward_eq_flagPoint (src_dartToward hxa)
    (h.crosses_of_crosses_left (crosses_dartToward hxa))]

/-- **Carrying the flag point toward a component to another tree.** Let `u ≠ w` be components of
`C` and `u'`, `w'` components of a tree `C'`. Suppose that a map `g` of branches sends each branch
out of `u` on the path from `u` to `w` to a branch out of `u'` on the path from `u'` to `w'`, whose
flag point is the image under `h` of the flag point of the original branch. Then the flag point on
`u'` toward `w'` is the image under `h` of the flag point on `u` toward `w`. -/
theorem flagPointToward_eq_apply_flagPointToward {L' : Type*} {C' : TreeCurve L'} {u w : C.V}
    {u' w' : C'.V} (huw : u ≠ w) (g : (serreGraph C.data).E → (serreGraph C'.data).E)
    (h : OnePoint ℂ → OnePoint ℂ)
    (hsrc : ∀ e, (serreGraph C.data).src e = u → (serreGraph C.data).Crosses u w e →
      (serreGraph C'.data).src (g e) = u')
    (hcr : ∀ e, (serreGraph C.data).src e = u → (serreGraph C.data).Crosses u w e →
      (serreGraph C'.data).Crosses u' w' (g e))
    (hfp : ∀ e, (serreGraph C.data).src e = u → (serreGraph C.data).Crosses u w e →
      (flagPoint C'.data (g e)).2 = h (flagPoint C.data e).2) :
    C'.flagPointToward u' w' = h (C.flagPointToward u w) := by
  have hs := src_dartToward huw
  have hc := crosses_dartToward huw
  rw [← flagPoint_dartToward huw, flagPointToward_eq_flagPoint (hsrc _ hs hc) (hcr _ hs hc),
    hfp _ hs hc]

/-- The flag point of a component toward itself is the junk value `∞`. -/
@[simp]
theorem flagPointToward_self (u : C.V) : C.flagPointToward u u = OnePoint.infty := by
  rw [flagPointToward_def, dite_eq_left rfl]

/-- **Betweenness read off from flag points.** A component `x`, other than `a` and `b`, lies
between `a` and `b` in the tree exactly when the flag points on `x` toward `a` and toward `b`
differ. -/
theorem isBetween_iff_flagPointToward_ne {a x b : C.V} (hxa : x ≠ a) (hxb : x ≠ b) :
    (serreGraph C.data).IsBetween a x b ↔ C.flagPointToward x a ≠ C.flagPointToward x b := by
  have hs := src_dartToward hxa
  rw [← flagPoint_dartToward hxa, ne_comm, Ne, flagPointToward_eq_flagPoint_iff hxb hs]
  exact C.isTree.isAcyclic.isBetween_iff_not_crosses hs (crosses_dartToward hxa)
    (C.isTree.nonempty_path x b)

/-- **A component away from a node sees both of its ends in the same direction.** For a component
`v` that is neither of the two components joined by the node `f`, the flag point on `v` toward
`C.data.snd f` is the flag point toward `C.data.fst f`. -/
theorem flagPointToward_data_snd_of_ne {v : C.V} {f : C.Flag} (hfst : v ≠ C.data.fst f)
    (hsnd : v ≠ C.data.snd f) :
    C.flagPointToward v (C.data.snd f) = C.flagPointToward v (C.data.fst f) := by
  by_contra h
  have hd := (serreGraph C.data).dist_src_tgt_le_one (f, false)
  rw [serreGraph_src_false, serreGraph_tgt_false] at hd
  exact (((isBetween_iff_flagPointToward_ne hfst hsnd).2 (Ne.symm h)).eq_or_eq_of_dist_le_one
    hd).elim hfst hsnd

variable (C) in
/-- **The flag point toward the other end of a branch.** The flag point on the source of a branch
`e` toward its target is the flag point of `e`. -/
theorem flagPointToward_src_tgt (e : (serreGraph C.data).E) :
    C.flagPointToward ((serreGraph C.data).src e) ((serreGraph C.data).tgt e) =
      (flagPoint C.data e).2 :=
  flagPointToward_eq_flagPoint rfl (SerreGraph.crosses_src_tgt (C.isTree.isAcyclic.src_ne_tgt e))

/-- The flag point on the first end of a node toward its second end is the point of the node on
the first end. -/
@[simp]
theorem flagPointToward_data_fst_data_snd (f : C.Flag) :
    C.flagPointToward (C.data.fst f) (C.data.snd f) = (fstPoint C.data f).2 := by
  simpa only [serreGraph_src_false, serreGraph_tgt_false, flagPoint_false] using
    C.flagPointToward_src_tgt (f, false)

/-- The flag point on the second end of a node toward its first end is the point of the node on
the second end. -/
@[simp]
theorem flagPointToward_data_snd_data_fst (f : C.Flag) :
    C.flagPointToward (C.data.snd f) (C.data.fst f) = (sndPoint C.data f).2 := by
  simpa only [serreGraph_src_true, serreGraph_tgt_true, flagPoint_true] using
    C.flagPointToward_src_tgt (f, true)

/-- The two points of a node give the same value of the projection onto a component: the position
on the end that is that component, the point of the node on that end seen from the other one, and
the same flag point toward both ends from any other component. -/
private theorem ite_fstPoint_eq_ite_sndPoint (v : C.V) (f : C.Flag) :
    (if (fstPoint C.data f).1 = v then (fstPoint C.data f).2
      else C.flagPointToward v (fstPoint C.data f).1) =
    if (sndPoint C.data f).1 = v then (sndPoint C.data f).2
      else C.flagPointToward v (sndPoint C.data f).1 := by
  rw [fst_fstPoint, fst_sndPoint]
  by_cases hf : C.data.fst f = v
  · subst hf
    simp only [↓reduceIte, (data_fst_ne_data_snd f).symm, flagPointToward_data_fst_data_snd]
  by_cases hs : C.data.snd f = v
  · subst hs
    simp only [hf, ↓reduceIte, flagPointToward_data_snd_data_fst]
  simp only [hf, hs, ↓reduceIte, flagPointToward_data_snd_of_ne (Ne.symm hf) (Ne.symm hs)]

variable (C)

/-- **The projection of a point of the glued curve onto a component.** For a component `v` and a
point `x` of the glued curve, `C.pointTowardPoint v x` is the position of `x` on `v` when `x` is
the image of a point of `v`, and otherwise the flag point on `v` toward the component of a point
over `x`. At a node both points over it give the same value, so this is well defined. At the mark
of a label `i` it is the projection `C.pointToward v i` of that mark
(`pointTowardPoint_mk_marking_point`). -/
def pointTowardPoint (v : C.V) : GluedCurve C.data → OnePoint ℂ :=
  GluedCurve.lift C.data (fun p ↦ if p.1 = v then p.2 else C.flagPointToward v p.1)
    (ite_fstPoint_eq_ite_sndPoint v)

/-- The projection of the image of a point `p` of the normalization onto a component `v`: the
position `p.2` when `p` lies on `v`, and otherwise the flag point on `v` toward the component of
`p`. -/
theorem pointTowardPoint_mk (v : C.V) (p : Σ _ : C.V, OnePoint ℂ) :
    C.pointTowardPoint v (Quotient.mk _ p) =
      if p.1 = v then p.2 else C.flagPointToward v p.1 :=
  GluedCurve.lift_mk _ _ _ p

/-- The projection onto `v` of the image of a point `z` of `v` is `z`. -/
@[simp]
theorem pointTowardPoint_mk_self (v : C.V) (z : OnePoint ℂ) :
    C.pointTowardPoint v (Quotient.mk _ ⟨v, z⟩) = z := by
  simp only [pointTowardPoint_mk, ↓reduceIte]

/-- The projection onto `v` of the image of a point of a component `w ≠ v` is the flag point on
`v` toward `w`. -/
theorem pointTowardPoint_mk_of_ne {v w : C.V} (h : w ≠ v) (z : OnePoint ℂ) :
    C.pointTowardPoint v (Quotient.mk _ ⟨w, z⟩) = C.flagPointToward v w := by
  simp only [pointTowardPoint_mk, h, ↓reduceIte]

variable {C} in
/-- **A point that projects onto `v` away from the flag points lies on `v`.** If the projection
onto a component `v` of a point `x` of the glued curve is a point `z` of `v` that is not a flag
point, then `x` is the image of `z`. -/
theorem eq_mk_of_pointTowardPoint_eq {v : C.V} {z : OnePoint ℂ}
    (hz : (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data) {x : GluedCurve C.data}
    (hx : C.pointTowardPoint v x = z) : x = Quotient.mk _ ⟨v, z⟩ := by
  obtain ⟨⟨w, z'⟩, rfl⟩ := Quotient.exists_rep x
  by_cases hw : w = v
  · subst hw
    rw [pointTowardPoint_mk_self] at hx
    rw [hx]
  · -- Otherwise `z` is the flag point on `v` toward `w`.
    rw [pointTowardPoint_mk_of_ne C hw] at hx
    refine absurd ?_ hz
    rw [flagPointSet_eq_range, ← hx]
    exact ⟨_, flagPoint_dartToward_eq_mk (Ne.symm hw)⟩

/-- The projection onto a component `v` is continuous: it is the identity on the sphere of `v`
and constant on the sphere of every other component. -/
@[fun_prop]
theorem continuous_pointTowardPoint (v : C.V) : Continuous (C.pointTowardPoint v) := by
  refine GluedCurve.continuous_lift _ _ _ (continuous_sigma fun w ↦ ?_)
  by_cases h : w = v
  · simpa only [h, ↓reduceIte] using continuous_id'
  · simpa only [h, ↓reduceIte] using continuous_const

variable {C} in
/-- **Projections of points along a map of components.** Let `f` be an injective map from the
components of `C` to those of `C'`, and `h u` a map of each component `u` of `C` to the sphere
`f u`, such that the flag point on `f u` toward `f w` is the image under `h u` of the flag point
on `u` toward `w`, for all `u ≠ w`. Then the projection onto `f v` of the image of the point
`h w z` of `f w` is the image under `h v` of the projection onto `v` of the image of the point `z`
of `w`. -/
theorem pointTowardPoint_mk_map {L' : Type*} {C' : TreeCurve L'} {f : C.V → C'.V}
    (hf : Function.Injective f) (h : C.V → OnePoint ℂ → OnePoint ℂ)
    (hflag : ∀ {u w : C.V}, u ≠ w → C'.flagPointToward (f u) (f w) = h u (C.flagPointToward u w))
    (v w : C.V) (z : OnePoint ℂ) :
    C'.pointTowardPoint (f v) (Quotient.mk _ ⟨f w, h w z⟩) =
      h v (C.pointTowardPoint v (Quotient.mk _ ⟨w, z⟩)) := by
  by_cases hw : w = v
  · subst hw
    rw [pointTowardPoint_mk_self, pointTowardPoint_mk_self]
  · rw [pointTowardPoint_mk_of_ne _ (hf.ne hw), pointTowardPoint_mk_of_ne _ hw,
      hflag (Ne.symm hw)]

/-- **The projection of a mark onto a component.** For a component `v` and a label `i`,
`C.pointToward v i` is the position of the mark of `i` when that mark lies on `v`; otherwise it is
the flag point on `v` of the branch out of `v` through which the path in the tree leads from `v`
to the component of the mark of `i` (`pointToward_eq_flagPoint_iff`). It is the projection
`pointTowardPoint` of the image of the mark in the glued curve. -/
def pointToward (v : C.V) (i : L) : OnePoint ℂ :=
  C.pointTowardPoint v (Quotient.mk _ (C.marking.point i))

/-- **At a mark, the projection of the point is the projection of the mark.** -/
@[simp]
theorem pointTowardPoint_mk_marking_point (v : C.V) (i : L) :
    C.pointTowardPoint v (Quotient.mk _ (C.marking.point i)) = C.pointToward v i :=
  (rfl)

/-- The definition of the projection of a mark onto a component. -/
theorem pointToward_def (v : C.V) (i : L) : C.pointToward v i =
    if (C.marking.point i).1 = v then (C.marking.point i).2
    else C.flagPointToward v (C.marking.point i).1 :=
  C.pointTowardPoint_mk v _

/-- The projection of the node of `f` onto its first end is the point of `f` on it. -/
@[simp]
theorem pointTowardPoint_nodeOfFlag_fst (f : C.Flag) :
    C.pointTowardPoint (C.data.fst f) (nodeOfFlag C.data f) = (fstPoint C.data f).2 := by
  rw [← mk_fstPoint, fstPoint_def, pointTowardPoint_mk_self]

/-- The projection of the node of `f` onto its second end is the point of `f` on it. -/
@[simp]
theorem pointTowardPoint_nodeOfFlag_snd (f : C.Flag) :
    C.pointTowardPoint (C.data.snd f) (nodeOfFlag C.data f) = (sndPoint C.data f).2 := by
  rw [← mk_sndPoint, sndPoint_def, pointTowardPoint_mk_self]

variable {C} in
/-- **The node is the point of the glued curve that projects onto both ends at the node.** A point
of the glued curve of a tree of spheres whose projection onto the first end of `f` is the point
of `f` there, and whose projection onto the second end is the point of `f` there, is the node
of `f`. -/
theorem eq_nodeOfFlag_of_pointTowardPoint_eq {f : C.Flag} {x : GluedCurve C.data}
    (h₁ : C.pointTowardPoint (C.data.fst f) x = (fstPoint C.data f).2)
    (h₂ : C.pointTowardPoint (C.data.snd f) x = (sndPoint C.data f).2) :
    x = nodeOfFlag C.data f := by
  obtain ⟨⟨w, z⟩, rfl⟩ := Quotient.exists_rep x
  by_cases hw₁ : w = C.data.fst f
  · subst hw₁
    rw [pointTowardPoint_mk_self] at h₁
    rw [h₁, ← mk_fstPoint, fstPoint_def]
  by_cases hw₂ : w = C.data.snd f
  · subst hw₂
    rw [pointTowardPoint_mk_self] at h₂
    rw [h₂, ← mk_sndPoint, sndPoint_def]
  -- Otherwise the paths in the tree from both ends to `w` would start along the node of `f`.
  rw [pointTowardPoint_mk_of_ne C hw₁, ← flagPoint_false,
    flagPointToward_eq_flagPoint_iff (Ne.symm hw₁) (serreGraph_src_false f)] at h₁
  rw [pointTowardPoint_mk_of_ne C hw₂, ← flagPoint_true,
    flagPointToward_eq_flagPoint_iff (Ne.symm hw₂) (serreGraph_src_true f)] at h₂
  have hrev : (serreGraph C.data).rev (f, false) = (f, true) := serreGraph_rev _
  have h₃ := (SerreGraph.crosses_rev (Γ := serreGraph C.data) (a := w) (b := C.data.snd f)
    (e := (f, false))).1
  rw [hrev] at h₃
  exact (h₁.not_crosses_right (h₃ h₂)).elim

/-- The projection of the node of `f` onto a component other than its first end is the flag point
on it toward the first end. -/
theorem pointTowardPoint_nodeOfFlag_of_ne_fst {v : C.V} {f : C.Flag} (h : v ≠ C.data.fst f) :
    C.pointTowardPoint v (nodeOfFlag C.data f) = C.flagPointToward v (C.data.fst f) := by
  rw [← mk_fstPoint, fstPoint_def, pointTowardPoint_mk_of_ne _ (Ne.symm h)]

/-- The projection of the node of `f` onto a component other than its second end is the flag point
on it toward the second end. -/
theorem pointTowardPoint_nodeOfFlag_of_ne_snd {v : C.V} {f : C.Flag} (h : v ≠ C.data.snd f) :
    C.pointTowardPoint v (nodeOfFlag C.data f) = C.flagPointToward v (C.data.snd f) := by
  rw [← mk_sndPoint, sndPoint_def, pointTowardPoint_mk_of_ne _ (Ne.symm h)]

variable {C}

/-- **A point of the glued curve is determined by its projections onto the components.** Two
points of the glued curve of a tree of spheres with the same projection onto every component are
equal. -/
theorem eq_of_forall_pointTowardPoint_eq {x y : GluedCurve C.data}
    (h : ∀ v, C.pointTowardPoint v x = C.pointTowardPoint v y) : x = y := by
  obtain ⟨⟨w, z⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨⟨u, z'⟩, rfl⟩ := Quotient.exists_rep y
  -- Induction along the path in the tree from `w` to `u`, for every point of the component.
  revert z
  refine SerreGraph.crosses_induction (C.isTree.nonempty_path w u) (fun z h ↦ ?_)
    fun e he ih z h ↦ ?_
  · obtain rfl : z = z' := by simpa only [pointTowardPoint_mk_self] using h u
    rfl
  -- Otherwise `z` is the flag point of the branch `(f, b)` crossed toward `u`, so the point is the
  -- node of `f`, which is also the image of the other point of that node, at the target of the
  -- branch.
  obtain ⟨f, b⟩ := e
  replace he := he.crosses_src
  -- Name the source as a component, of type `C.V`, so that the lemmas on components rewrite.
  obtain ⟨s, hs⟩ : ∃ s : C.V, (serreGraph C.data).src (f, b) = s := ⟨_, rfl⟩
  rw [hs] at h he ⊢
  have hu : u ≠ s := fun hu ↦ SerreGraph.not_crosses_self _ _ (hu ▸ he)
  have hz : flagPoint C.data (f, b) = ⟨s, z⟩ := by
    refine (flagPoint_eq_mk_of_serreGraph_src_eq hs).trans (congrArg _ ?_)
    rw [← flagPointToward_eq_flagPoint hs he]
    simpa only [pointTowardPoint_mk_self, pointTowardPoint_mk_of_ne C hu] using (h s).symm
  have hmk : (Quotient.mk _ ⟨s, z⟩ : GluedCurve C.data) =
      Quotient.mk _ (flagPoint C.data (f, !b)) := by
    rw [← hz, mk_flagPoint, mk_flagPoint]
  rw [hmk] at h ⊢
  rw [serreGraph_tgt] at ih
  exact ih _ h

/-- On the component of a mark, the projection of the mark is its position. -/
theorem pointToward_of_fst_eq {v : C.V} {i : L} (h : (C.marking.point i).1 = v) :
    C.pointToward v i = (C.marking.point i).2 := by
  rw [pointToward_def, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- Off the component of a mark, the projection of the mark is the flag point toward the component
of the mark. -/
theorem pointToward_of_fst_ne {v : C.V} {i : L} (h : (C.marking.point i).1 ≠ v) :
    C.pointToward v i = C.flagPointToward v (C.marking.point i).1 := by
  rw [pointToward_def, ite_eq_right_of_eq_false _ _ (eq_false h)]

variable (C) in
/-- Another marking does not change the flag point of a component toward another: it depends only
on the gluing data. -/
@[simp]
theorem flagPointToward_withMarking {L' : Type*} (m : Marking C.data L') (u w : C.V) :
    (C.withMarking m).flagPointToward u w = C.flagPointToward u w :=
  -- The two unfolded sides agree because `C.withMarking m` has the gluing data of `C`.
  (flagPointToward_def (C.withMarking m) u w).trans (flagPointToward_def C u w).symm

variable (C) in
/-- The projection of the mark of `l` of the tree with the marking `m` onto a component `v` is the
position of `m.point l` when it lies on `v`, and otherwise the flag point of `C` on `v` toward the
component of `m.point l`. -/
theorem pointToward_withMarking {L' : Type*} (m : Marking C.data L') (v : C.V) (l : L') :
    (C.withMarking m).pointToward v l =
      if (m.point l).1 = v then (m.point l).2 else C.flagPointToward v (m.point l).1 := by
  rw [pointToward_def, marking_withMarking, flagPointToward_withMarking]

variable (C) in
/-- Changing the marks does not change the projection of a point of the glued curve onto a
component. -/
@[simp]
theorem pointTowardPoint_withMarking {L' : Type*} (m : Marking C.data L') (v : C.V)
    (x : GluedCurve C.data) : (C.withMarking m).pointTowardPoint v x = C.pointTowardPoint v x := by
  induction x using Quotient.inductionOn with
  | h p => rw [pointTowardPoint_mk, pointTowardPoint_mk, flagPointToward_withMarking]

variable (C) in
/-- If the mark of `l` of the tree with the marking `m` is the mark of `i` of `C`, the two marks
have the same projections. -/
theorem pointToward_withMarking_of_point_eq {L' : Type*} {m : Marking C.data L'} {l : L'} {i : L}
    (h : m.point l = C.marking.point i) (v : C.V) :
    (C.withMarking m).pointToward v l = C.pointToward v i := by
  rw [pointToward_withMarking, h, pointToward_def]

/-- The projection of the mark of `i` onto its own component is its position. -/
@[simp]
theorem pointToward_fst (i : L) :
    C.pointToward (C.marking.point i).1 i = (C.marking.point i).2 :=
  pointToward_of_fst_eq rfl

/-- If the branch `e` out of `v` lies on the path in the tree from `v` to the component of the mark
of `i`, the projection of that mark onto `v` is the flag point of `e`. -/
theorem pointToward_eq_flagPoint {v : C.V} {i : L} {e : (serreGraph C.data).E}
    (hv : (serreGraph C.data).src e = v)
    (he : (serreGraph C.data).Crosses v (C.marking.point i).1 e) :
    C.pointToward v i = (flagPoint C.data e).2 := by
  have hne : (C.marking.point i).1 ≠ v := by
    rintro rfl
    exact SerreGraph.not_crosses_self _ e he
  rw [pointToward_of_fst_ne hne, flagPointToward_eq_flagPoint hv he]

/-- **The projection of a mark onto a component is characterized by the path in the tree.** The
projection of the mark of `i` onto `v` is the flag point of a branch `e` out of `v` exactly when `e`
lies on the path in the tree from `v` to the component of the mark. When the mark lies on `v`, both
sides are false. -/
theorem pointToward_eq_flagPoint_iff {v : C.V} {i : L} {e : (serreGraph C.data).E}
    (hv : (serreGraph C.data).src e = v) :
    C.pointToward v i = (flagPoint C.data e).2 ↔
      (serreGraph C.data).Crosses v (C.marking.point i).1 e := by
  by_cases hi : (C.marking.point i).1 = v
  · refine iff_of_false (fun h ↦ C.marking.point_ne_flagPoint i e ?_)
      (hi ▸ SerreGraph.not_crosses_self _ e)
    rw [pointToward_of_fst_eq hi] at h
    rw [flagPoint_eq_mk_of_serreGraph_src_eq hv, ← h, ← hi]
  rw [pointToward_of_fst_ne hi, flagPointToward_eq_flagPoint_iff (Ne.symm hi) hv]

/-- **The mark of `i` lies beyond a node, seen from its first end.** The projection of the mark of
`i` onto the first end of the node `f` is the point of `f` there exactly when the branch
`(f, false)`, from the first end to the second, lies on the path in the tree from the first end to
the component of the mark. -/
theorem pointToward_data_fst_eq_fstPoint_iff (f : C.Flag) (i : L) :
    C.pointToward (C.data.fst f) i = (fstPoint C.data f).2 ↔
      (serreGraph C.data).Crosses (C.data.fst f) (C.marking.point i).1 (f, false) := by
  rw [← flagPoint_false, pointToward_eq_flagPoint_iff (serreGraph_src_false f)]

/-- **The mark of `i` lies beyond a node, seen from its second end.** The projection of the mark
of `i` onto the second end of the node `f` is the point of `f` there exactly when the branch
`(f, true)`, from the second end to the first, lies on the path in the tree from the second end to
the component of the mark. -/
theorem pointToward_data_snd_eq_sndPoint_iff (f : C.Flag) (i : L) :
    C.pointToward (C.data.snd f) i = (sndPoint C.data f).2 ↔
      (serreGraph C.data).Crosses (C.data.snd f) (C.marking.point i).1 (f, true) := by
  rw [← flagPoint_true, pointToward_eq_flagPoint_iff (serreGraph_src_true f)]

/-- If the branch `e` lies on the path in the tree from its source to the component of the mark of
`i`, then the projection of the mark onto the target of `e` is not the flag point of the reverse
branch: the path from the target to the mark does not go back along `e`. -/
theorem pointToward_tgt_ne_flagPoint_rev {i : L} {e : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point i).1 e) :
    C.pointToward ((serreGraph C.data).tgt e) i ≠
      (flagPoint C.data ((serreGraph C.data).rev e)).2 := by
  rw [Ne, pointToward_eq_flagPoint_iff (SerreGraph.src_rev (serreGraph C.data) e)]
  exact fun h ↦ he.not_crosses_right (SerreGraph.crosses_rev.1 h)

/-- **The path to a mark away from a node does not cross it.** If the mark of `i` does not project
onto the source of the branch `e₀` at the flag point of `e₀`, then no branch over the node of `e₀`
lies on the path in the tree from that source to the component of the mark. -/
theorem not_crosses_of_pointToward_ne_flagPoint {i : L} {e₀ e : (serreGraph C.data).E}
    (hi : C.pointToward ((serreGraph C.data).src e₀) i ≠ (flagPoint C.data e₀).2)
    (he : e.1 = e₀.1) :
    ¬(serreGraph C.data).Crosses ((serreGraph C.data).src e₀) (C.marking.point i).1 e := by
  intro hc
  rcases serreGraph_eq_or_eq_rev_of_fst_eq he with rfl | rfl
  · exact hi (pointToward_eq_flagPoint rfl hc)
  · -- The reverse of `e₀` ends at the source of `e₀`, so it is not crossed from there.
    have hd := hc.dist_tgt
    rw [SerreGraph.tgt_rev, SerreGraph.dist_self] at hd
    lia

/-- The flag point on a component `v` toward another component `x` is a special point of `v`. -/
theorem flagPointToward_mem_specialPoints {v x : C.V} (hxv : x ≠ v) :
    C.flagPointToward v x ∈ C.marking.specialPoints v := by
  rw [Marking.mem_specialPoints_iff, flagPointSet_eq_range]
  exact .inl ⟨_, flagPoint_dartToward_eq_mk hxv.symm⟩

/-- The projection of a mark onto a component is a special point of that component. -/
theorem pointToward_mem_specialPoints (v : C.V) (i : L) :
    C.pointToward v i ∈ C.marking.specialPoints v := by
  by_cases hi : (C.marking.point i).1 = v
  · rw [pointToward_of_fst_eq hi, Marking.mem_specialPoints_iff]
    exact .inr ⟨i, Sigma.ext hi (heq_of_eq rfl)⟩
  · rw [pointToward_of_fst_ne hi]
    exact flagPointToward_mem_specialPoints hi

/-- **Special points are flag points toward other components or projections of marks.** Each
special point of a component `v` is the flag point on `v` toward some other component, or the
projection onto `v` of the mark of some label. Conversely, such points are special points of `v`
(`flagPointToward_mem_specialPoints`, `pointToward_mem_specialPoints`). -/
theorem exists_flagPointToward_eq_or_exists_pointToward_eq {v : C.V} {z : OnePoint ℂ}
    (hz : z ∈ C.marking.specialPoints v) :
    (∃ x, x ≠ v ∧ C.flagPointToward v x = z) ∨ ∃ i, C.pointToward v i = z := by
  rcases Marking.mem_specialPoints_iff.1 hz with hz | ⟨i, hi⟩
  · rw [flagPointSet_eq_range] at hz
    obtain ⟨e, he⟩ := hz
    have hsrc : (serreGraph C.data).src e = v := (serreGraph_src e).trans (congrArg Sigma.fst he)
    subst hsrc
    exact .inl ⟨(serreGraph C.data).tgt e, (C.isTree.isAcyclic.src_ne_tgt e).symm,
      (C.flagPointToward_src_tgt e).trans (congrArg Sigma.snd he)⟩
  · exact .inr ⟨i, by rw [pointToward_of_fst_eq (congrArg Sigma.fst hi), hi]⟩

/-- **Three distinct projections give three special points.** If three labels have marks whose
projections onto a component `v` are pairwise distinct, then `v` has at least three special
points. -/
theorem three_le_encard_specialPoints_of_injective_pointToward {v : C.V} {q : Fin 3 → L}
    (hq : Function.Injective fun k ↦ C.pointToward v (q k)) :
    3 ≤ (C.marking.specialPoints v).encard := by
  have h := encard_le_encard (range_subset_iff.2 fun k ↦ C.pointToward_mem_specialPoints v (q k))
  rwa [hq.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h

/-- **Projections onto a component between two marks are distinct.** If the component `v` lies
between the components of the marks of two distinct labels `i` and `j` in the tree, the
projections of the two marks onto `v` are different. -/
theorem pointToward_ne_of_isBetween {v : C.V} {i j : L} (hij : i ≠ j)
    (hv : (serreGraph C.data).IsBetween (C.marking.point i).1 v (C.marking.point j).1) :
    C.pointToward v i ≠ C.pointToward v j := by
  by_cases hi : (C.marking.point i).1 = v <;> by_cases hj : (C.marking.point j).1 = v
  · rw [pointToward_of_fst_eq hi, pointToward_of_fst_eq hj]
    exact fun h ↦ hij (C.marking.point_injective (Sigma.ext (hi.trans hj.symm) (heq_of_eq h)))
  · obtain ⟨e, hev, he⟩ := exists_crosses_of_ne (Ne.symm hj)
    rw [pointToward_eq_flagPoint hev he, Ne, pointToward_eq_flagPoint_iff hev, hi]
    exact SerreGraph.not_crosses_self _ e
  · obtain ⟨e, hev, he⟩ := exists_crosses_of_ne (Ne.symm hi)
    rw [pointToward_eq_flagPoint hev he, ne_comm, Ne, pointToward_eq_flagPoint_iff hev, hj]
    exact SerreGraph.not_crosses_self _ e
  · obtain ⟨e, hev, he⟩ := exists_crosses_of_ne (Ne.symm hi)
    rw [pointToward_eq_flagPoint hev he]
    intro h
    -- The branch `e` would be crossed in both directions on the path between the two marks.
    exact (hv.crosses_of_crosses_right
      ((pointToward_eq_flagPoint_iff hev).1 h.symm)).not_crosses_rev
      (hv.crosses_of_crosses_left (SerreGraph.crosses_rev.2 he))

/-- **Distinct marks project to distinct points of the component of the first.** For distinct
labels `i` and `j`, the projection of the mark of `j` onto the component of the mark of `i` is not
the position of that mark. -/
theorem pointToward_fst_ne {i j : L} (hij : i ≠ j) :
    C.pointToward (C.marking.point i).1 i ≠ C.pointToward (C.marking.point i).1 j :=
  pointToward_ne_of_isBetween hij
    (SerreGraph.isBetween_left (C.isTree.nonempty_path (C.marking.point i).1 _))

/-- **A mark at the projection of a mark is that mark.** If the mark of `r` lies on `v` at the
projection of the mark of `i` onto `v`, then `r = i`. -/
theorem eq_of_point_eq_pointToward {v : C.V} {r i : L}
    (h : C.marking.point r = ⟨v, C.pointToward v i⟩) : r = i := by
  obtain rfl : (C.marking.point r).1 = v := congrArg Sigma.fst h
  by_contra hne
  refine pointToward_fst_ne (C := C) hne ?_
  rw [pointToward_fst]
  exact congrArg Sigma.snd h

/-- **A mark is the only one that projects to its position.** If the mark of `i` lies on `v` and
the mark of `j` projects onto `v` at the position of the mark of `i`, then `i = j`. -/
theorem eq_of_pointToward_eq_of_fst_eq {v : C.V} {i j : L} (hi : (C.marking.point i).1 = v)
    (h : C.pointToward v i = C.pointToward v j) : i = j := by
  subst hi
  by_contra hne
  exact pointToward_fst_ne hne h

/-- **Projections onto a median of three marks are distinct.** If the component `m` lies between
the components of the marks of each two of the labels of `q`, the marks of `q` project onto `m` to
pairwise distinct points. -/
theorem injective_pointToward_of_isBetween {q : Fin 3 ↪ L} {m : C.V}
    (h01 : (serreGraph C.data).IsBetween (C.marking.point (q 0)).1 m
      (C.marking.point (q 1)).1)
    (h12 : (serreGraph C.data).IsBetween (C.marking.point (q 1)).1 m
      (C.marking.point (q 2)).1)
    (h02 : (serreGraph C.data).IsBetween (C.marking.point (q 0)).1 m
      (C.marking.point (q 2)).1) :
    Function.Injective fun k ↦ C.pointToward m (q k) :=
  Fin.injective_three_iff.2 ⟨pointToward_ne_of_isBetween (q.injective.ne (by decide)) h01,
    pointToward_ne_of_isBetween (q.injective.ne (by decide)) h02,
    pointToward_ne_of_isBetween (q.injective.ne (by decide)) h12⟩

/-- **A component on which three projections are distinct.** For three distinct labels, there is a
component onto which the projections of their marks are pairwise distinct; the median of the
components of the three marks in the tree is one. -/
theorem exists_injective_pointToward (q : Fin 3 ↪ L) :
    ∃ v, Function.Injective fun k ↦ C.pointToward v (q k) := by
  obtain ⟨m, ⟨h01, h12, h02⟩, -⟩ := C.isTree.existsUnique_isBetween
    (C.marking.point (q 0)).1 (C.marking.point (q 1)).1 (C.marking.point (q 2)).1
  exact ⟨m, injective_pointToward_of_isBetween h01 h12 h02⟩

variable (C) in
/-- **A component on which every point and three marks project injectively.** Let `q` be a
quadruple of distinct labels in `Option L` with `none` at the position `k`. For a point `x` of
the glued curve, send `none` to the projection of `x` onto a component `v` and each `some i` to
the projection of the mark of `i`. There is a component `v`, the same for every `x`, on which
these points are injective away from `k`: one onto which the marks of the three other labels
project to pairwise distinct points (`exists_injective_pointToward`). -/
theorem exists_injOn_compl_pointTowardPoint {q : Fin 4 ↪ Option L} {k : Fin 4} (hk : q k = none) :
    ∃ v, ∀ x : GluedCurve C.data,
      InjOn (fun m ↦ (q m).elim (C.pointTowardPoint v x) (C.pointToward v)) {k}ᶜ := by
  -- The labels at the three other positions.
  obtain ⟨q', hq'⟩ := q.exists_apply_eq_some_of_ne_none Fin.succAbove_right_injective
    fun j h ↦ k.succAbove_ne j (q.injective (h.trans hk.symm))
  obtain ⟨v, hv⟩ := C.exists_injective_pointToward q'
  refine ⟨v, fun x m hm n hn hmn ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (mem_compl_singleton_iff.1 hm)
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (mem_compl_singleton_iff.1 hn)
  simp only [hq', Option.elim_some] at hmn
  rw [hv hmn]

/-- **A component on which three of four projections are distinct.** For four distinct labels,
there is a component onto which the projections of the marks are injective away from the last
position, that is, the projections of the first three marks are pairwise distinct; the median of
the components of these three marks in the tree is one. This is the form that
`crossRatios_eq_crossRatioExtend` takes. -/
theorem exists_injOn_compl_pointToward (q : Fin 4 ↪ L) :
    ∃ v, Set.InjOn (fun k ↦ C.pointToward v (q k)) {3}ᶜ := by
  obtain ⟨v, hv⟩ := exists_injective_pointToward (C := C) (Fin.Embedding.init q)
  exact ⟨v, Fin.injOn_compl_singleton_three_iff.2 (by simpa using Fin.injective_three_iff.1 hv)⟩

/-- For four distinct labels, there is a component onto which the projections of the first three
marks are pairwise distinct: `exists_injOn_compl_pointToward` as three inequalities. -/
theorem exists_pairwise_ne_pointToward (q : Fin 4 ↪ L) :
    ∃ v, C.pointToward v (q 0) ≠ C.pointToward v (q 1) ∧
      C.pointToward v (q 0) ≠ C.pointToward v (q 2) ∧
      C.pointToward v (q 1) ≠ C.pointToward v (q 2) := by
  obtain ⟨v, hv⟩ := exists_injOn_compl_pointToward (C := C) q
  exact ⟨v, Fin.injOn_compl_singleton_three_iff.1 hv⟩

/-- **Projections onto two components.** Let `e` be a branch out of `v` on the path from `v` to
`w`, and `f` a branch out of `w` on the path from `w` to `v`. Then every mark projects onto `v`
at the flag point of `e`, or onto `w` at the flag point of `f`. -/
theorem pointToward_eq_flagPoint_or {v w : C.V} {e f : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses v w e) (hes : (serreGraph C.data).src e = v)
    (hf : (serreGraph C.data).Crosses w v f) (hfs : (serreGraph C.data).src f = w) (i : L) :
    C.pointToward v i = (flagPoint C.data e).2 ∨ C.pointToward w i = (flagPoint C.data f).2 := by
  have hpath := C.isTree.nonempty_path
  set c := (C.marking.point i).1
  refine (C.isTree.isAcyclic.crosses_or_crosses he (hpath v c)).imp
    (pointToward_eq_flagPoint hes) fun hce ↦ ?_
  refine pointToward_eq_flagPoint hfs <|
    (C.isTree.isAcyclic.crosses_or_crosses hf (hpath w c)).resolve_right fun hcf ↦ ?_
  -- Otherwise `w` lies between the mark and `v`, so the path from the mark to `v` crosses `e`,
  -- which leaves from `v`.
  have hcv := (hfs ▸ hcf.isBetween_src).crosses_of_crosses_left hce
  exact SerreGraph.not_crosses_self _ e (hes ▸ hcv.crosses_src)

/-- **A point not beyond the branch toward `a` lies beyond `u` as seen from `a`.** For components
`u ≠ a` and a point `x` of the glued curve, if `x` does not project onto `u` at the flag point
toward `a`, then it projects onto `a` at the flag point toward `u`. -/
theorem pointTowardPoint_eq_flagPointToward_of_pointTowardPoint_ne {a u : C.V}
    {x : GluedCurve C.data} (hua : u ≠ a) (hx : C.pointTowardPoint u x ≠ C.flagPointToward u a) :
    C.pointTowardPoint a x = C.flagPointToward a u := by
  obtain ⟨⟨w, z⟩, rfl⟩ := Quotient.exists_rep x
  by_cases hwa : w = a
  · subst hwa
    exact absurd (pointTowardPoint_mk_of_ne C hua.symm z) hx
  rw [pointTowardPoint_mk_of_ne C hwa]
  by_cases hwu : w = u
  · rw [hwu]
  rw [pointTowardPoint_mk_of_ne C hwu] at hx
  -- `u` lies between `w` and `a`, so from `a` the components `w` and `u` lie in one direction.
  exact flagPointToward_eq_of_isBetween hua.symm
    ((isBetween_iff_flagPointToward_ne (Ne.symm hwu) hua).2 hx).symm

/-- **A mark not beyond the branch toward `a` lies beyond `x` as seen from `a`.** For components
`x ≠ a`, if the mark of `i` does not project onto `x` at the flag point toward `a`, then it
projects onto `a` at the flag point toward `x`. -/
theorem pointToward_eq_flagPointToward_of_pointToward_ne {a x : C.V} {i : L} (hxa : x ≠ a)
    (hi : C.pointToward x i ≠ C.flagPointToward x a) :
    C.pointToward a i = C.flagPointToward a x := by
  rw [← pointTowardPoint_mk_marking_point] at hi ⊢
  exact pointTowardPoint_eq_flagPointToward_of_pointTowardPoint_ne hxa hi

/-- **A mark lies on one side of a node.** Its projections onto the two ends of a node `f` are
not both the point of `f`. -/
theorem not_pointToward_fst_eq_and_pointToward_snd_eq (f : C.Flag) (i : L) :
    ¬(C.pointToward (C.data.fst f) i = (fstPoint C.data f).2 ∧
      C.pointToward (C.data.snd f) i = (sndPoint C.data f).2) := by
  rintro ⟨h₁, h₂⟩
  rw [pointToward_data_fst_eq_fstPoint_iff] at h₁
  rw [← flagPoint_true] at h₂
  exact pointToward_tgt_ne_flagPoint_rev (e := (f, false)) (by rwa [serreGraph_src_false])
    (by rwa [serreGraph_tgt_false, serreGraph_rev])

/-- **A mark not beyond a node from its second end lies beyond it from its first end.** If the
projection of the mark of `i` onto the second end of the node `f` is not the point of `f` there,
then its projection onto the first end is the point of `f` there. -/
theorem pointToward_data_fst_eq_fstPoint_of_ne {f : C.Flag} {i : L}
    (hi : C.pointToward (C.data.snd f) i ≠ (sndPoint C.data f).2) :
    C.pointToward (C.data.fst f) i = (fstPoint C.data f).2 := by
  rw [← flagPointToward_data_snd_data_fst] at hi
  rw [← flagPointToward_data_fst_data_snd]
  exact pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f).symm hi

/-- **A mark not beyond a node from its first end lies beyond it from its second end.** If the
projection of the mark of `i` onto the first end of the node `f` is not the point of `f` there,
then its projection onto the second end is the point of `f` there. -/
theorem pointToward_data_snd_eq_sndPoint_of_ne {f : C.Flag} {i : L}
    (hi : C.pointToward (C.data.fst f) i ≠ (fstPoint C.data f).2) :
    C.pointToward (C.data.snd f) i = (sndPoint C.data f).2 := by
  rw [← flagPointToward_data_fst_data_snd] at hi
  rw [← flagPointToward_data_snd_data_fst]
  exact pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f) hi

/-- **The part of the tree beyond a branch has a leaf.** For components `u ≠ v`, consider the
components `u' ≠ v` whose flag point on `v` is the flag point on `v` toward `u`. One of them, `u'`,
has a single node: the flag point on `u'` toward every other component is its flag point toward
`v`. -/
theorem exists_flagPointToward_eq_and_forall_flagPointToward_eq {u v : C.V} (hu : u ≠ v) :
    ∃ u', u' ≠ v ∧ C.flagPointToward v u' = C.flagPointToward v u ∧
      ∀ w, w ≠ u' → C.flagPointToward u' w = C.flagPointToward u' v := by
  -- A leaf beyond the branch out of `v` toward `u` has a single branch, so all its flag points
  -- toward other components are the flag point of that branch.
  obtain ⟨e, hes, he⟩ := exists_crosses_of_ne hu.symm
  obtain ⟨u', hu', hdeg⟩ := C.isTree.exists_crosses_and_degree_eq_one e
  rw [hes] at hu'
  have hu'v : u' ≠ v := by rintro rfl; exact SerreGraph.not_crosses_self _ e hu'
  obtain ⟨g, -, hg⟩ := SerreGraph.degree_eq_one_iff.1 hdeg
  refine ⟨u', hu'v, (flagPointToward_eq_flagPoint hes hu').trans
    (flagPointToward_eq_flagPoint hes he).symm, fun w hw ↦ ?_⟩
  rw [← flagPoint_dartToward hw.symm, ← flagPoint_dartToward hu'v, hg _ (src_dartToward hw.symm),
    hg _ (src_dartToward hu'v)]

end PointToward

/-! ### Cross ratios -/

section CrossRatios

variable (C)

/-- **The cross ratios of a tree of spheres.** For a quadruple `q` of distinct labels, the
extended cross ratio `OnePoint.crossRatioExtend` of the projections of the marks of `q 0`, …,
`q 3` onto a component on which the first three projections are pairwise distinct; such a
component exists by `exists_injOn_compl_pointToward`. The value is the same on every component
on which the projections are injective away from one position
(`crossRatios_eq_crossRatioExtend`). -/
def crossRatios (q : Fin 4 ↪ L) : OnePoint ℂ :=
  OnePoint.crossRatioExtend fun k ↦
    C.pointToward (C.exists_injOn_compl_pointToward q).choose (q k)

/-- The definition of the cross ratios of a tree of spheres. -/
theorem crossRatios_def (q : Fin 4 ↪ L) : C.crossRatios q =
    OnePoint.crossRatioExtend fun k ↦
      C.pointToward (C.exists_injOn_compl_pointToward q).choose (q k) :=
  (rfl)

variable {C}

/-- **The cross ratio does not depend on the component.** If the projections of the marks of a
quadruple `q` onto `v` are injective away from one position, and so are those onto `w`, the
extended cross ratios of the two quadruples of projections agree. -/
theorem crossRatioExtend_pointToward_eq {q : Fin 4 → L} {v w : C.V} {k l : Fin 4}
    (hv : InjOn (fun m ↦ C.pointToward v (q m)) {k}ᶜ)
    (hw : InjOn (fun m ↦ C.pointToward w (q m)) {l}ᶜ) :
    OnePoint.crossRatioExtend (fun m ↦ C.pointToward v (q m)) =
      OnePoint.crossRatioExtend (fun m ↦ C.pointToward w (q m)) := by
  obtain rfl | hvw := eq_or_ne v w
  · rfl
  -- The branches out of `v` towards `w` and out of `w` towards `v`.
  obtain ⟨e, hes, he⟩ := exists_crosses_of_ne hvw
  obtain ⟨f, hfs, hf⟩ := exists_crosses_of_ne hvw.symm
  exact OnePoint.crossRatioExtend_eq_of_forall_or
    (fun m ↦ pointToward_eq_flagPoint_or he hes hf hfs (q m)) hv hw

/-- **The cross ratios of a tree of spheres on any component.** On a component `v` onto which the
projections of the marks of `q` are injective away from one position, `C.crossRatios q` is the
extended cross ratio of these projections. -/
theorem crossRatios_eq_crossRatioExtend {q : Fin 4 ↪ L} {v : C.V} {k : Fin 4}
    (hv : InjOn (fun m ↦ C.pointToward v (q m)) {k}ᶜ) :
    C.crossRatios q = OnePoint.crossRatioExtend fun m ↦ C.pointToward v (q m) := by
  rw [crossRatios_def]
  exact crossRatioExtend_pointToward_eq (C.exists_injOn_compl_pointToward q).choose_spec hv

/-- On a component `v` onto which the projections of the marks of `q 0`, `q 1`, `q 2` are
pairwise distinct, `C.crossRatios q` is the cross ratio of the four projections. -/
theorem crossRatios_eq_crossRatio {q : Fin 4 ↪ L} {v : C.V}
    (h01 : C.pointToward v (q 0) ≠ C.pointToward v (q 1))
    (h02 : C.pointToward v (q 0) ≠ C.pointToward v (q 2))
    (h12 : C.pointToward v (q 1) ≠ C.pointToward v (q 2)) :
    C.crossRatios q = OnePoint.crossRatio (C.pointToward v (q 0)) (C.pointToward v (q 1))
      (C.pointToward v (q 2)) (C.pointToward v (q 3)) := by
  have hv : InjOn (fun m ↦ C.pointToward v (q m)) {3}ᶜ :=
    Fin.injOn_compl_singleton_three_iff.2 ⟨h01, h02, h12⟩
  rw [crossRatios_eq_crossRatioExtend hv, OnePoint.crossRatioExtend_of_pairwise_ne h01 h02 h12]

/-- The projection of a mark onto the component of the curve of a configuration is its point. -/
@[simp]
theorem pointToward_ofConfig (p : L ↪ OnePoint ℂ) (v : (ofConfig p).V) (i : L) :
    (ofConfig p).pointToward v i = p i :=
  pointToward_of_fst_eq (Subsingleton.elim _ _)

/-- **The cross ratios of the curve of a configuration** are the cross ratios of the
configuration. -/
@[simp]
theorem crossRatios_ofConfig (p : L ↪ OnePoint ℂ) :
    (ofConfig p).crossRatios = StableCurve.crossRatios p := by
  ext q
  rw [crossRatios_eq_crossRatio (v := default) (by simp) (by simp) (by simp),
    StableCurve.crossRatios_apply]
  simp

end CrossRatios

/-! ### Comparing cross ratios through the projections -/

section CompareCrossRatios

universe v

variable {L' : Type v} (C)

open scoped MatrixGroups

/-- **Cross ratios are unchanged where the projections agree up to Möbius transformations.** Let
`C'` be a tree of spheres with labels `L'`, `q` a quadruple of labels of `C'` and `q'` one of
labels of `C`, `f` a map from the components of `C` to those of `C'`, and `g` an element of
`PGL(2, ℂ)` for each component of `C`, such that for each component `v` of `C` and each position
`k`, the projection of the mark of `q k` onto `f v` in `C'` is the image under `g v` of the
projection of the mark of `q' k` onto `v` in `C`. Then the cross ratio of `q` in `C'` is the cross
ratio of `q'` in `C`.

Typically `q'` is the image of `q` under a map of labels `L' → L`, which then need only be
injective on the labels of `q`. -/
theorem crossRatios_eq_of_pointToward_eq_smul {C' : TreeCurve L'} (f : C.V → C'.V)
    (g : C.V → PGL(2, ℂ)) {q : Fin 4 ↪ L'} {q' : Fin 4 ↪ L}
    (h : ∀ v k, C'.pointToward (f v) (q k) = g v • C.pointToward v (q' k)) :
    C'.crossRatios q = C.crossRatios q' := by
  obtain ⟨v, hv⟩ := C.exists_injOn_compl_pointToward q'
  have hv' : InjOn (fun m ↦ C'.pointToward (f v) (q m)) {3}ᶜ := by
    simpa only [h, Function.comp_def] using (MulAction.injective (g v)).comp_injOn hv
  rw [crossRatios_eq_crossRatioExtend hv', crossRatios_eq_crossRatioExtend hv]
  simp only [h]
  exact OnePoint.crossRatioExtend_smul (g v) _

/-- **Cross ratios are unchanged where the projections are.** Let `C'` be a tree of spheres with
labels `L'`, `q` a quadruple of labels of `C'` and `q'` one of labels of `C`, and `f` a map from
the components of `C` to those of `C'` such that for each component `v` of `C` and each position
`k`, the projection of the mark of `q k` onto `f v` in `C'` is the projection of the mark of
`q' k` onto `v` in `C`. Then the cross ratio of `q` in `C'` is the cross ratio of `q'` in `C`. -/
theorem crossRatios_eq_of_pointToward_eq {C' : TreeCurve L'} (f : C.V → C'.V)
    {q : Fin 4 ↪ L'} {q' : Fin 4 ↪ L}
    (h : ∀ v k, C'.pointToward (f v) (q k) = C.pointToward v (q' k)) :
    C'.crossRatios q = C.crossRatios q' :=
  C.crossRatios_eq_of_pointToward_eq_smul f 1 fun v k ↦ by rw [h, Pi.one_apply, one_smul]

end CompareCrossRatios

/-! ### Isomorphisms preserve the cross ratios -/

section Iso

variable {C' : TreeCurve L}

/-- **An isomorphism carries flag points toward a component to flag points toward its image.**
For an isomorphism `e : C.Iso C'` and components `u ≠ w`, the flag point on `e.toIso.vertexEquiv u`
toward `e.toIso.vertexEquiv w` is the image of the flag point on `u` toward `w` under the
biholomorphism `e.toIso.componentDiffeomorph u` by which `e` acts on `u`. -/
theorem Iso.flagPointToward_vertexEquiv (e : C.Iso C') {u w : C.V} (h : u ≠ w) :
    C'.flagPointToward (e.toIso.vertexEquiv u) (e.toIso.vertexEquiv w) =
      e.toIso.componentDiffeomorph u (C.flagPointToward u w) :=
  flagPointToward_eq_apply_flagPointToward h e.toIso.branchEquiv _
    (fun b hb _ ↦ by subst hb; exact e.toIso.fst_flagPoint_branchEquiv b)
    (fun _ hb hc ↦ by subst hb; exact e.toIso.crosses_branchEquiv_iff.2 hc)
    (fun b hb _ ↦ by
      subst hb
      exact (congrArg Sigma.snd (e.toIso.flagPoint_branchEquiv b)).trans (e.toIso.snd_apply_mk _ _))

/-- **An isomorphism carries projections of points to projections.** For an isomorphism
`e : C.Iso C'` and a point `x` of the glued curve of `C`, the projection of the image of `x` under
the homeomorphism of glued curves `e.toIso.gluedCurveHomeomorph` onto the image
`e.toIso.vertexEquiv v` of a component `v` is the image of the projection of `x` onto `v` under
the biholomorphism `e.toIso.componentDiffeomorph v` by which `e` acts on `v`. -/
theorem Iso.pointTowardPoint_vertexEquiv (e : C.Iso C') (v : C.V) (x : GluedCurve C.data) :
    C'.pointTowardPoint (e.toIso.vertexEquiv v) (e.toIso.gluedCurveHomeomorph x) =
      e.toIso.componentDiffeomorph v (C.pointTowardPoint v x) := by
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨u, z⟩ := p
    rw [NodalGluing.Iso.gluedCurveHomeomorph_mk, ← e.toIso.mk_componentDiffeomorph_apply]
    exact pointTowardPoint_mk_map e.toIso.vertexEquiv.injective
      (fun u ↦ e.toIso.componentDiffeomorph u) e.flagPointToward_vertexEquiv v u z

/-- **An isomorphism carries projections to projections.** For an isomorphism `e : C.Iso C'`, the
projection of the mark of `i` onto the image `e.toIso.vertexEquiv v` of a component `v` is the
image of its projection onto `v` under the biholomorphism `e.toIso.componentDiffeomorph v` by
which `e` acts on `v`. -/
theorem Iso.pointToward_vertexEquiv (e : C.Iso C') (v : C.V) (i : L) :
    C'.pointToward (e.toIso.vertexEquiv v) i =
      e.toIso.componentDiffeomorph v (C.pointToward v i) := by
  rw [← pointTowardPoint_mk_marking_point, ← pointTowardPoint_mk_marking_point,
    ← e.gluedCurveHomeomorph_mk_marking_point, e.pointTowardPoint_vertexEquiv]

/-- **Isomorphic trees of spheres have the same cross ratios.** -/
theorem crossRatios_eq_of_iso (e : C.Iso C') : C.crossRatios = C'.crossRatios := by
  -- The isomorphism acts on each component by a Möbius transformation.
  choose g hg using fun v ↦ (e.toIso.componentDiffeomorph v).exists_coe_eq_smul (by simp)
  ext q
  refine (C.crossRatios_eq_of_pointToward_eq_smul e.toIso.vertexEquiv
    (fun v ↦ Matrix.ProjGenLinGroup.mk (g v)) fun v k ↦ ?_).symm
  rw [Iso.pointToward_vertexEquiv, hg]
  simp

end Iso

end TreeCurve

end SymplecticGeometry.StableCurve

end
