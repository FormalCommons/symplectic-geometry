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
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Connected
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ExtraMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import TauCeti.AlgebraicGeometry.Curves.NodalGluing.ComponentCount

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

A configuration `p : L ↪ OnePoint ℂ` of distinct points gives the tree curve `TreeCurve.ofConfig p`
with one component and no node, which is stable exactly when `L` has at least three elements;
then the identity is its only automorphism fixing every mark.

A new marking `m` of the same components and nodes gives the tree of spheres
`TreeCurve.withMarking C m`. Extra marks, through any finite set of points of the normalization
that are neither flag points nor marks, make a tree of spheres stable
(`TreeCurve.exists_marking_isStable_subset_range`): three new marks on every component are enough.

Isomorphisms of trees of spheres are in `StableCurve/Tree/Iso.lean`, the projections of the marks
onto the components in `StableCurve/Tree/PointToward.lean`, and the cross ratios in
`StableCurve/Tree/CrossRatios.lean`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve`: trees of spheres with marks labelled by `L`.
* `SymplecticGeometry.StableCurve.TreeCurve.IsStable`: stability of a tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.ofConfig`: the curve of a configuration of points.
* `SymplecticGeometry.StableCurve.TreeCurve.withMarking`: a tree of spheres with another marking
  of the same gluing data.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.isStable_iff_forall_two_lt_encard`: stability is the
  condition that every component has at least three special points.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_iff_finite_ordered`: stability is the
  finiteness of the automorphisms that fix every label.
* `SymplecticGeometry.StableCurve.TreeCurve.subsingleton_ordered_of_isStable`,
  `SymplecticGeometry.StableCurve.TreeCurve.isStable_iff_subsingleton_ordered`: stability is the
  condition that the identity is the only automorphism fixing every label.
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
* `SymplecticGeometry.StableCurve.TreeCurve.exists_marking_isStable_subset_range`: extra marks,
  through a given finite set of points that are neither flag points nor marks, with which a tree
  of spheres is stable.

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

variable {C}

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

end TreeCurve

end SymplecticGeometry.StableCurve

end
