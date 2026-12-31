/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.Topology.PL.Triangulation.Restrict.Basic
public import SymplecticGeometry.Topology.PL.Triangulation.Circle
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support
public import TauCeti.Topology.Stratification.CellLike
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Groupoid
import SymplecticGeometry.Topology.PL.Triangulation.Stratified
import TauCeti.Data.Set.Restrict

/-!
# Cells

A **cell** (`SymplecticGeometry.PLCell`) is a compact space `M` with an ordered triangulation
(`SymplecticGeometry.OrderedTriangulation`) and a stratification `σ : M → S` by a finite poset
`S` with a greatest element. Each closed stratum `σ⁻¹(Iic s)` is the polyhedron of a subcomplex
of the triangulating complex: the points of `M` whose barycentric coordinates are supported on a
face of that subcomplex. The open stratum `σ⁻¹{s}` is dense in the closed one, and the subcomplex
of `s` is an oriented pseudomanifold (`PreAbstractSimplicialComplex.IsPseudomanifold`) whose
boundary subcomplex is the union of the subcomplexes of the strata below `s`.

These are the cells from which the chain models of singular chains are built: maps from cells,
up to isomorphism of cells, generate the chains, and the pseudomanifold conditions give the
orientation modules, the incidence signs and the fundamental chains. Nothing here is specific to
circle actions. Pardon [Pardon2016, §8.7.1] asks the closed strata to be PL manifolds with
boundary; the pseudomanifold conditions are weaker (see
`SymplecticGeometry/AlgebraicTopology/SimplicialComplex/Pseudomanifold.lean`), so this class of
cells is wider than Pardon's (`ERRATA.md`, *Cells of MF-sets are wider than Pardon's PL manifolds
with cells*).

The facts about a cell that follow from its fields `subcomplex_le` and `stratum_le_iff` alone,
such as `SymplecticGeometry.PLCell.preimage_Iic` and `SymplecticGeometry.PLCell.subcomplex_mono`,
are those of any family of subcomplexes that triangulates the closed strata of a map, in
`SymplecticGeometry/Topology/PL/Triangulation/Stratified.lean`.

The **face** `SymplecticGeometry.PLCell.face X s` of a cell `X` at a stratum `s` is the closed
stratum `X.stratum ⁻¹' Iic s`, triangulated by the restriction of the triangulation of `X` to the
subcomplex of `s` (`SymplecticGeometry.OrderedTriangulation.restrict`) and stratified by the
strata below `s`, indexed by `Iic s`. Its pseudomanifold conditions are those of `X`, moved to
the vertices of the subcomplex of `s`
(`PreAbstractSimplicialComplex.isPseudomanifold_restrict_iff`,
`PreAbstractSimplicialComplex.pseudomanifoldBoundary_restrict`), and its stratification is that
of `X` restricted to the closed stratum (`TauCeti.IsStratification.restrictPreimage`). The
inclusion of a face is piecewise linear and maps strata onto strata.

An **isomorphism of cells** (`SymplecticGeometry.PLCell.Iso`) is a piecewise-linear homeomorphism
(`SymplecticGeometry.OrderedTriangulation.PLHomeomorph`) that maps strata to strata along an
order isomorphism of the index posets. Cells and their isomorphisms form a groupoid
(`SymplecticGeometry.PLCell.instGroupoid`), which is a concrete category
(`SymplecticGeometry.PLCell.instConcreteCategory`): a morphism `f : X ⟶ Y` maps a point `x` to
`f x`, and Mathlib's `CategoryTheory.id_apply` and `CategoryTheory.comp_apply` give the points of
identities and composites. The face of a cell at its greatest stratum is isomorphic to the cell,
and the face at `t` of the face at `s` is isomorphic to the face at `t`.

The model circle `SymplecticGeometry.PLCell.circle` is `AddCircle 1`, triangulated by
`SymplecticGeometry.OrderedTriangulation.addCircle`, with a single stratum.

Products of cells, their symmetry and associator, and the faces of products are in
`SymplecticGeometry/AlgebraicTopology/ChainModel/Cell/Prod/Basic.lean`.

## Main definitions

* `SymplecticGeometry.PLCell`: cells.
* `SymplecticGeometry.PLCell.face`: the face of a cell at a stratum.
* `SymplecticGeometry.PLCell.faceVal`: the inclusion of a face into the cell, as a continuous map.
* `SymplecticGeometry.PLCell.faceVertexEmb`: the inclusion of the vertices of a face into those
  of the cell.
* `SymplecticGeometry.PLCell.Iso`: isomorphisms of cells.
* `SymplecticGeometry.PLCell.instGroupoid`, `SymplecticGeometry.PLCell.instConcreteCategory`: the
  groupoid of cells, whose morphisms are the isomorphisms of cells, a concrete category.
* `SymplecticGeometry.PLCell.faceTopIso`: the face of a cell at its greatest stratum is
  isomorphic to the cell.
* `SymplecticGeometry.PLCell.faceFaceIso`: a face of a face of a cell is isomorphic to a face of
  the cell.
* `SymplecticGeometry.PLCell.faceFaceVertexEmb`: the inclusion of the vertices of a face of a
  face of a cell into those of the face of the cell at the same stratum, the map of vertices of
  `faceFaceIso`.
* `SymplecticGeometry.PLCell.faceSubcomplexOrderIso`: the faces of the triangulating complex of a
  face of a cell are the faces of the subcomplex of its stratum.
* `SymplecticGeometry.PLCell.circle`: the model circle.

## Main results

* `SymplecticGeometry.PLCell.isStratification`: the strata of a cell form a stratification in
  the sense of `TauCeti.IsStratification`.
* `SymplecticGeometry.PLCell.stratum_surjective`: every stratum of a cell is nonempty.
* The instances `CompactSpace X` and `T2Space X`: a cell is compact and Hausdorff.
* `SymplecticGeometry.PLCell.eq_of_stratum_le_of_subcomplex_eq_simplex`: if the subcomplex of a
  stratum is a single vertex, its closed stratum is a point;
  `SymplecticGeometry.PLCell.exists_subcomplex_eq_simplex_of_dim_eq_zero`: the subcomplex of a
  stratum of dimension `0` is a single vertex.
* `SymplecticGeometry.PLCell.isPLMap_face_val`: the inclusion of a face is piecewise linear;
  `SymplecticGeometry.PLCell.isPLMap_face_iff`: a map into a face is piecewise linear exactly when
  its composite with that inclusion is; `SymplecticGeometry.PLCell.isPLMap_face_inclusion`: the
  inclusion of a face into a larger face is piecewise linear.
* `SymplecticGeometry.PLCell.Iso.ext`: an isomorphism of cells is determined by its map of
  points.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open Set

namespace SymplecticGeometry

universe u

/-- A **cell**: a space `carrier` with an ordered triangulation and a stratification
`stratum : carrier → Idx` by a finite poset `Idx` with a greatest element, such that

* for each `s`, the closed stratum `stratum ⁻¹' Iic s` is the set of points whose barycentric
  coordinates are supported on a face of the subcomplex `subcomplex s` of the triangulating
  complex;
* each closed stratum is the closure of its open stratum `stratum ⁻¹' {s}`;
* each `subcomplex s` is an oriented pseudomanifold of dimension `dim s`, whose boundary
  subcomplex consists of the faces of the subcomplexes `subcomplex t` with `t < s`. -/
structure PLCell where
  /-- The underlying space. -/
  carrier : Type u
  /-- The topology of the underlying space. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The triangulation of the underlying space. -/
  triangulation : OrderedTriangulation carrier
  /-- The poset that indexes the strata. -/
  Idx : Type u
  /-- The order of the strata. -/
  [partialOrder : PartialOrder Idx]
  /-- There are finitely many strata. -/
  [finite : Finite Idx]
  /-- There is a greatest stratum. -/
  [orderTop : OrderTop Idx]
  /-- The stratum of each point. -/
  stratum : carrier → Idx
  /-- The subcomplex that triangulates each closed stratum. -/
  subcomplex : Idx → PreAbstractSimplicialComplex triangulation.ι
  /-- The subcomplexes are subcomplexes of the triangulating complex. -/
  subcomplex_le : ∀ s, subcomplex s ≤ triangulation.K.toPreAbstractSimplicialComplex
  /-- A point lies in the closed stratum of `s` exactly when the inverse of the triangulation
  homeomorphism sends it into the polyhedron of `subcomplex s`, the points whose barycentric
  coordinates are supported on a face of `subcomplex s`. -/
  stratum_le_iff : ∀ x s, stratum x ≤ s ↔
    triangulation.e.symm x ∈
      AbstractSimplicialComplex.realizationPolyhedron triangulation.K (subcomplex s)
  /-- Each closed stratum is the closure of its open stratum. -/
  closure_preimage_singleton : ∀ s, closure (stratum ⁻¹' {s}) = stratum ⁻¹' Iic s
  /-- The dimension of each stratum. -/
  dim : Idx → ℕ
  /-- Each closed stratum is an oriented pseudomanifold. -/
  isPseudomanifold : ∀ s, (subcomplex s).IsPseudomanifold (dim s)
  /-- The boundary of each closed stratum is the union of the closed strata below it. -/
  mem_pseudomanifoldBoundary_iff : ∀ s σ,
    σ ∈ (subcomplex s).pseudomanifoldBoundary (dim s) ↔ ∃ t < s, σ ∈ subcomplex t

namespace PLCell

attribute [instance] topologicalSpace partialOrder finite orderTop

/-- The strata of codimension one of a cell form a finite type, since a cell has finitely many
strata.

This is a `def`, to be made a local instance where it is needed, as `Fintype.ofFinite` is: the
strata of some cells, such as the standard simplices, already have a `Fintype` instance, which this
one does not agree with definitionally. -/
@[instance_reducible]
noncomputable def fintypeCodimOne (C : PLCell.{u}) :
    Fintype {s : C.Idx // C.dim ⊤ = C.dim s + 1} :=
  Fintype.ofFinite _

instance : CoeSort PLCell.{u} (Type u) :=
  ⟨carrier⟩

variable (X : PLCell.{u})

/-- A closed stratum of a cell is the image, under the triangulation homeomorphism, of the
polyhedron of its subcomplex. -/
theorem preimage_Iic (s : X.Idx) :
    X.stratum ⁻¹' Iic s =
      X.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K
        (X.subcomplex s) :=
  X.triangulation.preimage_Iic_of_stratum_le_iff X.stratum_le_iff s

/-- The closed strata of a cell are closed. -/
theorem isClosed_preimage_Iic (s : X.Idx) : IsClosed (X.stratum ⁻¹' Iic s) :=
  X.triangulation.isClosed_preimage_Iic_of_stratum_le_iff X.stratum_le_iff s

/-- The strata of a cell form a stratification. -/
theorem isStratification : TauCeti.IsStratification X.stratum :=
  TauCeti.isStratification_iff.mpr X.isClosed_preimage_Iic

/-- A cell is compact, being homeomorphic to the realization of a finite simplicial complex. -/
instance : CompactSpace X :=
  X.triangulation.compactSpace

/-- A cell is Hausdorff, being homeomorphic to the realization of a simplicial complex. -/
instance : T2Space X :=
  X.triangulation.t2Space

/-- The inverse of the triangulation homeomorphism sends every point of a cell into the
polyhedron of the subcomplex of the greatest stratum. -/
theorem e_symm_mem_realizationPolyhedron_subcomplex_top (x : X) :
    X.triangulation.e.symm x ∈
      AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K (X.subcomplex ⊤) :=
  (X.stratum_le_iff x ⊤).mp le_top

/-- A point lies in the closed stratum of `s` exactly when the support of its barycentric
coordinates is a face of the subcomplex of `s`. -/
theorem stratum_le_iff_support_mem (x : X) (s : X.Idx) :
    X.stratum x ≤ s ↔ (X.triangulation.e.symm x).val.support ∈ X.subcomplex s :=
  X.triangulation.stratum_le_iff_support_mem_of_stratum_le_iff X.stratum_le_iff x s

/-- The barycentric coordinates of each point of a cell are supported on a face of the
subcomplex of the point's own stratum. -/
theorem support_e_symm_mem_subcomplex_stratum (x : X) :
    (X.triangulation.e.symm x).val.support ∈ X.subcomplex (X.stratum x) :=
  (X.stratum_le_iff_support_mem x _).mp le_rfl

/-- A point lies in a closed stratum below `s` exactly when it corresponds, under the
triangulation homeomorphism, to a point of the polyhedron of the boundary subcomplex of the
subcomplex of `s`. -/
theorem stratum_lt_iff (x : X) (s : X.Idx) :
    X.stratum x < s ↔
      X.triangulation.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron
        X.triangulation.K ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)) := by
  rw [AbstractSimplicialComplex.mem_realizationPolyhedron, X.mem_pseudomanifoldBoundary_iff]
  exact ⟨fun h ↦ ⟨_, h, X.support_e_symm_mem_subcomplex_stratum x⟩,
    fun ⟨t, ht, hx⟩ ↦ ((X.stratum_le_iff_support_mem x t).mpr hx).trans_lt ht⟩

/-- The union of the closed strata below `s` is the image, under the triangulation homeomorphism,
of the polyhedron of the boundary subcomplex of the subcomplex of `s`. -/
theorem preimage_Iio (s : X.Idx) :
    X.stratum ⁻¹' Iio s =
      X.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K
        ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)) :=
  Set.ext fun x =>
    ((X.stratum_lt_iff x s).trans AbstractSimplicialComplex.mem_realizationPolyhedron).trans
      X.triangulation.mem_image_e_realizationPolyhedron.symm

/-- If the subcomplex of a stratum `s` of a cell is a single vertex, the closed stratum of `s` is a
point. -/
theorem eq_of_stratum_le_of_subcomplex_eq_simplex {s : X.Idx} {v : X.triangulation.ι}
    (hv : X.subcomplex s = PreAbstractSimplicialComplex.simplex {v}) {x y : X}
    (hx : X.stratum x ≤ s) (hy : X.stratum y ≤ s) : x = y := by
  have key {x : X} (hx : X.stratum x ≤ s) :
      X.triangulation.e.symm x = AbstractSimplicialComplex.vertex _ v := by
    rw [X.stratum_le_iff_support_mem, hv, PreAbstractSimplicialComplex.mem_simplex] at hx
    exact AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq _ _
      ((Finset.Nonempty.subset_singleton_iff hx.1).mp hx.2)
  exact X.triangulation.e.symm.injective ((key hx).trans (key hy).symm)

/-- The subcomplex of a stratum of dimension `0` of a cell is a single vertex. -/
theorem exists_subcomplex_eq_simplex_of_dim_eq_zero {s : X.Idx} (hs : X.dim s = 0) :
    ∃ v, X.subcomplex s = PreAbstractSimplicialComplex.simplex {v} :=
  PreAbstractSimplicialComplex.isPseudomanifold_zero_iff.mp (hs ▸ X.isPseudomanifold s)

/-- Every face `σ` of the triangulating complex of a cell is the support of the barycentric
coordinates of some point `x`, and the stratum of such a point lies below `s` exactly when `σ`
is a face of the subcomplex of `s`. -/
theorem exists_support_eq {σ : Finset X.triangulation.ι}
    (hσ : σ ∈ X.triangulation.K.toPreAbstractSimplicialComplex) :
    ∃ x : X, (X.triangulation.e.symm x).val.support = σ ∧
      ∀ s, X.stratum x ≤ s ↔ σ ∈ X.subcomplex s :=
  X.triangulation.exists_support_eq_of_stratum_le_iff X.stratum_le_iff hσ

/-- The subcomplexes of the strata of a cell are monotone in the stratum. -/
theorem subcomplex_mono {s t : X.Idx} (hst : s ≤ t) : X.subcomplex s ≤ X.subcomplex t :=
  X.triangulation.le_of_stratum_le_iff X.subcomplex_le X.stratum_le_iff hst

/-- The subcomplex of `t` lies in the boundary subcomplex of the subcomplex of `s`, for
`t < s`. -/
theorem subcomplex_le_pseudomanifoldBoundary {t s : X.Idx} (hts : t < s) :
    X.subcomplex t ≤ (X.subcomplex s).pseudomanifoldBoundary (X.dim s) :=
  fun σ hσ ↦ (X.mem_pseudomanifoldBoundary_iff s σ).mpr ⟨t, hts, hσ⟩

/-- The subcomplex of the greatest stratum of a cell is the whole triangulating complex. -/
theorem subcomplex_top :
    X.subcomplex ⊤ = X.triangulation.K.toPreAbstractSimplicialComplex :=
  X.triangulation.apply_top_of_stratum_le_iff X.subcomplex_le X.stratum_le_iff

/-- Every closed stratum of a cell is nonempty. -/
theorem nonempty_preimage_Iic (s : X.Idx) : (X.stratum ⁻¹' Iic s).Nonempty := by
  obtain ⟨σ, hσ, -⟩ := (X.isPseudomanifold s).exists_facet
  obtain ⟨x, -, hx⟩ := X.exists_support_eq (X.subcomplex_le s hσ)
  exact ⟨x, (hx s).mpr hσ⟩

/-- Every stratum of a cell is nonempty. -/
theorem stratum_surjective : Function.Surjective X.stratum := fun s => by
  have h := X.nonempty_preimage_Iic s
  rw [← X.closure_preimage_singleton s] at h
  exact closure_nonempty_iff.mp h

/-- A cell with at most one point has at most one stratum, since every stratum is
nonempty. -/
instance subsingleton_idx {X : PLCell.{u}} [Subsingleton X] : Subsingleton X.Idx :=
  X.stratum_surjective.subsingleton

/-! ### Faces -/

/-- The **face** of a cell `X` at a stratum `s`: the closed stratum `X.stratum ⁻¹' Iic s`,
triangulated by the restriction of the triangulation of `X` to the subcomplex of `s`, and
stratified by the strata of `X` below `s`, indexed by `Iic s` (`Set.restrictPreimage`). The
subcomplex of `t ≤ s` is that of `t` in `X`, on the vertices of the subcomplex of `s`, and its
dimension is that of `t` in `X`. The body is exposed so that the underlying space and the index
poset are the closed stratum and `Iic s` by definition. -/
@[expose]
def face (s : X.Idx) : PLCell.{u} where
  carrier := X.stratum ⁻¹' Iic s
  triangulation := X.triangulation.restrict (X.subcomplex s) (X.subcomplex_le s)
    (X.stratum ⁻¹' Iic s) (X.preimage_Iic s)
  Idx := Iic s
  stratum := (Iic s).restrictPreimage X.stratum
  subcomplex t := (X.subcomplex t).restrict (X.subcomplex s).vertices
  subcomplex_le t σ hσ :=
    (OrderedTriangulation.mem_restrict_K_iff _ _ _ σ).mpr <| X.subcomplex_mono t.property <|
      (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).mp hσ
  stratum_le_iff x t := by
    refine Subtype.coe_le_coe.symm.trans ((X.stratum_le_iff_support_mem x t).trans ?_)
    refine Iff.trans ?_ AbstractSimplicialComplex.mem_realizationPolyhedron.symm
    rw [← X.triangulation.map_support_restrict_e_symm (X.subcomplex_le s)
        (A := X.stratum ⁻¹' Iic s) (X.preimage_Iic s) x]
    exact (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ _).symm
  closure_preimage_singleton t := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      image_val_preimage_restrictPreimage, image_singleton, X.closure_preimage_singleton,
      preimage_restrictPreimage_Iic]
  dim t := X.dim t
  isPseudomanifold t :=
    (PreAbstractSimplicialComplex.isPseudomanifold_restrict_iff
      (PreAbstractSimplicialComplex.vertices_mono (X.subcomplex_mono t.property))).mpr
      (X.isPseudomanifold t)
  mem_pseudomanifoldBoundary_iff t σ :=
    (SetLike.ext_iff.mp (PreAbstractSimplicialComplex.pseudomanifoldBoundary_restrict
      (k := X.dim t) (PreAbstractSimplicialComplex.vertices_mono (X.subcomplex_mono t.property)))
      σ).trans <|
      (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).trans <|
      (X.mem_pseudomanifoldBoundary_iff t _).trans
        ⟨fun ⟨u, hu, hσ⟩ => ⟨⟨u, hu.le.trans t.property⟩, Subtype.mk_lt_mk.mpr hu,
            (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).mpr hσ⟩,
          fun ⟨u, hu, hσ⟩ => ⟨u, Subtype.coe_lt_coe.mpr hu,
            (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).mp hσ⟩⟩

/-- The inclusion of the vertices of the face of `X` at `s` into the vertices of `X`. -/
def faceVertexEmb (s : X.Idx) : (X.face s).triangulation.ι ↪ X.triangulation.ι :=
  Function.Embedding.subtype _

-- Exposed, since the maps built from it in other files, such as `MFSet.cellMapFamily`,
-- `MFSet.singularFace` and `CircleCell.face`, are computed with by `rfl` there and downstream.
/-- The inclusion of the face of `X` at `s` into `X`, as a continuous map. It is typed on
`X.face s`, unlike `ContinuousMap.subtypeVal _`, which is typed on the closed stratum of `s`, the
carrier of `X.face s` only by unfolding `PLCell.face`. -/
@[expose]
def faceVal (s : X.Idx) : C(X.face s, X) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

section Face

variable {X} {s : X.Idx}

/-- The inclusion of the vertices of the face of `X` at `s` sends a vertex to itself as a vertex
of `X`. -/
@[simp]
theorem faceVertexEmb_apply (v : (X.face s).triangulation.ι) :
    X.faceVertexEmb s v = Subtype.val (p := (· ∈ (X.subcomplex s).vertices)) v :=
  (rfl)

/-- The inclusion of the vertices of the face of `X` at `s` is the inclusion of the subtype of
vertices of `X` that are vertices of the subcomplex of `s`. -/
theorem faceVertexEmb_def :
    X.faceVertexEmb s = Function.Embedding.subtype (· ∈ (X.subcomplex s).vertices) :=
  (rfl)

/-- The inclusion of the vertices of the face of `X` at `s` into the vertices of `X` is strictly
monotone. -/
theorem strictMono_faceVertexEmb : StrictMono (X.faceVertexEmb s) := Subtype.val_strictMono _

/-- The inclusion of the face of `X` at `s` is `Subtype.val` on the closed stratum of `s`. -/
@[simp]
theorem coe_faceVal : ⇑(X.faceVal s) = Subtype.val :=
  (rfl)

/-- The inclusion of the face of `X` at `s` sends a point to itself as a point of `X`. -/
@[simp]
theorem faceVal_apply (x : X.face s) : X.faceVal s x = x.val :=
  (rfl)

/-- The triangulation of the face of `X` at `s` is the restriction of the triangulation of `X` to
the subcomplex of `s`. -/
theorem face_triangulation :
    (X.face s).triangulation = X.triangulation.restrict (X.subcomplex s) (X.subcomplex_le s)
      (X.stratum ⁻¹' Iic s) (X.preimage_Iic s) :=
  (rfl)

/-- The stratification of the face of `X` at `s` is that of `X`, restricted to the closed stratum
of `s`. -/
theorem face_stratum_eq :
    (X.face s).stratum = ((Iic s).restrictPreimage X.stratum : X.face s → (X.face s).Idx) :=
  (rfl)

/-- The greatest stratum of the face of `X` at `s` is `s`. -/
@[simp]
theorem coe_top_face : (⊤ : (X.face s).Idx).val = s :=
  (rfl)

/-- The stratum of a point of the face of `X` at `s` is its stratum in `X`. -/
@[simp]
theorem face_stratum (x : X.face s) : ((X.face s).stratum x).val = X.stratum x.val :=
  (rfl)

/-- The subcomplex of the stratum `t` of the face of `X` at `s` is the subcomplex of `t` in `X`,
on the vertices of the subcomplex of `s`. -/
theorem face_subcomplex (t : (X.face s).Idx) :
    (X.face s).subcomplex t = (X.subcomplex t.val).restrict (X.subcomplex s).vertices :=
  (rfl)

/-- A simplex of the face of `X` at `s` lies in the subcomplex of the stratum `t` of the face
exactly when its image in the vertices of `X` lies in the subcomplex of `t` in `X`. -/
@[simp]
theorem mem_face_subcomplex_iff (t : (X.face s).Idx) (σ : Finset (X.face s).triangulation.ι) :
    σ ∈ (X.face s).subcomplex t ↔
      σ.map (X.faceVertexEmb s) ∈ X.subcomplex t.val :=
  PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ _

/-- A set of vertices of the face of `X` at `s` is a face of its triangulating complex exactly
when, as a set of vertices of `X`, it is a face of the subcomplex of `s`. -/
theorem mem_face_triangulation_K_iff (σ : Finset (X.face s).triangulation.ι) :
    σ ∈ (X.face s).triangulation.K ↔ σ.map (X.faceVertexEmb s) ∈ X.subcomplex s := by
  rw [faceVertexEmb_def]
  exact OrderedTriangulation.mem_restrict_K_iff _ (X.subcomplex_le s) (X.preimage_Iic s) σ

/-- The inclusion of the vertices of the face of `X` at `s` is a bijection onto each face `σ` of
the subcomplex of `s` from the preimage of `σ`. -/
theorem bijOn_faceVertexEmb {σ : Finset X.triangulation.ι} (hσ : σ ∈ X.subcomplex s) :
    Set.BijOn (X.faceVertexEmb s) (X.faceVertexEmb s ⁻¹' σ) σ :=
  ⟨fun _ h ↦ h, (X.faceVertexEmb s).injective.injOn, fun a ha ↦
    ⟨⟨a, PreAbstractSimplicialComplex.coe_subset_vertices hσ ha⟩, ha, rfl⟩⟩

/-- A face `σ` of the subcomplex of `s`, read on the vertices of the face of `X` at `s`, as a face
of the triangulating complex of the face: the preimage of `σ` under the inclusion of vertices. -/
def facePreimage (σ : Finset X.triangulation.ι) (hσ : σ ∈ X.subcomplex s) :
    TauCeti.SetLike.Face (X.face s).triangulation.K :=
  ⟨σ.preimage (X.faceVertexEmb s) (bijOn_faceVertexEmb hσ).injOn,
    (mem_face_triangulation_K_iff _).mpr <| by
      rwa [Finset.map_eq_image, Finset.image_preimage_of_bij _ _ (bijOn_faceVertexEmb hσ)]⟩

/-- The face `facePreimage σ hσ` is the preimage of `σ` under the inclusion of vertices. -/
theorem coe_facePreimage (σ : Finset X.triangulation.ι) (hσ : σ ∈ X.subcomplex s) :
    (facePreimage σ hσ).val =
      σ.preimage (X.faceVertexEmb s) (X.faceVertexEmb s).injective.injOn :=
  (rfl)

/-- Pushed back to the vertices of `X`, the face `facePreimage σ hσ` is `σ`. -/
@[simp]
theorem map_coe_facePreimage (σ : Finset X.triangulation.ι) (hσ : σ ∈ X.subcomplex s) :
    (facePreimage σ hσ).val.map (X.faceVertexEmb s) = σ :=
  (Finset.map_eq_image _ _).trans (Finset.image_preimage_of_bij _ _ (bijOn_faceVertexEmb hσ))

/-- The preimage of the image of a face `τ` of the face of `X` at `s` under the inclusion of
vertices is `τ`. -/
@[simp]
theorem facePreimage_map_coe (τ : TauCeti.SetLike.Face (X.face s).triangulation.K)
    (h : τ.val.map (X.faceVertexEmb s) ∈ X.subcomplex s) :
    facePreimage (τ.val.map (X.faceVertexEmb s)) h = τ :=
  Subtype.ext ((coe_facePreimage _ _).trans (Finset.preimage_map _ _))

/-- The face `facePreimage σ hσ` has as many vertices as `σ`. -/
@[simp]
theorem card_coe_facePreimage (σ : Finset X.triangulation.ι) (hσ : σ ∈ X.subcomplex s) :
    (facePreimage σ hσ).val.card = σ.card := by
  rw [← Finset.card_map (X.faceVertexEmb s), map_coe_facePreimage]

variable (X s) in
/-- The faces of the triangulating complex of the face of `X` at `s` are the faces of the
subcomplex of `s`: a face goes to its image under the inclusion of vertices, and a face of the
subcomplex back to its preimage (`SymplecticGeometry.PLCell.facePreimage`). -/
def faceSubcomplexOrderIso :
    TauCeti.SetLike.Face (X.face s).triangulation.K ≃o
      {σ : TauCeti.SetLike.Face X.triangulation.K // σ.val ∈ X.subcomplex s} where
  toFun τ := ⟨⟨τ.val.map (X.faceVertexEmb s),
    X.subcomplex_le s ((mem_face_triangulation_K_iff _).mp τ.property)⟩,
    (mem_face_triangulation_K_iff _).mp τ.property⟩
  invFun σ := facePreimage σ.val.val σ.property
  left_inv τ := facePreimage_map_coe τ _
  right_inv σ := Subtype.ext (Subtype.ext (map_coe_facePreimage _ _))
  map_rel_iff' {τ τ'} := by
    simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk, TauCeti.SetLike.face_le_iff]
    exact Finset.map_subset_map

/-- The face `faceSubcomplexOrderIso s τ` is the image of `τ` under the inclusion of vertices. -/
@[simp]
theorem coe_coe_faceSubcomplexOrderIso_apply
    (τ : TauCeti.SetLike.Face (X.face s).triangulation.K) :
    (X.faceSubcomplexOrderIso s τ).val.val = τ.val.map (X.faceVertexEmb s) :=
  (rfl)

/-- The inverse of `faceSubcomplexOrderIso s` is `facePreimage`. -/
@[simp]
theorem faceSubcomplexOrderIso_symm_apply
    (σ : {σ : TauCeti.SetLike.Face X.triangulation.K // σ.val ∈ X.subcomplex s}) :
    (X.faceSubcomplexOrderIso s).symm σ = facePreimage σ.val.val σ.property :=
  (rfl)

/-- The stratum `t` of the face of `X` at `s` has the dimension of `t` in `X`. -/
@[simp]
theorem face_dim (t : (X.face s).Idx) : (X.face s).dim t = X.dim t.val :=
  (rfl)

/-- A point of the face of `X` at `s` lies in the closed stratum of `t` of the face exactly when
it lies in that of `t` in `X`. -/
@[simp]
theorem face_stratum_le_iff {x : X.face s} {t : (X.face s).Idx} :
    (X.face s).stratum x ≤ t ↔ X.stratum x.val ≤ t.val :=
  Subtype.coe_le_coe.symm

/-- The inclusion of vertices `faceVertexEmb s` realizes the inclusion of the face of `X` at `s`
into `X`: the barycentric coordinates of a point of the face in `X` are its coordinates in the
face, pushed forward along `faceVertexEmb s`. -/
theorem realizes_faceVertexEmb :
    (X.face s).triangulation.Realizes X.triangulation (X.faceVertexEmb s) Subtype.val :=
  X.triangulation.realizes_restrict_val (X.subcomplex_le s) (X.preimage_Iic s)

/-- Pushed forward along the inclusion of vertices, the barycentric coordinates of a point `x` of
the face of `X` at `s` are those of `x` in `X`. -/
theorem face_e_symm_val (x : X.face s) :
    Finsupp.mapDomain (X.faceVertexEmb s) ((X.face s).triangulation.e.symm x).val =
      (X.triangulation.e.symm x.val).val :=
  (OrderedTriangulation.realizes_iff.mp realizes_faceVertexEmb x).symm

/-- The barycentric coordinates of a point `x` of the face of `X` at `s` are those of `x` in `X`,
read on the vertices of the face. -/
theorem face_coord (x : X.face s) :
    (X.face s).triangulation.coord x = X.triangulation.coord x.val ∘ X.faceVertexEmb s := by
  funext v
  rw [OrderedTriangulation.coord_apply, Function.comp_apply, OrderedTriangulation.coord_apply,
    ← face_e_symm_val, Finsupp.mapDomain_apply_of_injective (X.faceVertexEmb s).injective]

/-- The point of `X` given by a point `y` of the realization of the complex of the face of `X`
at `s` has the barycentric coordinates of `y`, pushed forward along the inclusion of
vertices. -/
theorem symm_face_e_val (y : AbstractSimplicialComplex.Realization (X.face s).triangulation.K) :
    (X.triangulation.e.symm ((X.face s).triangulation.e y).val).val =
      Finsupp.mapDomain (X.faceVertexEmb s) y.val :=
  X.triangulation.symm_restrict_e_val (X.subcomplex_le s) (A := X.stratum ⁻¹' Iic s)
    (X.preimage_Iic s) y

/-- The stratification of the face of `X` at `s` is the restriction of the stratification of `X`
to the closed stratum of `s` (`TauCeti.IsStratification.restrictPreimage`). -/
theorem isStratification_face :
    (X.face s).isStratification = X.isStratification.restrictPreimage (Iic s) :=
  (rfl)

/-- The inclusion of the face of `X` at `s` into `X` is piecewise linear. -/
theorem isPLMap_face_val :
    (X.face s).triangulation.IsPLMap X.triangulation (Subtype.val : X.face s → X) :=
  realizes_faceVertexEmb.isPLMap

/-- A map into the face of `X` at `s` is piecewise linear exactly when its composite with the
inclusion of the face into `X` is piecewise linear. -/
theorem isPLMap_face_iff {N : Type*} [TopologicalSpace N] {r : OrderedTriangulation N}
    {f : N → X.face s} :
    r.IsPLMap (X.face s).triangulation f ↔ r.IsPLMap X.triangulation (Subtype.val ∘ f) :=
  X.triangulation.isPLMap_restrict_right_iff (X.subcomplex_le s) (X.preimage_Iic s)

/-- For strata `t ≤ s`, the inclusion of the face of `X` at `t` into the face of `X` at `s` is
piecewise linear for the triangulations of the two faces. -/
theorem isPLMap_face_inclusion {t : X.Idx} (hts : t ≤ s) :
    (X.face t).triangulation.IsPLMap (X.face s).triangulation
      (fun x => (⟨x.val, x.property.trans hts⟩ : X.face s)) :=
  isPLMap_face_iff.mpr isPLMap_face_val

/-- The inclusion of the face of `X` at `s` into `X` maps the stratum of index `t` of the face
onto the stratum of index `t` of `X`. -/
theorem image_val_face_preimage_singleton (t : (X.face s).Idx) :
    (Subtype.val : X.face s → X) '' ((X.face s).stratum ⁻¹' {t}) = X.stratum ⁻¹' {t.val} :=
  (image_val_preimage_restrictPreimage _).trans (congrArg _ (image_singleton (a := t)))

end Face

/-! ### Isomorphisms of cells -/

/-- An **isomorphism of cells** from `X` to `Y`: a piecewise-linear homeomorphism of the
underlying spaces and an order isomorphism of the index posets of the strata such that the
homeomorphism maps the stratum of index `s` onto the stratum of index `idxIso s`. -/
structure Iso (X Y : PLCell.{u}) where
  /-- The underlying piecewise-linear homeomorphism. -/
  toPLHomeomorph : OrderedTriangulation.PLHomeomorph X.triangulation Y.triangulation
  /-- The order isomorphism of the index posets. -/
  idxIso : X.Idx ≃o Y.Idx
  /-- The homeomorphism maps strata to strata. -/
  stratum_apply' : ∀ x, Y.stratum (toPLHomeomorph x) = idxIso (X.stratum x)

namespace Iso

variable {X} {Y Z W : PLCell.{u}}

instance : EquivLike (Iso X Y) X Y where
  coe f := f.toPLHomeomorph
  inv f := f.toPLHomeomorph.symm
  left_inv f := f.toPLHomeomorph.symm_apply_apply
  right_inv f := f.toPLHomeomorph.apply_symm_apply
  coe_injective' f g h _ := by
    obtain ⟨f, φ, hf⟩ := f
    obtain ⟨g, ψ, hg⟩ := g
    obtain rfl : f = g := OrderedTriangulation.PLHomeomorph.ext (congrFun h)
    obtain rfl : φ = ψ := OrderIso.ext <| funext fun s => by
      obtain ⟨x, rfl⟩ := X.stratum_surjective s
      rw [← hf, ← hg]
    rfl

instance : HomeomorphClass (Iso X Y) X Y where
  map_continuous f := f.toPLHomeomorph.toHomeomorph.continuous
  inv_continuous f := f.toPLHomeomorph.symm.toHomeomorph.continuous

/-- An isomorphism of cells is determined by its map of points: the order isomorphism of the
strata is then determined, since every stratum is nonempty. -/
@[ext]
theorem ext {f g : Iso X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

theorem toPLHomeomorph_injective :
    Function.Injective (toPLHomeomorph : Iso X Y → _) := fun _ _ h =>
  ext fun x => congrArg (· x) h

end Iso

/-! ### The groupoid of cells -/

section Groupoid

open CategoryTheory OrderedTriangulation

variable {X} {Y Z : PLCell.{u}}

/-- Cells form a groupoid whose morphisms are the isomorphisms of cells. The identity of `X`
is the identity of its points and of its indices; the composite `f ≫ g` and the inverse `inv f`
are the composites and the inverses of the piecewise-linear homeomorphisms and of the order
isomorphisms of the indices. -/
instance instGroupoid : Groupoid.{u} PLCell.{u} where
  Hom := Iso
  id X :=
    { toPLHomeomorph := OrderedTriangulation.PLHomeomorph.refl X.triangulation
      idxIso := OrderIso.refl X.Idx
      stratum_apply' x := by simp }
  comp f g :=
    { toPLHomeomorph := f.toPLHomeomorph.trans g.toPLHomeomorph
      idxIso := f.idxIso.trans g.idxIso
      stratum_apply' x := by
        rw [OrderedTriangulation.PLHomeomorph.trans_apply, g.stratum_apply', f.stratum_apply',
          OrderIso.trans_apply] }
  inv {X Y} f :=
    { toPLHomeomorph := f.toPLHomeomorph.symm
      idxIso := f.idxIso.symm
      stratum_apply' := PLHomeomorph.stratum_symm_apply f.stratum_apply' }
  id_comp _ := Iso.toPLHomeomorph_injective (PLHomeomorph.refl_trans _)
  comp_id _ := Iso.toPLHomeomorph_injective (PLHomeomorph.trans_refl _)
  assoc _ _ _ := Iso.toPLHomeomorph_injective (PLHomeomorph.trans_assoc _ _ _)
  inv_comp _ := Iso.toPLHomeomorph_injective (PLHomeomorph.symm_trans_self _)
  comp_inv _ := Iso.toPLHomeomorph_injective (PLHomeomorph.self_trans_symm _)

/-- The piecewise-linear homeomorphism of the identity of a cell is the identity. -/
@[simp]
theorem id_toPLHomeomorph (X : PLCell.{u}) :
    Iso.toPLHomeomorph (𝟙 X) = OrderedTriangulation.PLHomeomorph.refl X.triangulation :=
  (rfl)

/-- The piecewise-linear homeomorphism of a composite of isomorphisms of cells is the composite
of their piecewise-linear homeomorphisms. -/
@[simp]
theorem comp_toPLHomeomorph (f : X ⟶ Y) (g : Y ⟶ Z) :
    Iso.toPLHomeomorph (f ≫ g) = f.toPLHomeomorph.trans g.toPLHomeomorph :=
  (rfl)

/-- The piecewise-linear homeomorphism of the inverse of an isomorphism of cells is the inverse
of its piecewise-linear homeomorphism. -/
@[simp]
theorem inv_toPLHomeomorph (f : X ⟶ Y) : Iso.toPLHomeomorph (inv f) = f.toPLHomeomorph.symm := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- The groupoid of cells is a concrete category: a morphism `f : X ⟶ Y` is the isomorphism of
cells `f`, so it maps a point `x` of `X` to the point `f x` of `Y`. -/
instance instConcreteCategory : ConcreteCategory.{u} PLCell.{u} Iso where
  hom f := f
  ofHom f := f
  id_apply x := congrFun (PLHomeomorph.coe_refl _) x
  comp_apply f g x := congrFun (PLHomeomorph.coe_trans f.toPLHomeomorph g.toPLHomeomorph) x

/-- A morphism of the groupoid of cells, as a bundled map, is the isomorphism of cells itself. -/
theorem hom_def (f : X ⟶ Y) : ConcreteCategory.hom f = f :=
  (rfl)

/-- The morphism of the groupoid of cells built from a piecewise-linear homeomorphism `h` and an
order isomorphism of the indices maps points by `h`. -/
@[simp]
theorem Iso.coe_mk (h : OrderedTriangulation.PLHomeomorph X.triangulation Y.triangulation)
    (φ : X.Idx ≃o Y.Idx) (hh : ∀ x, Y.stratum (h x) = φ (X.stratum x)) :
    ⇑(ConcreteCategory.hom (C := PLCell) (X := X) (Y := Y) (Iso.mk h φ hh)) = h :=
  (rfl)

/-- The map of points of the piecewise-linear homeomorphism of a morphism `f` of the groupoid
of cells is the map of points of `f`. -/
@[simp]
theorem Iso.coe_toPLHomeomorph (f : X ⟶ Y) : ⇑f.toPLHomeomorph = ⇑(ConcreteCategory.hom f) :=
  (rfl)

/-- A morphism `f` of the groupoid of cells maps a point of the stratum of index `s` into the
stratum of index `f.idxIso s`. -/
@[simp]
theorem Iso.stratum_apply (f : X ⟶ Y) (x : X) : Y.stratum (f x) = f.idxIso (X.stratum x) :=
  f.stratum_apply' x

/-- The map of points of a morphism of the groupoid of cells is piecewise linear. -/
theorem Iso.isPLMap (f : X ⟶ Y) :
    X.triangulation.IsPLMap Y.triangulation ⇑(ConcreteCategory.hom f) :=
  f.toPLHomeomorph.isPLMap

/-- An isomorphism of cells, as a morphism of the groupoid of cells, is itself. -/
theorem ofHom_def (f : Iso X Y) : (ConcreteCategory.ofHom f : X ⟶ Y) = f :=
  (rfl)

/-- The map of indices of a morphism `f` of the groupoid of cells, read as a bundled map, is that
of `f`. -/
@[simp]
theorem idxIso_hom (f : X ⟶ Y) : Iso.idxIso (ConcreteCategory.hom f) = Iso.idxIso f :=
  (rfl)

/-- The piecewise-linear homeomorphism of a morphism `f` of the groupoid of cells, read as a
bundled map, is that of `f`. -/
@[simp]
theorem toPLHomeomorph_hom (f : X ⟶ Y) :
    Iso.toPLHomeomorph (ConcreteCategory.hom f) = Iso.toPLHomeomorph f :=
  (rfl)

/-- The map of indices of the identity of a cell is the identity. -/
@[simp]
theorem id_idxIso (X : PLCell.{u}) : Iso.idxIso (𝟙 X) = OrderIso.refl X.Idx :=
  (rfl)

/-- The map of indices of the identity of a cell fixes every stratum. -/
theorem id_idxIso_apply (X : PLCell.{u}) (s : X.Idx) : Iso.idxIso (𝟙 X) s = s :=
  (rfl)

/-- The inverse of the identity of a cell fixes every point. -/
theorem inv_id_apply (X : PLCell.{u}) (x : X) : inv (𝟙 X) x = x :=
  (ConcreteCategory.congr_hom IsIso.inv_id x).trans (ConcreteCategory.id_apply x)

/-- The map of indices of a composite of isomorphisms of cells is the composite of their maps of
indices. -/
@[simp]
theorem comp_idxIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    Iso.idxIso (f ≫ g) = (Iso.idxIso f).trans (Iso.idxIso g) :=
  (rfl)

/-- The map of indices of the inverse of an isomorphism of cells is the inverse of its map of
indices. -/
@[simp]
theorem inv_idxIso (f : X ⟶ Y) : Iso.idxIso (inv f) = (Iso.idxIso f).symm := by
  rw [← Groupoid.inv_eq_inv]
  rfl

end Groupoid

/-! ### The face of the greatest stratum and faces of faces -/

section FaceIso

open CategoryTheory

/-- The face of a cell `X` at its greatest stratum is isomorphic to `X`: the map of points is the
inclusion of the closed stratum of `⊤`, which is all of `X`, and the map of indices is the order
isomorphism `Set.Iic ⊤ ≃o X.Idx` (`OrderIso.IicTop`). -/
def faceTopIso (X : PLCell.{u}) : X.face ⊤ ⟶ X where
  toPLHomeomorph :=
    { toHomeomorph := (Homeomorph.setCongr (by rw [Iic_top, preimage_univ])).trans
        (Homeomorph.Set.univ X)
      isPLMap := isPLMap_face_val }
  idxIso := OrderIso.IicTop
  stratum_apply' _ := (rfl)

/-- The isomorphism from the face of `X` at `⊤` to `X` maps a point to itself. -/
-- The equation is at the type of `Subtype.val`: it is the type of the coercion only by unfolding
-- `PLCell.face`, so at that type `simp` would rewrite the left side but not close `a = a`.
@[simp]
theorem coe_faceTopIso (X : PLCell.{u}) :
    @Eq ((X.stratum ⁻¹' Set.Iic ⊤ : Set X) → X) ⇑X.faceTopIso Subtype.val :=
  (rfl)

/-- The inverse of the isomorphism from the face of `X` at `⊤` to `X` maps a point to
itself. -/
@[simp]
theorem inv_faceTopIso_apply_coe (X : PLCell.{u}) (x : X) : (inv X.faceTopIso x).val = x :=
  (congrFun X.coe_faceTopIso _).symm.trans (IsIso.inv_hom_id_apply X.faceTopIso x)

/-- The isomorphism from the face of `X` at `⊤` to `X` maps the stratum of index `t` to that
of index `t`. -/
@[simp]
theorem faceTopIso_idxIso_apply (X : PLCell.{u}) (t : (X.face ⊤).Idx) :
    X.faceTopIso.idxIso t = t.val :=
  (rfl)

/-- The inverse of the order isomorphism of the indices of `X.faceTopIso` maps an index to
itself. -/
@[simp]
theorem faceTopIso_idxIso_symm_apply_coe (X : PLCell.{u}) (t : X.Idx) :
    (X.faceTopIso.idxIso.symm t).val = t :=
  (rfl)

/-- The inclusion of the vertices of the face at `t` of the face of `X` at `s` into the vertices
of the face of `X` at `t.val`: both are vertices of `X`, and a vertex of the face of the face is a
vertex of the subcomplex of `t.val`. -/
def faceFaceVertexEmb (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx) :
    ((X.face s).face t).triangulation.ι ↪ (X.face t.val).triangulation.ι where
  toFun v := ⟨v.val.val, by
    have hv := (mem_face_subcomplex_iff t {v.val}).mp
      (PreAbstractSimplicialComplex.mem_vertices.mp v.property)
    rw [Finset.map_singleton, faceVertexEmb_apply] at hv
    exact PreAbstractSimplicialComplex.mem_vertices.mpr hv⟩
  inj' _ _ h := Subtype.val_injective (Subtype.val_injective (congrArg Subtype.val h :))

/-- The inclusion of the vertices of a face of a face of `X` into those of the face of `X` at the
same stratum sends a vertex to itself as a vertex of `X`. -/
@[simp]
theorem faceFaceVertexEmb_apply_coe (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx)
    (v : ((X.face s).face t).triangulation.ι) : (X.faceFaceVertexEmb s t v).val = v.val.val :=
  (rfl)

/-- The inclusion of the vertices of the face at `t` of the face of `X` at `s` into those of `X`
through the face of `X` at `t.val` is the inclusion through the face of `X` at `s`. -/
theorem faceFaceVertexEmb_trans_faceVertexEmb (X : PLCell.{u}) (s : X.Idx)
    (t : (X.face s).Idx) :
    (X.faceFaceVertexEmb s t).trans (X.faceVertexEmb t.val) =
      ((X.face s).faceVertexEmb t).trans (X.faceVertexEmb s) :=
  (rfl)

/-- The inclusion of the vertices of the face at `t` of the face of `X` at `s` into those of the
face of `X` at `t.val` is strictly monotone. -/
theorem strictMono_faceFaceVertexEmb (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx) :
    StrictMono (X.faceFaceVertexEmb s t) := by
  intro a b hab
  rw [← (strictMono_faceVertexEmb (s := t.val)).lt_iff_lt, ← Function.Embedding.trans_apply,
    ← Function.Embedding.trans_apply, faceFaceVertexEmb_trans_faceVertexEmb]
  exact (strictMono_faceVertexEmb.comp strictMono_faceVertexEmb) hab

/-- The map of vertices `faceFaceVertexEmb` realizes the map from the face at `t` of the face of
`X` at `s` to the face of `X` at `t.val` that forgets that a point lies in the closed stratum of
`s`. It is the map of points of `faceFaceIso`, and gives both its `isPLMap` field and
`realizes_faceFaceIso`. -/
private theorem realizes_faceFaceIsoFun (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx) :
    ((X.face s).face t).triangulation.Realizes (X.face t.val).triangulation
      (X.faceFaceVertexEmb s t)
      (fun x => (⟨x.val.val, face_stratum_le_iff.mp x.property⟩ : X.face t.val)) := by
  refine OrderedTriangulation.Realizes.of_comp (X.faceVertexEmb t.val).injective
    realizes_faceVertexEmb ?_
  rw [← Function.Embedding.coe_trans, faceFaceVertexEmb_trans_faceVertexEmb,
    Function.Embedding.coe_trans]
  -- Read in `X`, the map is the inclusion of the face at `t` of the face at `s`.
  exact realizes_faceVertexEmb.comp realizes_faceVertexEmb

/-- The face at `t` of the face of `X` at `s` is isomorphic to the face of `X` at `t`: the map of
points forgets that a point lies in the closed stratum of `s`, and the map of indices identifies
the indices below `t` in `Set.Iic s` with those below `t` in `X.Idx`. -/
def faceFaceIso (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx) :
    (X.face s).face t ⟶ X.face t.val where
  toPLHomeomorph :=
    { toHomeomorph :=
        { toFun x := ⟨x.val.val, face_stratum_le_iff.mp x.property⟩
          invFun y := ⟨⟨y.val, y.property.trans t.property⟩, face_stratum_le_iff.mpr y.property⟩
          left_inv _ := rfl
          right_inv _ := rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      isPLMap := (realizes_faceFaceIsoFun X s t).isPLMap }
  idxIso :=
    { toFun u := ⟨u.val.val, u.property⟩
      invFun u := ⟨⟨u.val, u.property.trans t.property⟩, u.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  stratum_apply' _ := (rfl)

/-- The isomorphism from a face of a face of `X` to a face of `X` maps a point to itself. -/
@[simp]
theorem faceFaceIso_apply_coe (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx)
    (x : (X.face s).face t) : (X.faceFaceIso s t x).val = x.val.val :=
  (rfl)

/-- The map of vertices `faceFaceVertexEmb` realizes the isomorphism from the face at `t` of the
face of `X` at `s` to the face of `X` at `t.val`: the barycentric coordinates of the image of a
point are those of the point, pushed forward along `faceFaceVertexEmb`. -/
theorem realizes_faceFaceIso (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx) :
    ((X.face s).face t).triangulation.Realizes (X.face t.val).triangulation
      (X.faceFaceVertexEmb s t) (X.faceFaceIso s t) :=
  realizes_faceFaceIsoFun X s t

/-- The inverse of the isomorphism from a face of a face of `X` to a face of `X` maps a point
to itself. -/
@[simp]
theorem inv_faceFaceIso_apply_coe_coe (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx)
    (y : X.face t.val) : (inv (X.faceFaceIso s t) y).val.val = y.val :=
  (X.faceFaceIso_apply_coe s t _).symm.trans
    (congrArg Subtype.val (IsIso.inv_hom_id_apply (X.faceFaceIso s t) y))

/-- The isomorphism from a face of a face of `X` to a face of `X` maps the stratum of index
`u` to that of index `u`. -/
@[simp]
theorem faceFaceIso_idxIso_apply_coe (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx)
    (u : ((X.face s).face t).Idx) : ((X.faceFaceIso s t).idxIso u).val = u.val.val :=
  (rfl)

/-- The inverse of the order isomorphism of the indices of `X.faceFaceIso s t` maps an index to
itself. -/
@[simp]
theorem faceFaceIso_idxIso_symm_apply_coe_coe (X : PLCell.{u}) (s : X.Idx)
    (t : (X.face s).Idx) (u : (X.face t.val).Idx) :
    ((X.faceFaceIso s t).idxIso.symm u).val.val = u.val :=
  (rfl)

end FaceIso

/-! ### The model circle -/

open AbstractSimplicialComplex in
/-- The **model circle**: `AddCircle 1`, triangulated by the boundary of the standard
`2`-simplex (`OrderedTriangulation.addCircle`), with a single stratum of dimension `1`. It is
`implicit_reducible`, so that its points unify with those of `AddCircle 1` when implicit arguments
are unified, as when they are added to points of `AddCircle 1`. -/
@[expose, implicit_reducible]
def circle : PLCell.{0} where
  carrier := AddCircle (1 : ℝ)
  triangulation := OrderedTriangulation.addCircle
  Idx := Unit
  stratum _ := ()
  subcomplex _ := OrderedTriangulation.addCircle.K.toPreAbstractSimplicialComplex
  subcomplex_le _ := le_rfl
  stratum_le_iff x _ := iff_of_true le_rfl (mem_realizationPolyhedron.mpr (support_mem _ _))
  closure_preimage_singleton _ := by simp
  dim _ := 1
  -- The complex of `OrderedTriangulation.addCircle` is `standardSuccSimplexBoundary 1` by
  -- definition, on the vertex type `Fin (1 + 2)`; the statements below are about the latter.
  isPseudomanifold _ := isPseudomanifold_standardSuccSimplexBoundary_one
  mem_pseudomanifoldBoundary_iff _ σ := by
    have h : OrderedTriangulation.addCircle.K.toPreAbstractSimplicialComplex.pseudomanifoldBoundary
        1 = ⊥ :=
      pseudomanifoldBoundary_standardSuccSimplexBoundary_one
    simp [h, PreAbstractSimplicialComplex.notMem_bot]

/-- The model circle has a single stratum. With this instance, `simp` proves
`circle.stratum x ≤ s` for every `s : circle.Idx`. -/
instance : Unique circle.Idx :=
  inferInstanceAs (Unique Unit)

/-- The model circle is triangulated by `OrderedTriangulation.addCircle`. It is not a `simp`
lemma: the simp-normal form of the vertex type of `circle` is `circle.triangulation.ι`, in which
the lemmas about `circle.orientation ⊤` are stated, and rewriting it inside their terms would stop
them from matching. -/
theorem circle_triangulation : circle.triangulation = OrderedTriangulation.addCircle :=
  (rfl)

/-- Every point of the model circle lies in its single stratum, the top one. -/
@[simp]
theorem circle_stratum (x : circle) : circle.stratum x = ⊤ :=
  (rfl)

/-- The closed stratum of the model circle is triangulated by the whole boundary of the standard
`2`-simplex. -/
@[simp]
theorem circle_subcomplex (s : circle.Idx) :
    circle.subcomplex s = OrderedTriangulation.addCircle.K.toPreAbstractSimplicialComplex :=
  (rfl)

/-- The stratum of the model circle has dimension `1`. -/
@[simp]
theorem circle_dim (s : circle.Idx) : circle.dim s = 1 :=
  (rfl)

/-- The model circle has no stratum of codimension one, since its single stratum is the top one. -/
instance isEmpty_codimOne_circle :
    IsEmpty {s : circle.Idx // circle.dim ⊤ = circle.dim s + 1} :=
  ⟨fun s => by simpa using s.property⟩

end PLCell

end SymplecticGeometry

end
