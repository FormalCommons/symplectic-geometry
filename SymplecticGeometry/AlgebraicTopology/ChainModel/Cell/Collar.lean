/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.UpperLower.Principal
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.ToPLCell
public import SymplecticGeometry.Topology.PL.Triangulation.Prod
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import SymplecticGeometry.Topology.PL.Triangulation.Collar
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
import SymplecticGeometry.Topology.PL.Triangulation.Local
import TauCeti.Geometry.Manifold.Boundary.Collar.Deformation

/-!
# Collared cells

The **boundary** `SymplecticGeometry.PLCell.boundary X` of a cell `X` is the union of its proper
closed strata, the points whose stratum is not the greatest one. It is the set of points whose
barycentric coordinates are supported on the pseudomanifold boundary of the subcomplex of the
greatest stratum (`SymplecticGeometry.PLCell.preimage_Iio` at the greatest stratum), so it is
triangulated by the restriction of the triangulation of `X` to that subcomplex
(`SymplecticGeometry.PLCell.boundaryTriangulation`). It is also the preimage of the lower
set of the strata below the greatest one
(`SymplecticGeometry.PLCell.boundary_eq_preimage_lowerSet_Iio`).

A **collar of the boundary** (`SymplecticGeometry.PLCell.BoundaryCollar`) is a map
`c : ∂X × Δ¹ → X`, with `Δ¹` the standard `1`-simplex, which is

* piecewise linear for the product of the triangulation of `∂X` with that of `Δ¹`
  (`SymplecticGeometry.OrderedTriangulation.prod`);
* injective;
* a topological collar of `∂X` in the sense of Tau Ceti (`TauCeti.IsCollar`) on the half-open
  part `∂X × [0, 1)`, read through the parametrization `Convexity.StdSimplex.homeomorphI` of `Δ¹`
  by the unit interval: an open embedding, equal to the inclusion of `∂X` at `0`.

Injectivity and the value at `0` make a collar valued in the open greatest stratum off `∂X × {0}`
(`SymplecticGeometry.PLCell.BoundaryCollar.stratum_apply_of_ne`).

The open embedding makes the image of `∂X × [0, 1)` open in `X`
(`SymplecticGeometry.PLCell.BoundaryCollar.isOpen_image_setOf_lt`), so that its complement is a
closed set meeting the image of the collar only along `c(∂X × {1})`
(`SymplecticGeometry.PLCell.BoundaryCollar.range_inter_compl_image_setOf_lt_one`), and the image
of `c` is a neighbourhood of `∂X` (`SymplecticGeometry.PLCell.BoundaryCollar.range_mem_nhdsSet`).

As an injective piecewise-linear map, a collar is a closed embedding
(`SymplecticGeometry.PLCell.BoundaryCollar.isClosedEmbedding`, by the general fact
`SymplecticGeometry.OrderedTriangulation.IsPLMap.isClosedEmbedding`), so a homeomorphism onto
its image, which is closed. Its inverse on the image is piecewise linear in barycentric
coordinates, by the general fact for injective piecewise-linear maps
(`SymplecticGeometry.OrderedTriangulation.IsPLMap.exists_isPLOn_leftInverse`).

A collar `c` gives a map `X × Δ¹ → X` that pushes points along the collar, away from the
boundary (`SymplecticGeometry.PLCell.BoundaryCollar.push`): at the time `u` it sends `c (y, b)` to
`c (y, max b (u / 4 + b / 2))` (`SymplecticGeometry.collarPushParam`) and fixes the points off
the image of `c`. It is the identity at `u = 0`, injective at each time, and maps the image of
`c` into itself. It is piecewise linear
(`SymplecticGeometry.PLCell.BoundaryCollar.isPLMap_push`): it is read through the collar on the
open image of `∂X × [0, 1)`, and is the first projection off the closed image of
`∂X × [0, 1/2]`, as the push of a parameter `b ≥ 1/2` is `b`; the two descriptions glue by
`SymplecticGeometry.OrderedTriangulation.isPLMap_of_forall_exists_isPLMap_comp`. The definition
by `Function.extend` and the proof by gluing these two open sets adapt, from continuity to
piecewise linearity, the push that Tau Ceti uses for `TauCeti.IsCollar.complHomotopyEquiv`
(`TauCeti/Geometry/Manifold/Boundary/Collar/Retraction.lean`). This is the
second coordinate of the collar of the boundary of a product of cells on the side where the
first factor is in its boundary, built by rounding the corner.

A cell is **collared** (`SymplecticGeometry.PLCell.IsCollared`) when the boundary of each of its
faces has a collar. This is the conclusion of the collaring theorem of PL topology
[RourkeSanderson1972, Chapter 2], asked as a hypothesis: Pardon [Pardon2016, §8.7] asks the cells
of his MF-sets to be PL manifolds with cells, for which it holds, and his proof of Lemma 8.7.7
uses it to extend triangulations from the boundary of a cell over the cell. Here:

* collars are carried along piecewise-linear homeomorphisms that map the boundary onto the
  boundary (`SymplecticGeometry.PLCell.BoundaryCollar.mapPLHomeomorph`), whatever they do to the
  other strata, and in particular along isomorphisms of cells
  (`SymplecticGeometry.PLCell.BoundaryCollar.map`),
  so collared cells are closed under isomorphisms (`SymplecticGeometry.PLCell.IsCollared.of_iso`),
  in particular under passing to the cell of a PL triangulation or of a retriangulation
  (`SymplecticGeometry.PLCell.PLTriangulation.isCollared_toPLCell`);
* a face of a face of `X` is isomorphic to a face of `X` (`SymplecticGeometry.PLCell.faceFaceIso`),
  so the faces of a collared cell are collared (`SymplecticGeometry.PLCell.IsCollared.face`);
* a cell with one stratum has empty boundary, and an empty boundary has a collar
  (`SymplecticGeometry.PLCell.BoundaryCollar.ofIsEmpty`, as `TauCeti.isCollared_of_isEmpty`), so
  cells with one stratum, the model circle among them, are collared
  (`SymplecticGeometry.PLCell.isCollared_of_subsingleton`,
  `SymplecticGeometry.PLCell.isCollared_circle`).

## Main definitions

* `SymplecticGeometry.PLCell.boundary`, `SymplecticGeometry.PLCell.boundaryTriangulation`: the
  boundary of a cell and its triangulation.
* `SymplecticGeometry.PLCell.restrictBoundary`: a piecewise-linear homeomorphism that maps the
  boundary onto the boundary, restricted to the boundaries.
* `SymplecticGeometry.PLCell.Iso.boundaryPLHomeomorph`: an isomorphism of cells restricted to
  the boundaries, a piecewise-linear homeomorphism.
* `SymplecticGeometry.PLCell.BoundaryCollar`: collars of the boundary of a cell.
* `SymplecticGeometry.PLCell.BoundaryCollar.mapPLHomeomorph`: the collar carried along a
  piecewise-linear homeomorphism that maps the boundary onto the boundary.
* `SymplecticGeometry.PLCell.BoundaryCollar.map`: the collar carried along an isomorphism.
* `SymplecticGeometry.PLCell.BoundaryCollar.ofIsEmpty`: the collar of an empty boundary.
* `SymplecticGeometry.PLCell.BoundaryCollar.push`: the push along a collar.
* `SymplecticGeometry.PLCell.IsCollared`: collared cells.

## Main results

* `SymplecticGeometry.PLCell.isClosed_boundary`: the boundary of a cell is closed.
* `SymplecticGeometry.PLCell.compactSpace_boundary`: the boundary of a cell is a compact space.
* `SymplecticGeometry.PLCell.Iso.image_boundary`: an isomorphism of cells maps the boundary onto
  the boundary.
* `SymplecticGeometry.PLCell.Iso.boundaryPLHomeomorph_id`,
  `SymplecticGeometry.PLCell.Iso.boundaryPLHomeomorph_comp`,
  `SymplecticGeometry.PLCell.Iso.boundaryPLHomeomorph_inv`: the restriction to the boundaries
  respects identities, composites and inverses.
* `SymplecticGeometry.PLCell.BoundaryCollar.apply_single_zero`: a collar is the inclusion at `0`.
* `SymplecticGeometry.PLCell.BoundaryCollar.stratum_apply_of_ne`: off `∂X × {0}`, a collar is
  valued in the open greatest stratum.
* `SymplecticGeometry.PLCell.BoundaryCollar.range_mem_nhdsSet`: the image of a collar is a
  neighbourhood of the boundary.
* `SymplecticGeometry.PLCell.BoundaryCollar.isClosedEmbedding`,
  `SymplecticGeometry.PLCell.BoundaryCollar.isClosed_range`: a collar is a closed embedding, with
  closed image.
* `SymplecticGeometry.OrderedTriangulation.IsPLMap.exists_isPLOn_leftInverse`, applied to
  `SymplecticGeometry.PLCell.BoundaryCollar.isPLMap` and
  `SymplecticGeometry.PLCell.BoundaryCollar.injective`: the inverse of a collar on its image is
  piecewise linear in barycentric coordinates.
* `SymplecticGeometry.PLCell.BoundaryCollar.isPLMap_push`,
  `SymplecticGeometry.PLCell.BoundaryCollar.push_single_zero`,
  `SymplecticGeometry.PLCell.BoundaryCollar.push_injective`,
  `SymplecticGeometry.PLCell.BoundaryCollar.push_mem_range`,
  `SymplecticGeometry.PLCell.BoundaryCollar.push_of_notMem_range`: the push along a collar is
  piecewise linear, the identity at time `0`, injective at each time, maps the image of the
  collar into itself and fixes the points off it.
* `SymplecticGeometry.PLCell.BoundaryCollar.eq_of_push_coe_eq_push_coe`: two points of the
  boundary pushed to the same point were pushed for the same time.
* `SymplecticGeometry.PLCell.BoundaryCollar.exists_push_eq`: at the time `u`, a point whose
  collar parameters are all at least `u / 4` is a push.
* `SymplecticGeometry.PLCell.BoundaryCollar.isOpen_image_setOf_lt`: the image of the points of
  parameter less than `r ≤ 1` is open.
* `SymplecticGeometry.PLCell.BoundaryCollar.range_inter_compl_image_setOf_lt_one`: the points of
  the image of a collar off the image of the points of parameter less than `1` are those of
  level `1`; with `isClosed_compl_image_setOf_lt_one` and
  `range_union_compl_image_setOf_lt_one`, the image of the collar and the rest of the cell are
  closed sets that cover the cell.
* `SymplecticGeometry.PLCell.IsCollared.of_iso`, `SymplecticGeometry.PLCell.Iso.isCollared_iff`:
  collared cells are closed under isomorphisms.
* `SymplecticGeometry.PLCell.IsCollared.face`: the faces of a collared cell are collared.
* `SymplecticGeometry.PLCell.isCollared_of_subsingleton`,
  `SymplecticGeometry.PLCell.isCollared_circle`: cells with one stratum are collared.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory Set Topology AbstractSimplicialComplex

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u}) {Y : PLCell.{u}}

/-! ### The boundary of a cell -/

/-- The **boundary** of a cell: the union of its proper closed strata, the points whose stratum
is below the greatest one. -/
def boundary : Set X :=
  X.stratum ⁻¹' Iio ⊤

/-- The boundary of a cell is the union of its closed strata below the greatest one. -/
theorem boundary_def : X.boundary = X.stratum ⁻¹' Iio ⊤ :=
  (rfl)

/-- The boundary of a cell is closed, as the union of finitely many closed strata. -/
theorem isClosed_boundary : IsClosed X.boundary := by
  rw [boundary_def]
  exact X.isStratification.isClosed_preimage_Iio ⊤

/-- The boundary of a cell is compact, as a closed subset of a compact space. -/
instance compactSpace_boundary : CompactSpace X.boundary :=
  isCompact_iff_compactSpace.mp X.isClosed_boundary.isCompact

/-- The boundary of a cell is the union of its closed strata over the lower set of the strata
below the greatest one. -/
theorem boundary_eq_preimage_lowerSet_Iio :
    X.boundary = X.stratum ⁻¹' (LowerSet.Iio ⊤ : LowerSet X.Idx) := by
  rw [boundary_def, LowerSet.coe_Iio]

variable {X} in
/-- A point lies in the boundary of a cell exactly when its stratum is not the greatest one. -/
theorem mem_boundary_iff {x : X} : x ∈ X.boundary ↔ X.stratum x ≠ ⊤ := by
  rw [boundary_def, mem_preimage, mem_Iio, lt_top_iff_ne_top]

variable {X} in
/-- A point of the face of a cell at `s` lies in the boundary of the face exactly when its
stratum in the cell is below `s`. -/
theorem mem_boundary_face_iff {s : X.Idx} (x : X.face s) :
    x ∈ (X.face s).boundary ↔ X.stratum x.val < s :=
  mem_boundary_iff.trans <|
    Subtype.ext_iff.not.trans (lt_iff_le_and_ne.trans (and_iff_right x.property)).symm

/-- The pseudomanifold boundary of the subcomplex of the greatest stratum is a subcomplex of the
triangulating complex. -/
theorem pseudomanifoldBoundary_top_le :
    (X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤) ≤
      X.triangulation.K.toPreAbstractSimplicialComplex :=
  ((X.subcomplex ⊤).pseudomanifoldBoundary_le (X.dim ⊤)).trans (X.subcomplex_le ⊤)

/-- The triangulation of the boundary of a cell: the restriction of the triangulation of the cell
to the pseudomanifold boundary of the subcomplex of the greatest stratum. The body is exposed so
that its vertices are, by definition, those of that pseudomanifold boundary, as for
`SymplecticGeometry.PLCell.face`. -/
@[expose]
def boundaryTriangulation : OrderedTriangulation X.boundary :=
  X.triangulation.restrict _ X.pseudomanifoldBoundary_top_le X.boundary
    (X.boundary_def.trans (X.preimage_Iio ⊤))

/-- The triangulation of the boundary of a cell is the restriction of the triangulation of the
cell to the pseudomanifold boundary of the subcomplex of the greatest stratum. -/
theorem boundaryTriangulation_def :
    X.boundaryTriangulation = X.triangulation.restrict _ X.pseudomanifoldBoundary_top_le X.boundary
      (X.boundary_def.trans (X.preimage_Iio ⊤)) :=
  (rfl)

/-- A face of the boundary triangulation of a cell is a set of vertices of the pseudomanifold
boundary of the subcomplex of the greatest stratum that is a face of that pseudomanifold
boundary. -/
theorem mem_boundaryTriangulation_K_iff (σ : Finset X.boundaryTriangulation.ι) :
    σ ∈ X.boundaryTriangulation.K ↔
      σ.map (Function.Embedding.subtype
        (· ∈ ((X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤)).vertices)) ∈
        (X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤) :=
  X.triangulation.mem_restrict_K_iff X.pseudomanifoldBoundary_top_le
    (X.boundary_def.trans (X.preimage_Iio ⊤)) σ

/-- The face that supports the barycentric coordinates of a point `x` of the boundary of a cell
for the boundary triangulation, mapped into the vertices of the triangulation of the cell, is the
face that supports those of `x` for the triangulation of the cell. -/
theorem map_support_boundaryTriangulation_e_symm (x : X.boundary) :
    (X.boundaryTriangulation.e.symm x).val.support.map
        (Function.Embedding.subtype
          (· ∈ ((X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤)).vertices)) =
      (X.triangulation.e.symm x.val).val.support :=
  X.triangulation.map_support_restrict_e_symm X.pseudomanifoldBoundary_top_le
    (X.boundary_def.trans (X.preimage_Iio ⊤)) x

/-- The inclusion of the boundary of a cell is piecewise linear. -/
theorem isPLMap_boundary_val :
    X.boundaryTriangulation.IsPLMap X.triangulation Subtype.val :=
  X.triangulation.isPLMap_restrict_val X.pseudomanifoldBoundary_top_le
    (X.boundary_def.trans (X.preimage_Iio ⊤))

variable {X} in
/-- A map into the boundary of a cell is piecewise linear into the boundary triangulation exactly
when its composite with the inclusion of the boundary is piecewise linear into the triangulation
of the cell. -/
theorem isPLMap_boundaryTriangulation_iff {N : Type*} [TopologicalSpace N]
    {r : OrderedTriangulation N} {f : N → X.boundary} :
    r.IsPLMap X.boundaryTriangulation f ↔ r.IsPLMap X.triangulation (Subtype.val ∘ f) :=
  X.triangulation.isPLMap_restrict_right_iff X.pseudomanifoldBoundary_top_le
    (X.boundary_def.trans (X.preimage_Iio ⊤))

/-- A cell with one stratum has empty boundary. -/
instance isEmpty_boundary [Subsingleton X.Idx] : IsEmpty X.boundary :=
  ⟨fun x => mem_boundary_iff.mp x.property (Subsingleton.elim _ _)⟩

variable {X} in
/-- A piecewise-linear homeomorphism `f` between the spaces of two cells that maps the boundary
onto the boundary, restricted to a piecewise-linear homeomorphism of the boundaries. -/
def restrictBoundary (f : OrderedTriangulation.PLHomeomorph X.triangulation Y.triangulation)
    (hf : ∀ x, f x ∈ Y.boundary ↔ x ∈ X.boundary) :
    OrderedTriangulation.PLHomeomorph X.boundaryTriangulation Y.boundaryTriangulation :=
  f.restrict X.pseudomanifoldBoundary_top_le (X.boundary_def.trans (X.preimage_Iio ⊤))
    Y.pseudomanifoldBoundary_top_le (Y.boundary_def.trans (Y.preimage_Iio ⊤)) hf

variable {X} in
/-- The restriction of a piecewise-linear homeomorphism to the boundaries maps a point as the
homeomorphism does. -/
@[simp]
theorem coe_restrictBoundary_apply
    (f : OrderedTriangulation.PLHomeomorph X.triangulation Y.triangulation)
    (hf : ∀ x, f x ∈ Y.boundary ↔ x ∈ X.boundary) (x : X.boundary) :
    (restrictBoundary f hf x : Y) = f x :=
  OrderedTriangulation.PLHomeomorph.coe_restrict_apply _ _ _ _ _ _ x

variable {X} in
/-- The inverse of the restriction of a piecewise-linear homeomorphism to the boundaries maps a
point as the inverse of the homeomorphism does. -/
@[simp]
theorem coe_restrictBoundary_symm_apply
    (f : OrderedTriangulation.PLHomeomorph X.triangulation Y.triangulation)
    (hf : ∀ x, f x ∈ Y.boundary ↔ x ∈ X.boundary) (y : Y.boundary) :
    ((restrictBoundary f hf).symm y : X) = f.symm y :=
  OrderedTriangulation.PLHomeomorph.coe_restrict_symm_apply _ _ _ _ _ _ y

namespace Iso

variable {X}

/-- An isomorphism of cells maps a point into the boundary exactly when the point lies in the
boundary. -/
theorem apply_mem_boundary_iff (f : X ⟶ Y) {x : X} : f x ∈ Y.boundary ↔ x ∈ X.boundary := by
  rw [mem_boundary_iff, mem_boundary_iff, Iso.stratum_apply, ← (Iso.idxIso f).map_top,
    Ne, Ne, (Iso.idxIso f).apply_eq_iff_eq]

/-- An isomorphism of cells maps the boundary onto the boundary. -/
theorem image_boundary (f : X ⟶ Y) : f '' X.boundary = Y.boundary :=
  (Set.eq_preimage_iff_image_eq (ConcreteCategory.bijective_of_isIso f)).mp
    (Set.ext fun _ => (apply_mem_boundary_iff f).symm)

/-- An isomorphism of cells restricts to a piecewise-linear homeomorphism of their
boundaries. -/
def boundaryPLHomeomorph (f : X ⟶ Y) :
    OrderedTriangulation.PLHomeomorph X.boundaryTriangulation Y.boundaryTriangulation :=
  restrictBoundary f.toPLHomeomorph fun _ => by rw [Iso.coe_toPLHomeomorph, apply_mem_boundary_iff]

/-- The restriction of an isomorphism of cells to the boundaries maps a point as the
isomorphism does. -/
@[simp]
theorem coe_boundaryPLHomeomorph_apply (f : X ⟶ Y) (x : X.boundary) :
    (boundaryPLHomeomorph f x : Y) = f x :=
  coe_restrictBoundary_apply _ _ x

/-- The restriction of an isomorphism of cells `f` to the boundaries carries the strata of `X`
to those of `Y` along `f.idxIso`. -/
theorem stratum_boundaryPLHomeomorph_apply (f : X ⟶ Y) (x : X.boundary) :
    Y.stratum (boundaryPLHomeomorph f x) = f.idxIso (X.stratum x) := by
  rw [coe_boundaryPLHomeomorph_apply, Iso.stratum_apply]

/-- The inverse of the restriction of an isomorphism of cells to the boundaries maps a point as
the inverse isomorphism does. -/
@[simp]
theorem coe_boundaryPLHomeomorph_symm_apply (f : X ⟶ Y) (y : Y.boundary) :
    ((boundaryPLHomeomorph f).symm y : X) = inv f y.val := by
  have h := congrArg Subtype.val ((boundaryPLHomeomorph f).apply_symm_apply y)
  rw [coe_boundaryPLHomeomorph_apply] at h
  rw [← h, IsIso.hom_inv_id_apply]

/-- The restriction of the identity of a cell to the boundary is the identity. -/
@[simp]
theorem boundaryPLHomeomorph_id :
    boundaryPLHomeomorph (𝟙 X) = OrderedTriangulation.PLHomeomorph.refl X.boundaryTriangulation :=
  OrderedTriangulation.PLHomeomorph.ext fun x => Subtype.ext <| by simp

/-- The restriction of a composite of isomorphisms of cells to the boundaries is the composite
of their restrictions. -/
@[simp]
theorem boundaryPLHomeomorph_comp {Z : PLCell.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    boundaryPLHomeomorph (f ≫ g) = (boundaryPLHomeomorph f).trans (boundaryPLHomeomorph g) :=
  OrderedTriangulation.PLHomeomorph.ext fun x => Subtype.ext <| by simp

/-- The restriction of the inverse of an isomorphism of cells to the boundaries is the inverse of
its restriction. -/
@[simp]
theorem boundaryPLHomeomorph_inv (f : X ⟶ Y) :
    boundaryPLHomeomorph (inv f) = (boundaryPLHomeomorph f).symm :=
  OrderedTriangulation.PLHomeomorph.ext fun x => Subtype.ext <| by simp

end Iso

/-! ### Collars of the boundary -/

/-- A **collar of the boundary** of a cell `X`: a map `∂X × Δ¹ → X`, with `Δ¹` the standard
`1`-simplex, that is piecewise linear for the product of the triangulations of `∂X` and `Δ¹`,
injective, and a topological collar of `∂X` on `∂X × [0, 1)` (an open embedding that is the
inclusion at `0`, `TauCeti.IsCollar`), where `Δ¹` is parametrized by the unit interval through
`Convexity.StdSimplex.homeomorphI`. -/
structure BoundaryCollar where
  /-- The map of the collar. -/
  toFun : X.boundary × Convexity.StdSimplex ℝ (Fin 2) → X
  /-- The collar is piecewise linear. Use `BoundaryCollar.isPLMap` instead. -/
  isPLMap' : (X.boundaryTriangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).IsPLMap
    X.triangulation toFun
  /-- The collar is injective. Use `BoundaryCollar.injective` instead. -/
  injective' : Function.Injective toFun
  /-- On `∂X × [0, 1)` the collar is a topological collar of the boundary. Use
  `BoundaryCollar.isCollar` instead. -/
  isCollar' : TauCeti.IsCollar (Subtype.val : X.boundary → X) fun p =>
    toFun (p.1, Convexity.StdSimplex.homeomorphI.symm (inclusion Ico_subset_Icc_self p.2))

namespace BoundaryCollar

variable {X}

instance : FunLike X.BoundaryCollar (X.boundary × Convexity.StdSimplex ℝ (Fin 2)) X where
  coe := toFun
  coe_injective c d h := by cases c; cases d; congr

@[ext]
theorem ext {c d : X.BoundaryCollar} (h : ∀ p, c p = d p) : c = d :=
  DFunLike.ext _ _ h

/-- The field `toFun` of a collar is its map of points. -/
@[simp]
theorem toFun_eq_coe (c : X.BoundaryCollar) : c.toFun = ⇑c :=
  (rfl)

/-- A collar of the boundary is piecewise linear. -/
theorem isPLMap (c : X.BoundaryCollar) :
    (X.boundaryTriangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).IsPLMap
      X.triangulation c :=
  c.isPLMap'

/-- A collar of the boundary is injective. -/
theorem injective (c : X.BoundaryCollar) : Function.Injective c :=
  c.injective'

/-- On `∂X × [0, 1)`, a collar of the boundary is a topological collar of the boundary. -/
theorem isCollar (c : X.BoundaryCollar) :
    TauCeti.IsCollar (Subtype.val : X.boundary → X) fun p =>
      c (p.1, Convexity.StdSimplex.homeomorphI.symm (inclusion Ico_subset_Icc_self p.2)) :=
  c.isCollar'

/-- A collar of the boundary is continuous. -/
@[fun_prop]
theorem continuous (c : X.BoundaryCollar) : Continuous c :=
  c.isPLMap.continuous

/-- **A collar of the boundary is a closed embedding**, being an injective piecewise-linear map
(`SymplecticGeometry.OrderedTriangulation.IsPLMap.isClosedEmbedding`). So it is a homeomorphism
onto its image, `c.isClosedEmbedding.isEmbedding.toHomeomorph`. -/
theorem isClosedEmbedding (c : X.BoundaryCollar) : IsClosedEmbedding c :=
  c.isPLMap.isClosedEmbedding c.injective

/-- The image of a collar of the boundary is closed. -/
theorem isClosed_range (c : X.BoundaryCollar) : IsClosed (range c) :=
  c.isClosedEmbedding.isClosed_range

/-- For `r ≤ 1`, the image under a collar of the boundary of the points of parameter less
than `r` is open. -/
theorem isOpen_image_setOf_lt (c : X.BoundaryCollar) {r : ℝ} (hr : r ≤ 1) :
    IsOpen (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < r}) := by
  convert c.isCollar.isOpen_collarPart r using 1
  ext z
  rw [TauCeti.mem_collarPart_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(q.1, ⟨_, (Convexity.StdSimplex.homeomorphI q.2).property.1, lt_of_lt_of_le hq hr⟩),
      hq, ?_⟩
    simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, by simpa only [mem_ofPred_eq, Homeomorph.apply_symm_apply, coe_inclusion] using hp,
      rfl⟩

/-- The points of the image of a collar of the boundary that are not images of points of
parameter less than `1` are the points of level `1`, the images of the points `(x, 1)`. -/
theorem range_inter_compl_image_setOf_lt_one (c : X.BoundaryCollar) :
    range c ∩ (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ =
      range fun x => c (x, Convexity.StdSimplex.single 1) := by
  rw [← sdiff_eq, range_sdiff_image c.injective]
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h1 : Convexity.StdSimplex.homeomorphI q.2 = 1 :=
      Subtype.ext (le_antisymm (Convexity.StdSimplex.homeomorphI q.2).property.2 (not_lt.1 hq))
    refine ⟨q.1, ?_⟩
    rw [← Convexity.StdSimplex.homeomorphI_symm_one, ← h1, Homeomorph.symm_apply_apply]
  · rintro ⟨x, rfl⟩
    exact ⟨_, by simp [Convexity.StdSimplex.homeomorphI_single_one], rfl⟩

/-- The complement of the image under a collar of the boundary of the points of parameter less
than `1`, the rest of the cell, is closed. -/
theorem isClosed_compl_image_setOf_lt_one (c : X.BoundaryCollar) :
    IsClosed (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ :=
  (c.isOpen_image_setOf_lt le_rfl).isClosed_compl

/-- The image of a collar of the boundary and the complement of the image of the points of
parameter less than `1` cover the cell. -/
theorem range_union_compl_image_setOf_lt_one (c : X.BoundaryCollar) :
    range c ∪ (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ = univ :=
  eq_univ_of_forall fun z => by
    by_cases hz : z ∈ range c
    exacts [Or.inl hz, Or.inr fun ⟨q, _, hq⟩ => hz ⟨q, hq⟩]

/-- A collar of the boundary is the inclusion of the boundary at the vertex `0` of `Δ¹`. -/
@[simp]
theorem apply_single_zero (c : X.BoundaryCollar) (x : X.boundary) :
    c (x, Convexity.StdSimplex.single 0) = x := by
  have h := c.isCollar.apply_zero x
  have h0 : Convexity.StdSimplex.homeomorphI.symm
      (inclusion Ico_subset_Icc_self ⟨(0 : ℝ), by norm_num⟩) = Convexity.StdSimplex.single 0 :=
    (congrArg _ (Subtype.ext rfl : inclusion Ico_subset_Icc_self ⟨(0 : ℝ), by norm_num⟩ =
      (0 : unitInterval))).trans Convexity.StdSimplex.homeomorphI_symm_zero
  rw [h0] at h
  exact h

/-- The boundary of `X` lies in the image of a collar of the boundary: `x = c (x, single 0)`. -/
theorem boundary_subset_range (c : X.BoundaryCollar) : X.boundary ⊆ range c :=
  fun x hx => ⟨(⟨x, hx⟩, Convexity.StdSimplex.single 0), c.apply_single_zero _⟩

/-- Off `∂X × {0}`, a collar of the boundary is valued in the open greatest stratum: a point
`c (x, t)` of the boundary is also `c (c (x, t), 0)`, so `t = 0` by injectivity. -/
theorem stratum_apply_of_ne (c : X.BoundaryCollar) (x : X.boundary)
    {t : Convexity.StdSimplex ℝ (Fin 2)} (ht : t ≠ Convexity.StdSimplex.single 0) :
    X.stratum (c (x, t)) = ⊤ := by
  by_contra h
  have hy : c (x, t) ∈ X.boundary := mem_boundary_iff.mpr h
  exact ht (congrArg Prod.snd (c.injective
    ((c.apply_single_zero ⟨_, hy⟩).trans rfl : c (⟨_, hy⟩, _) = c (x, t)))).symm

/-- The image of a collar of the boundary is a neighbourhood of the boundary. -/
theorem range_mem_nhdsSet (c : X.BoundaryCollar) : range c ∈ 𝓝ˢ (X.boundary) := by
  refine Filter.mem_of_superset (c.isCollar.isOpenEmbedding.isOpen_range.mem_nhdsSet.mpr ?_) ?_
  · rintro x hx
    exact c.isCollar.range_subset_range ⟨⟨x, hx⟩, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, rfl⟩

/-- A collar of the boundary of `X`, carried along a piecewise-linear homeomorphism `f` from the
space of `X` to that of `Y` that maps the boundary of `X` onto that of `Y`: the map
`(y, t) ↦ f (c (f⁻¹ y, t))`. The strata of the two cells need not correspond otherwise. -/
def mapPLHomeomorph (f : OrderedTriangulation.PLHomeomorph X.triangulation Y.triangulation)
    (hf : ∀ x, f x ∈ Y.boundary ↔ x ∈ X.boundary) (c : X.BoundaryCollar) : Y.BoundaryCollar where
  toFun p := f (c ((restrictBoundary f hf).symm p.1, p.2))
  isPLMap' := f.isPLMap_coe.comp <| c.isPLMap.comp <|
    (restrictBoundary f hf).symm.isPLMap_coe.prodMap (OrderedTriangulation.isPLMap_id _)
  injective' := (EquivLike.injective f).comp <| c.injective.comp <|
    (EquivLike.injective (restrictBoundary f hf).symm).prodMap Function.injective_id
  isCollar' := by
    have h := (c.isCollar.comp_homeomorph
      (restrictBoundary f hf).symm.toHomeomorph).isOpenEmbedding_comp
      f.toHomeomorph.isOpenEmbedding
    have hval : (f.toHomeomorph ∘ Subtype.val ∘ ⇑(restrictBoundary f hf).symm.toHomeomorph) =
        Subtype.val :=
      funext fun y => by simp
    rw [hval] at h
    exact h

/-- The collar carried along a piecewise-linear homeomorphism maps `(y, t)` to
`f (c (f⁻¹ y, t))`. -/
@[simp]
theorem mapPLHomeomorph_apply
    (f : OrderedTriangulation.PLHomeomorph X.triangulation Y.triangulation)
    (hf : ∀ x, f x ∈ Y.boundary ↔ x ∈ X.boundary) (c : X.BoundaryCollar)
    (p : Y.boundary × Convexity.StdSimplex ℝ (Fin 2)) :
    c.mapPLHomeomorph f hf p = f (c ((restrictBoundary f hf).symm p.1, p.2)) :=
  (rfl)

/-- A collar of the boundary of `X`, carried along an isomorphism of cells `f : X ⟶ Y`: the map
`(y, t) ↦ f (c (f⁻¹ y, t))`. -/
def map (f : X ⟶ Y) (c : X.BoundaryCollar) : Y.BoundaryCollar :=
  c.mapPLHomeomorph f.toPLHomeomorph fun _ => by
    rw [Iso.coe_toPLHomeomorph, Iso.apply_mem_boundary_iff]

/-- The collar carried along an isomorphism maps `(y, t)` to `f (c (f⁻¹ y, t))`. -/
@[simp]
theorem map_apply (f : X ⟶ Y) (c : X.BoundaryCollar) (p : Y.boundary ×
    Convexity.StdSimplex ℝ (Fin 2)) :
    c.map f p = f (c ((Iso.boundaryPLHomeomorph f).symm p.1, p.2)) :=
  (rfl)

/-- The collar of an empty boundary, the empty map. -/
def ofIsEmpty [IsEmpty X.boundary] : X.BoundaryCollar where
  toFun p := isEmptyElim p.1
  isPLMap' := by
    obtain ⟨x⟩ := X.stratum_surjective.nonempty
    convert OrderedTriangulation.isPLMap_const _ X.triangulation x
    exact isEmptyElim ‹X.boundary × Convexity.StdSimplex ℝ (Fin 2)›.1
  injective' p := isEmptyElim p.1
  isCollar' := ⟨IsOpenEmbedding.of_isEmpty _, fun x => isEmptyElim x⟩

/-! ### Pushing along a collar -/

/-- The **push along a collar** `c` of the boundary of a cell `X`: the map `X × Δ¹ → X` that,
at the time `u`, sends `c (y, b)` to `c (y, b')`, where `b'` is the parameter
`max b (u / 4 + b / 2)` (`SymplecticGeometry.collarPushParam`, parameters read in the unit
interval through `Convexity.StdSimplex.homeomorphI`), and fixes the points off the image
of `c`. -/
def push (c : X.BoundaryCollar) (p : X × Convexity.StdSimplex ℝ (Fin 2)) : X :=
  Function.extend c (fun q => c (q.1, collarPushParam (q.2, p.2))) id p.1

/-- The push along a collar extends `c (y, b) ↦ c (y, b')` by the identity off the image
of `c`. -/
theorem push_def (c : X.BoundaryCollar) (p : X × Convexity.StdSimplex ℝ (Fin 2)) :
    c.push p = Function.extend c (fun q => c (q.1, collarPushParam (q.2, p.2))) id p.1 :=
  (rfl)

/-- The push along a collar sends `c (y, b)` at the time `u` to `c (y, b')`, where `b'` is
the push `SymplecticGeometry.collarPushParam (b, u)` of the collar parameter. -/
@[simp]
theorem push_apply (c : X.BoundaryCollar) (q : X.boundary × Convexity.StdSimplex ℝ (Fin 2))
    (u : Convexity.StdSimplex ℝ (Fin 2)) :
    c.push (c q, u) = c (q.1, collarPushParam (q.2, u)) :=
  c.injective.extend_apply _ _ q

/-- The push along a collar sends a point `x` of the boundary at the time `u` to `c (x, b)`,
where `b` is the push of the parameter `0`, of parameter `u / 4`
(`SymplecticGeometry.coe_homeomorphI_collarPushParam_single_zero_left`). -/
theorem push_coe (c : X.BoundaryCollar) (x : X.boundary) (u : Convexity.StdSimplex ℝ (Fin 2)) :
    c.push (x, u) = c (x, collarPushParam (Convexity.StdSimplex.single 0, u)) := by
  have h := c.push_apply (x, Convexity.StdSimplex.single 0) u
  rwa [c.apply_single_zero] at h

/-- The push along a collar fixes the points off the image of the collar. -/
theorem push_of_notMem_range (c : X.BoundaryCollar) {x : X} (hx : x ∉ range c)
    (u : Convexity.StdSimplex ℝ (Fin 2)) : c.push (x, u) = x :=
  Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q, hq⟩

/-- The push along a collar maps the image of the collar into itself. -/
theorem push_mem_range (c : X.BoundaryCollar) {x : X} (hx : x ∈ range c)
    (u : Convexity.StdSimplex ℝ (Fin 2)) : c.push (x, u) ∈ range c := by
  obtain ⟨q, rfl⟩ := hx
  rw [push_apply]
  exact mem_range_self _

/-- At the time `0`, the push along a collar is the identity. -/
@[simp]
theorem push_single_zero (c : X.BoundaryCollar) (x : X) :
    c.push (x, Convexity.StdSimplex.single 0) = x := by
  by_cases hx : x ∈ range c
  · obtain ⟨q, rfl⟩ := hx
    rw [push_apply, collarPushParam_single_zero]
  · exact c.push_of_notMem_range hx _

/-- At each time, the push along a collar is injective. -/
theorem push_injective (c : X.BoundaryCollar) (u : Convexity.StdSimplex ℝ (Fin 2)) :
    Function.Injective fun x => c.push (x, u) := by
  intro x x' h
  dsimp only at h
  by_cases hx : x ∈ range c <;> by_cases hx' : x' ∈ range c
  · obtain ⟨q, rfl⟩ := hx
    obtain ⟨q', rfl⟩ := hx'
    rw [push_apply, push_apply] at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (c.injective h)
    exact congrArg c (Prod.ext h₁ (collarPushParam_injective u h₂))
  · rw [c.push_of_notMem_range hx'] at h
    exact absurd (h ▸ c.push_mem_range hx u) hx'
  · rw [c.push_of_notMem_range hx] at h
    exact absurd (h.symm ▸ c.push_mem_range hx' u) hx
  · rwa [c.push_of_notMem_range hx, c.push_of_notMem_range hx'] at h

/-- If two points of the boundary are pushed along a collar to the same point, at the times `u`
and `u'`, then `u = u'`. -/
theorem eq_of_push_coe_eq_push_coe (c : X.BoundaryCollar) {x x' : X.boundary}
    {u u' : Convexity.StdSimplex ℝ (Fin 2)} (h : c.push (x, u) = c.push (x', u')) : u = u' := by
  rw [push_coe, push_coe] at h
  have h2 := congrArg (fun q => (Convexity.StdSimplex.homeomorphI q : ℝ))
    (congrArg Prod.snd (c.injective h))
  simp only [coe_homeomorphI_collarPushParam_single_zero_left] at h2
  exact Convexity.StdSimplex.homeomorphI.injective (Subtype.ext (by linarith))

/-- A point `c q` of the image of a collar, with `q` of parameter at most `1/4`, is the push of
the boundary point `q.1` at a time of parameter four times that of `q`. -/
theorem exists_push_coe_eq_apply (c : X.BoundaryCollar)
    (q : X.boundary × Convexity.StdSimplex ℝ (Fin 2))
    (hq : (Convexity.StdSimplex.homeomorphI q.2 : ℝ) ≤ 1 / 4) :
    ∃ u, (Convexity.StdSimplex.homeomorphI u : ℝ) = 4 * Convexity.StdSimplex.homeomorphI q.2 ∧
      c.push (q.1, u) = c q := by
  have h₀ := (Convexity.StdSimplex.homeomorphI q.2).property.1
  refine ⟨Convexity.StdSimplex.homeomorphI.symm ⟨4 * Convexity.StdSimplex.homeomorphI q.2,
    by linarith, by linarith⟩, by rw [Homeomorph.apply_symm_apply], ?_⟩
  rw [push_coe]
  refine congrArg c (Prod.ext rfl (Convexity.StdSimplex.homeomorphI.injective (Subtype.ext ?_)))
  rw [coe_homeomorphI_collarPushParam_single_zero_left, Homeomorph.apply_symm_apply]
  ring

/-- At the time `u`, a point all of whose collar parameters are at least `u / 4` is the push of
some point: it is fixed if it lies off the image of the collar, and `c (y, b)` is the push of
`c (y, b₀)` for `b₀ = min b (2 * (b - u / 4))`, the first coordinate of
`SymplecticGeometry.cornerRounding.symm (u / 4, b)`. -/
theorem exists_push_eq (c : X.BoundaryCollar) (u : Convexity.StdSimplex ℝ (Fin 2)) {z : X}
    (hz : ∀ q, c q = z →
      (Convexity.StdSimplex.homeomorphI u : ℝ) / 4 ≤ Convexity.StdSimplex.homeomorphI q.2) :
    ∃ y, c.push (y, u) = z := by
  by_cases h : z ∈ range c
  · obtain ⟨q, rfl⟩ := h
    have hq := hz q rfl
    obtain ⟨hb₀, hb₁⟩ := (Convexity.StdSimplex.homeomorphI q.2).property
    set a := (Convexity.StdSimplex.homeomorphI u : ℝ) / 4
    set b := (Convexity.StdSimplex.homeomorphI q.2 : ℝ)
    refine ⟨c (q.1, Convexity.StdSimplex.homeomorphI.symm ⟨min b (2 * (b - a)),
      le_min hb₀ (by linarith), (min_le_left _ _).trans hb₁⟩), ?_⟩
    rw [push_apply]
    refine congrArg c (Prod.ext rfl (Convexity.StdSimplex.homeomorphI.injective (Subtype.ext ?_)))
    rw [coe_homeomorphI_collarPushParam, Homeomorph.apply_symm_apply]
    simpa using congrArg Prod.snd (cornerRounding.apply_symm_apply (a, b))
  · exact ⟨z, c.push_of_notMem_range h u⟩

/-- **The push along a collar is piecewise linear** from the product of the triangulation of
`X` with that of `Δ¹` to the triangulation of `X`. On the image of `∂X × [0, 1)`, which is
open, it is read through the collar by the piecewise-linear map
`((y, b), u) ↦ c (y, b')`; off the image of `∂X × [0, 1/2]`, which is closed, it is the first
projection, since the push of a parameter `b ≥ 1/2` is `b`. These two open sets cover
`X × Δ¹`, and `SymplecticGeometry.OrderedTriangulation.isPLMap_of_forall_exists_isPLMap_comp`
glues the two descriptions. -/
theorem isPLMap_push (c : X.BoundaryCollar) :
    (X.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).IsPLMap X.triangulation
      c.push := by
  have := (X.boundaryTriangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).compactSpace
  -- The image of `∂X × [0, 1)`, open, and that of `∂X × [0, 1/2]`, closed.
  set W := range fun p : X.boundary × Ico (0 : ℝ) 1 =>
    c (p.1, Convexity.StdSimplex.homeomorphI.symm (inclusion Ico_subset_Icc_self p.2))
  have hW : IsOpen W := c.isCollar.isOpenEmbedding.isOpen_range
  set K := c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) ≤ 1 / 2}
  have hK : IsClosed K := ((isClosed_le (continuous_subtypeVal.comp
    (Convexity.StdSimplex.homeomorphI.continuous.comp continuous_snd))
    continuous_const).isCompact.image c.continuous).isClosed
  refine OrderedTriangulation.isPLMap_of_forall_exists_isPLMap_comp fun x => ?_
  by_cases hx : x.1 ∈ W
  · refine ⟨W ×ˢ univ, hW.prod isOpen_univ, ⟨hx, mem_univ _⟩, _, inferInstance,
      (X.boundaryTriangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).prod
        (OrderedTriangulation.stdSimplex (Fin 2)),
      Prod.map c id, fun p => c (p.1.1, collarPushParam (p.1.2, p.2)),
      c.isPLMap.prodMap (OrderedTriangulation.isPLMap_id _),
      c.injective.prodMap Function.injective_id, ?_, ?_, fun p _ => c.push_apply p.1 p.2⟩
    · rintro ⟨_, u⟩ ⟨⟨p, rfl⟩, -⟩
      exact ⟨((p.1, _), u), rfl⟩
    · refine c.isPLMap.comp (OrderedTriangulation.IsPLMap.prodMk
        ((OrderedTriangulation.isPLMap_fst _ _).comp (OrderedTriangulation.isPLMap_fst _ _)) ?_)
      exact isPLMap_collarPushParam.comp
        (((OrderedTriangulation.isPLMap_snd _ _).comp
          (OrderedTriangulation.isPLMap_fst _ _)).prodMk (OrderedTriangulation.isPLMap_snd _ _))
  · have hxK : x.1 ∉ K := by
      rintro ⟨q, hq, hqx⟩
      have hv : (Convexity.StdSimplex.homeomorphI q.2 : ℝ) ∈ Ico 0 1 :=
        ⟨(Convexity.StdSimplex.homeomorphI q.2).property.1, hq.trans_lt (by norm_num)⟩
      refine hx ⟨(q.1, ⟨_, hv⟩), ?_⟩
      have hq2 : inclusion Ico_subset_Icc_self ⟨_, hv⟩ = Convexity.StdSimplex.homeomorphI q.2 :=
        Subtype.ext (coe_inclusion _ _)
      simp only [hq2, Homeomorph.symm_apply_apply, Prod.mk.eta, hqx]
    refine ⟨Kᶜ ×ˢ univ, hK.isOpen_compl.prod isOpen_univ, ⟨hxK, mem_univ _⟩, _, inferInstance,
      X.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2)), id, Prod.fst,
      OrderedTriangulation.isPLMap_id _, Function.injective_id, fun p _ => ⟨p, rfl⟩,
      OrderedTriangulation.isPLMap_fst _ _, fun ⟨y, u⟩ hp => ?_⟩
    by_cases hy : y ∈ range c
    · obtain ⟨q, rfl⟩ := hy
      have hq : 1 / 2 ≤ (Convexity.StdSimplex.homeomorphI q.2 : ℝ) :=
        le_of_lt (not_le.mp fun h => hp.1 ⟨q, h, rfl⟩)
      rw [id, push_apply, collarPushParam_of_le hq]
    · exact c.push_of_notMem_range hy u
end BoundaryCollar

variable {X} in
/-- An isomorphism of cells carries collars of the boundary in both directions. -/
theorem Iso.nonempty_boundaryCollar_iff (f : X ⟶ Y) :
    Nonempty X.BoundaryCollar ↔ Nonempty Y.BoundaryCollar :=
  ⟨fun ⟨c⟩ => ⟨c.map f⟩, fun ⟨c⟩ => ⟨c.map (inv f)⟩⟩

/-! ### Collared cells -/

/-- A cell is **collared** when the boundary of each of its faces, the union of the proper
closed strata of the face, has a collar (`SymplecticGeometry.PLCell.BoundaryCollar`). -/
def IsCollared : Prop :=
  ∀ s, Nonempty (X.face s).BoundaryCollar

variable {X}

/-- A cell is collared when the boundary of each of its faces has a collar. -/
theorem isCollared_iff : X.IsCollared ↔ ∀ s, Nonempty (X.face s).BoundaryCollar :=
  Iff.rfl

/-- **Collared cells are closed under isomorphisms.** -/
theorem IsCollared.of_iso (f : X ⟶ Y) (h : X.IsCollared) : Y.IsCollared := by
  intro s
  obtain ⟨s, rfl⟩ := (Iso.idxIso f).surjective s
  exact (Iso.nonempty_boundaryCollar_iff (Iso.face f s)).mp (h s)

/-- Isomorphic cells are collared together. -/
theorem Iso.isCollared_iff (f : X ⟶ Y) : X.IsCollared ↔ Y.IsCollared :=
  ⟨IsCollared.of_iso f, IsCollared.of_iso (inv f)⟩

/-- **The faces of a collared cell are collared**, since a face of a face of a cell is
isomorphic to a face of the cell. -/
theorem IsCollared.face (h : X.IsCollared) (s : X.Idx) : (X.face s).IsCollared := fun t =>
  (Iso.nonempty_boundaryCollar_iff (X.faceFaceIso s t)).mpr (h t.val)

/-- The boundary of a collared cell has a collar, as the cell is isomorphic to its face at the
greatest stratum. -/
theorem IsCollared.nonempty_boundaryCollar (h : X.IsCollared) : Nonempty X.BoundaryCollar :=
  (Iso.nonempty_boundaryCollar_iff X.faceTopIso).mp (h ⊤)

/-- **A cell with one stratum is collared**: the boundaries of its faces are empty. -/
theorem isCollared_of_subsingleton [Subsingleton X.Idx] : X.IsCollared := fun s =>
  have : Subsingleton (X.face s).Idx := inferInstanceAs (Subsingleton (Iic s))
  ⟨BoundaryCollar.ofIsEmpty⟩

/-- **The model circle is collared**, since it has one stratum. -/
theorem isCollared_circle : circle.IsCollared :=
  isCollared_of_subsingleton

/-- A collared cell stays collared when it is triangulated by a PL triangulation, such as a
retriangulation (`PLTriangulation.ofRetriangulation`). -/
theorem PLTriangulation.isCollared_toPLCell (T : X.PLTriangulation) (h : X.IsCollared) :
    T.toPLCell.IsCollared :=
  h.of_iso T.isoToPLCell

end PLCell

end SymplecticGeometry

end
