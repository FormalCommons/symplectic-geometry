/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Collar
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pseudomanifold
import SymplecticGeometry.Geometry.Convex.ConvexSpace.BoundaryCollar

/-!
# Collars of products of cells

This file is about the boundary `SymplecticGeometry.PLCell.boundary` of the product `X.prod Y` of
two cells, and its collar built from collars of `∂X` and `∂Y` by rounding the corner
[RourkeSanderson1972, Chapter 2].

A point `(x, y)` of `X.prod Y` lies in the boundary exactly when `x` lies in `∂X` or `y` in `∂Y`
(`SymplecticGeometry.PLCell.mem_boundary_prod_iff`), so that `∂(X × Y) = ∂X × Y ∪ X × ∂Y`
(`SymplecticGeometry.PLCell.boundary_prod`). The two pieces come with their triangulations:

* the inclusions `∂X × Y → ∂(X × Y)` and `X × ∂Y → ∂(X × Y)`
  (`SymplecticGeometry.PLCell.boundaryProdInl`, `SymplecticGeometry.PLCell.boundaryProdInr`) are
  piecewise linear from the products of the boundary triangulations with the triangulations of
  the cells to the boundary triangulation of the product;
* the boundary triangulation of the product restricts the triangulation of `X × Y` to the
  pseudomanifold boundary of the staircase product `P ×ₗ Q` of the subcomplexes of the greatest
  strata, and that boundary is the union of `∂P ×ₗ Q` and `P ×ₗ ∂Q`
  (`SymplecticGeometry.PLCell.pseudomanifoldBoundary_prod_subcomplex_top`);
* read on the vertices of the boundary triangulation, these two give subcomplexes of it
  (`SymplecticGeometry.PLCell.boundaryProdInlSubcomplex`,
  `SymplecticGeometry.PLCell.boundaryProdInrSubcomplex`), and the image of each inclusion is the
  polyhedron of the corresponding one in the boundary triangulation of the product
  (`SymplecticGeometry.PLCell.range_boundaryProdInl_eq_image`,
  `SymplecticGeometry.PLCell.range_boundaryProdInr_eq_image`);
* the two images cover the boundary
  (`SymplecticGeometry.PLCell.range_boundaryProdInl_union_range_boundaryProdInr`), so that a map
  out of `∂(X × Y)` can be glued, in the coordinates of its boundary triangulation, from its
  restrictions to the two pieces.

Collars `cX` and `cY` of `∂X` and `∂Y` give the **corner-rounded map**
`SymplecticGeometry.PLCell.BoundaryCollar.prodFun`, `∂(X × Y) × Δ¹ → X × Y`, which sends
`((x, y), u)` to the pair of the pushes of `x` along `cX` and of `y` along `cY` at the time `u`
(`SymplecticGeometry.PLCell.BoundaryCollar.push`). A point `x` of `∂X` is `cX (x, 0)`, and its
push is `cX (x, a)` with `a` of parameter `u / 4`, so on `∂X × Y` the map is
`((x, y), u) ↦ (cX (x, a), cY.push (y, u))`, symmetrically on `X × ∂Y`, and the two agree at
the corner `∂X × ∂Y`. This is the corner rounding of [RourkeSanderson1972, Chapter 2] with
collar depth `1/4`; written as a pair of pushes it needs no gluing along the two pieces. It is
piecewise linear, the inclusion at `u = 0`, and injective: two points with the same image are
pushed for the same time, which across the corner follows by comparing collar parameters.

On `∂(X × Y) × [0, 1)` the corner-rounded map is a topological collar (`TauCeti.IsCollar`,
`SymplecticGeometry.PLCell.BoundaryCollar.isCollar_prodFun`). Being injective and continuous on
a compact space, it is an embedding. Its image there is the set of pairs `(x, y)` with `x` in
the image under `cX` of the points of parameter less than `1/4`, or `y` in that under `cY`
(`SymplecticGeometry.PLCell.BoundaryCollar.image_prodFun_setOf_lt_one`), which is open since
the collars are open embeddings on `[0, 1)`. To reach a pair `(cX (x, a), t)` with `a < 1/4`,
push for the time `4a`; the second coordinate `t` is then a push if each of its collar parameters
is at least `a`, by inverting `SymplecticGeometry.cornerRounding`
(`SymplecticGeometry.PLCell.BoundaryCollar.exists_push_eq`), and otherwise the roles of the two
factors are exchanged. So the corner-rounded map is a collar of the boundary of `X.prod Y`,
`SymplecticGeometry.PLCell.BoundaryCollar.prod`.

A face of `X.prod Y` is isomorphic to the product of a face of `X` and a face of `Y`
(`SymplecticGeometry.PLCell.faceProdIso`), so this collar, carried along that isomorphism, shows
that the product of two collared cells is collared (`SymplecticGeometry.PLCell.IsCollared.prod`).
For instance, `N.prod PLCell.circle` is collared for a collared cell `N`, as the model circle is
(`SymplecticGeometry.PLCell.isCollared_circle`).

## Main definitions

* `SymplecticGeometry.PLCell.boundaryProdInl`, `SymplecticGeometry.PLCell.boundaryProdInr`: the
  inclusions of `∂X × Y` and `X × ∂Y` into the boundary of `X.prod Y`.
* `SymplecticGeometry.PLCell.boundaryProdInlComplex`,
  `SymplecticGeometry.PLCell.boundaryProdInrComplex`: the subcomplexes `∂P ×ₗ Q` and `P ×ₗ ∂Q` of
  the triangulating complex of the product.
* `SymplecticGeometry.PLCell.boundaryProdInlSubcomplex`,
  `SymplecticGeometry.PLCell.boundaryProdInrSubcomplex`: the same two, as subcomplexes of the
  boundary triangulation of the product.
* `SymplecticGeometry.PLCell.BoundaryCollar.prodFun`: the corner-rounded map of two collars.
* `SymplecticGeometry.PLCell.BoundaryCollar.prod`: the collar of the boundary of `X.prod Y` that
  it gives.

## Main results

* `SymplecticGeometry.PLCell.mem_boundary_prod_iff`, `SymplecticGeometry.PLCell.boundary_prod`:
  the boundary of a product of cells.
* `SymplecticGeometry.PLCell.isPLMap_boundaryProdInl`,
  `SymplecticGeometry.PLCell.isPLMap_boundaryProdInr`: the two inclusions are piecewise linear.
* `SymplecticGeometry.PLCell.pseudomanifoldBoundary_prod_subcomplex_top`: the boundary complex of
  the product is the union of the two subcomplexes.
* `SymplecticGeometry.PLCell.range_boundaryProdInl_eq_image`,
  `SymplecticGeometry.PLCell.range_boundaryProdInr_eq_image`: the images of the inclusions are the
  polyhedra of the two subcomplexes of the boundary triangulation of the product.
* `SymplecticGeometry.PLCell.BoundaryCollar.isPLMap_prodFun`,
  `SymplecticGeometry.PLCell.BoundaryCollar.prodFun_single_zero`,
  `SymplecticGeometry.PLCell.BoundaryCollar.prodFun_injective`: the corner-rounded map is
  piecewise linear, the inclusion of the boundary at `0`, and injective.
* `SymplecticGeometry.PLCell.BoundaryCollar.image_prodFun_setOf_lt_one`,
  `SymplecticGeometry.PLCell.BoundaryCollar.isCollar_prodFun`: its image on
  `∂(X × Y) × [0, 1)`, and it is a topological collar there.
* `SymplecticGeometry.PLCell.IsCollared.prod`: the product of two collared cells is collared.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

open Set AbstractSimplicialComplex

namespace SymplecticGeometry

namespace PLCell

universe u

variable {X Y : PLCell.{u}}

/-! ### The boundary of a product of cells -/

/-- A point of the product of cells lies in its boundary exactly when its first coordinate lies
in the boundary of the first factor or its second coordinate in that of the second. -/
theorem mem_boundary_prod_iff {p : X.prod Y} :
    p ∈ (X.prod Y).boundary ↔ p.1 ∈ X.boundary ∨ p.2 ∈ Y.boundary := by
  rw [mem_boundary_iff, mem_boundary_iff, mem_boundary_iff, Ne, prod_stratum_eq_iff,
    fst_top_prod, snd_top_prod, not_and_or]

/-- **The boundary of a product of cells** is `∂X × Y ∪ X × ∂Y`. -/
theorem boundary_prod :
    (X.prod Y).boundary = (X.boundary ×ˢ univ ∪ univ ×ˢ Y.boundary : Set (X × Y)) :=
  ext fun _ => mem_boundary_prod_iff.trans <|
    or_congr (and_iff_left (mem_univ _)).symm (and_iff_right (mem_univ _)).symm

/-! ### The two pieces of the boundary -/

variable (X Y) in
/-- The inclusion of `∂X × Y` into the boundary of the product of cells `X.prod Y`. -/
def boundaryProdInl (p : X.boundary × Y) : (X.prod Y).boundary :=
  ⟨((p.1.val, p.2) : X × Y), mem_boundary_prod_iff.mpr (Or.inl p.1.property)⟩

variable (X Y) in
/-- The inclusion of `X × ∂Y` into the boundary of the product of cells `X.prod Y`. -/
def boundaryProdInr (p : X × Y.boundary) : (X.prod Y).boundary :=
  ⟨((p.1, p.2.val) : X × Y), mem_boundary_prod_iff.mpr (Or.inr p.2.property)⟩

/-- The inclusion of `∂X × Y` into the boundary of `X.prod Y` maps `(x, y)` to `(x, y)`. -/
@[simp]
theorem coe_boundaryProdInl_apply (p : X.boundary × Y) :
    ((boundaryProdInl X Y p : X.prod Y) : X × Y) = (p.1.val, p.2) :=
  (rfl)

/-- The inclusion of `X × ∂Y` into the boundary of `X.prod Y` maps `(x, y)` to `(x, y)`. -/
@[simp]
theorem coe_boundaryProdInr_apply (p : X × Y.boundary) :
    ((boundaryProdInr X Y p : X.prod Y) : X × Y) = (p.1, p.2.val) :=
  (rfl)

/-- The inclusion of `∂X × Y` into the boundary of `X.prod Y` is injective. -/
theorem boundaryProdInl_injective : Function.Injective (boundaryProdInl X Y) :=
  .of_comp (f := Subtype.val) (Subtype.val_injective.prodMap Function.injective_id)

/-- The inclusion of `X × ∂Y` into the boundary of `X.prod Y` is injective. -/
theorem boundaryProdInr_injective : Function.Injective (boundaryProdInr X Y) :=
  .of_comp (f := Subtype.val) (Function.injective_id.prodMap Subtype.val_injective)

/-- The inclusion of `∂X × Y` into the boundary of `X.prod Y` is piecewise linear from the
product of the boundary triangulation of `X` with the triangulation of `Y` to the boundary
triangulation of the product. -/
theorem isPLMap_boundaryProdInl :
    (X.boundaryTriangulation.prod Y.triangulation).IsPLMap (X.prod Y).boundaryTriangulation
      (boundaryProdInl X Y) :=
  isPLMap_boundaryTriangulation_iff.mpr
    (X.isPLMap_boundary_val.prodMap (OrderedTriangulation.isPLMap_id _))

/-- The inclusion of `X × ∂Y` into the boundary of `X.prod Y` is piecewise linear from the
product of the triangulation of `X` with the boundary triangulation of `Y` to the boundary
triangulation of the product. -/
theorem isPLMap_boundaryProdInr :
    (X.triangulation.prod Y.boundaryTriangulation).IsPLMap (X.prod Y).boundaryTriangulation
      (boundaryProdInr X Y) :=
  isPLMap_boundaryTriangulation_iff.mpr
    ((OrderedTriangulation.isPLMap_id _).prodMap Y.isPLMap_boundary_val)

/-! ### The two subcomplexes of the boundary -/

variable (X Y) in
/-- The subcomplex `∂P ×ₗ Q` of the triangulating complex of `X.prod Y`, for `P` and `Q` the
subcomplexes of the greatest strata of `X` and `Y`: its polyhedron is `∂X × Y`. -/
def boundaryProdInlComplex : PreAbstractSimplicialComplex (X.prod Y).triangulation.ι :=
  ((X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤)).orderedProdLex (Y.subcomplex ⊤)

variable (X Y) in
/-- The subcomplex `P ×ₗ ∂Q` of the triangulating complex of `X.prod Y`, for `P` and `Q` the
subcomplexes of the greatest strata of `X` and `Y`: its polyhedron is `X × ∂Y`. -/
def boundaryProdInrComplex : PreAbstractSimplicialComplex (X.prod Y).triangulation.ι :=
  (X.subcomplex ⊤).orderedProdLex ((Y.subcomplex ⊤).pseudomanifoldBoundary (Y.dim ⊤))

/-- The subcomplex `∂P ×ₗ Q` of the triangulating complex of `X.prod Y`. -/
theorem boundaryProdInlComplex_def :
    boundaryProdInlComplex X Y =
      ((X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤)).orderedProdLex (Y.subcomplex ⊤) :=
  (rfl)

/-- The subcomplex `P ×ₗ ∂Q` of the triangulating complex of `X.prod Y`. -/
theorem boundaryProdInrComplex_def :
    boundaryProdInrComplex X Y =
      (X.subcomplex ⊤).orderedProdLex ((Y.subcomplex ⊤).pseudomanifoldBoundary (Y.dim ⊤)) :=
  (rfl)

/-- The pseudomanifold boundary of the subcomplex of the greatest stratum of `X.prod Y`, which
the boundary triangulation of the product restricts to, is the union of `∂P ×ₗ Q` and
`P ×ₗ ∂Q`. -/
theorem pseudomanifoldBoundary_prod_subcomplex_top :
    ((X.prod Y).subcomplex ⊤).pseudomanifoldBoundary ((X.prod Y).dim ⊤) =
      boundaryProdInlComplex X Y ⊔ boundaryProdInrComplex X Y := by
  rw [prod_subcomplex, prod_dim, fst_top_prod, snd_top_prod, boundaryProdInlComplex_def,
    boundaryProdInrComplex_def]
  exact PreAbstractSimplicialComplex.pseudomanifoldBoundary_orderedProdLex
    (X.isPseudomanifold ⊤).isPure (Y.isPseudomanifold ⊤).isPure

/-- The subcomplex `∂P ×ₗ Q` lies in the boundary complex of `X.prod Y`. -/
theorem boundaryProdInlComplex_le :
    boundaryProdInlComplex X Y ≤
      ((X.prod Y).subcomplex ⊤).pseudomanifoldBoundary ((X.prod Y).dim ⊤) :=
  le_sup_left.trans_eq pseudomanifoldBoundary_prod_subcomplex_top.symm

/-- The subcomplex `P ×ₗ ∂Q` lies in the boundary complex of `X.prod Y`. -/
theorem boundaryProdInrComplex_le :
    boundaryProdInrComplex X Y ≤
      ((X.prod Y).subcomplex ⊤).pseudomanifoldBoundary ((X.prod Y).dim ⊤) :=
  le_sup_right.trans_eq pseudomanifoldBoundary_prod_subcomplex_top.symm

/-! ### The pieces of the boundary are polyhedra -/

/-- `∂X × Y` is the polyhedron of `∂P ×ₗ Q` in the triangulation of `X.prod Y`. -/
theorem boundary_prod_univ_eq_image :
    (X.boundary ×ˢ univ : Set (X × Y)) =
      (X.prod Y).triangulation.e ''
        realizationPolyhedron (X.prod Y).triangulation.K (boundaryProdInlComplex X Y) := by
  ext p
  rw [(X.prod Y).triangulation.e.image_eq_preimage_symm, mem_preimage,
    boundaryProdInlComplex_def]
  refine Iff.trans ?_ (OrderedTriangulation.prod_e_symm_mem_realizationPolyhedron_orderedProdLex_iff
    X.triangulation Y.triangulation p).symm
  rw [← X.stratum_lt_iff, ← Y.stratum_le_iff, mem_prod, boundary_def, mem_preimage, mem_Iio]
  simp

/-- `X × ∂Y` is the polyhedron of `P ×ₗ ∂Q` in the triangulation of `X.prod Y`. -/
theorem univ_prod_boundary_eq_image :
    (univ ×ˢ Y.boundary : Set (X × Y)) =
      (X.prod Y).triangulation.e ''
        realizationPolyhedron (X.prod Y).triangulation.K (boundaryProdInrComplex X Y) := by
  ext p
  rw [(X.prod Y).triangulation.e.image_eq_preimage_symm, mem_preimage,
    boundaryProdInrComplex_def]
  refine Iff.trans ?_ (OrderedTriangulation.prod_e_symm_mem_realizationPolyhedron_orderedProdLex_iff
    X.triangulation Y.triangulation p).symm
  rw [← Y.stratum_lt_iff, ← X.stratum_le_iff, mem_prod, boundary_def, mem_preimage, mem_Iio]
  simp

/-- A point of the boundary of `X.prod Y` lies in the image of `∂X × Y` exactly when it lies in
`∂X × Y`. -/
theorem mem_range_boundaryProdInl_iff_mem_prod (x : (X.prod Y).boundary) :
    x ∈ range (boundaryProdInl X Y) ↔ (x.val : X × Y) ∈ (X.boundary ×ˢ univ : Set (X × Y)) := by
  refine ⟨?_, fun h => ⟨((⟨(x.val : X × Y).1, (mem_prod.mp h).1⟩ : X.boundary),
    (x.val : X × Y).2), Subtype.ext rfl⟩⟩
  rintro ⟨p, rfl⟩
  exact ⟨p.1.property, mem_univ _⟩

/-- A point of the boundary of `X.prod Y` lies in the image of `X × ∂Y` exactly when it lies in
`X × ∂Y`. -/
theorem mem_range_boundaryProdInr_iff_mem_prod (x : (X.prod Y).boundary) :
    x ∈ range (boundaryProdInr X Y) ↔ (x.val : X × Y) ∈ (univ ×ˢ Y.boundary : Set (X × Y)) := by
  refine ⟨?_, fun h => ⟨((x.val : X × Y).1,
    (⟨(x.val : X × Y).2, (mem_prod.mp h).2⟩ : Y.boundary)), Subtype.ext rfl⟩⟩
  rintro ⟨p, rfl⟩
  exact ⟨mem_univ _, p.2.property⟩

/-- A point of the boundary of `X.prod Y` lies in the image of `∂X × Y` exactly when the support
of its barycentric coordinates in the triangulation of `X.prod Y` is a face of `∂P ×ₗ Q`. -/
theorem mem_range_boundaryProdInl_iff_support_mem (x : (X.prod Y).boundary) :
    x ∈ range (boundaryProdInl X Y) ↔
      ((X.prod Y).triangulation.e.symm x.val).val.support ∈ boundaryProdInlComplex X Y := by
  rw [mem_range_boundaryProdInl_iff_mem_prod, boundary_prod_univ_eq_image,
    OrderedTriangulation.mem_image_e_realizationPolyhedron]

/-- A point of the boundary of `X.prod Y` lies in the image of `X × ∂Y` exactly when the support
of its barycentric coordinates in the triangulation of `X.prod Y` is a face of `P ×ₗ ∂Q`. -/
theorem mem_range_boundaryProdInr_iff_support_mem (x : (X.prod Y).boundary) :
    x ∈ range (boundaryProdInr X Y) ↔
      ((X.prod Y).triangulation.e.symm x.val).val.support ∈ boundaryProdInrComplex X Y := by
  rw [mem_range_boundaryProdInr_iff_mem_prod, univ_prod_boundary_eq_image,
    OrderedTriangulation.mem_image_e_realizationPolyhedron]

/-! ### The two pieces in the boundary triangulation -/

variable (X Y) in
/-- The subcomplex `∂P ×ₗ Q` of the boundary triangulation of `X.prod Y`: the faces of that
triangulation which, as sets of vertices of the triangulation of `X.prod Y`, are faces of
`SymplecticGeometry.PLCell.boundaryProdInlComplex`. -/
def boundaryProdInlSubcomplex :
    PreAbstractSimplicialComplex (X.prod Y).boundaryTriangulation.ι :=
  (boundaryProdInlComplex X Y).restrict
    (((X.prod Y).subcomplex ⊤).pseudomanifoldBoundary ((X.prod Y).dim ⊤)).vertices

variable (X Y) in
/-- The subcomplex `P ×ₗ ∂Q` of the boundary triangulation of `X.prod Y`: the faces of that
triangulation which, as sets of vertices of the triangulation of `X.prod Y`, are faces of
`SymplecticGeometry.PLCell.boundaryProdInrComplex`. -/
def boundaryProdInrSubcomplex :
    PreAbstractSimplicialComplex (X.prod Y).boundaryTriangulation.ι :=
  (boundaryProdInrComplex X Y).restrict
    (((X.prod Y).subcomplex ⊤).pseudomanifoldBoundary ((X.prod Y).dim ⊤)).vertices

/-- The subcomplex `∂P ×ₗ Q` of the boundary triangulation of `X.prod Y` is the restriction of
`SymplecticGeometry.PLCell.boundaryProdInlComplex` to the vertices of the boundary complex. -/
theorem boundaryProdInlSubcomplex_def :
    boundaryProdInlSubcomplex X Y = (boundaryProdInlComplex X Y).restrict
      (((X.prod Y).subcomplex ⊤).pseudomanifoldBoundary ((X.prod Y).dim ⊤)).vertices :=
  (rfl)

/-- The subcomplex `P ×ₗ ∂Q` of the boundary triangulation of `X.prod Y` is the restriction of
`SymplecticGeometry.PLCell.boundaryProdInrComplex` to the vertices of the boundary complex. -/
theorem boundaryProdInrSubcomplex_def :
    boundaryProdInrSubcomplex X Y = (boundaryProdInrComplex X Y).restrict
      (((X.prod Y).subcomplex ⊤).pseudomanifoldBoundary ((X.prod Y).dim ⊤)).vertices :=
  (rfl)

/-- A face of the boundary triangulation of `X.prod Y` lies in `∂P ×ₗ Q` exactly when, as a set
of vertices of the triangulation of `X.prod Y`, it is a face of
`SymplecticGeometry.PLCell.boundaryProdInlComplex`. -/
theorem mem_boundaryProdInlSubcomplex_iff (σ : Finset (X.prod Y).boundaryTriangulation.ι) :
    σ ∈ boundaryProdInlSubcomplex X Y ↔
      σ.map (Function.Embedding.subtype
        (· ∈ (((X.prod Y).subcomplex ⊤).pseudomanifoldBoundary ((X.prod Y).dim ⊤)).vertices)) ∈
        boundaryProdInlComplex X Y :=
  PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ

/-- A face of the boundary triangulation of `X.prod Y` lies in `P ×ₗ ∂Q` exactly when, as a set
of vertices of the triangulation of `X.prod Y`, it is a face of
`SymplecticGeometry.PLCell.boundaryProdInrComplex`. -/
theorem mem_boundaryProdInrSubcomplex_iff (σ : Finset (X.prod Y).boundaryTriangulation.ι) :
    σ ∈ boundaryProdInrSubcomplex X Y ↔
      σ.map (Function.Embedding.subtype
        (· ∈ (((X.prod Y).subcomplex ⊤).pseudomanifoldBoundary ((X.prod Y).dim ⊤)).vertices)) ∈
        boundaryProdInrComplex X Y :=
  PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ

/-- `∂P ×ₗ Q` is a subcomplex of the boundary triangulation of `X.prod Y`. -/
theorem boundaryProdInlSubcomplex_le :
    boundaryProdInlSubcomplex X Y ≤
      (X.prod Y).boundaryTriangulation.K.toPreAbstractSimplicialComplex := fun σ hσ =>
  ((X.prod Y).mem_boundaryTriangulation_K_iff σ).mpr
    (boundaryProdInlComplex_le ((mem_boundaryProdInlSubcomplex_iff σ).mp hσ))

/-- `P ×ₗ ∂Q` is a subcomplex of the boundary triangulation of `X.prod Y`. -/
theorem boundaryProdInrSubcomplex_le :
    boundaryProdInrSubcomplex X Y ≤
      (X.prod Y).boundaryTriangulation.K.toPreAbstractSimplicialComplex := fun σ hσ =>
  ((X.prod Y).mem_boundaryTriangulation_K_iff σ).mpr
    (boundaryProdInrComplex_le ((mem_boundaryProdInrSubcomplex_iff σ).mp hσ))

/-- A point of the boundary of `X.prod Y` lies in the image of `∂X × Y` exactly when the support
of its barycentric coordinates in the boundary triangulation of `X.prod Y` is a face of
`∂P ×ₗ Q`. -/
theorem mem_range_boundaryProdInl_iff (x : (X.prod Y).boundary) :
    x ∈ range (boundaryProdInl X Y) ↔
      ((X.prod Y).boundaryTriangulation.e.symm x).val.support ∈ boundaryProdInlSubcomplex X Y := by
  rw [mem_boundaryProdInlSubcomplex_iff, map_support_boundaryTriangulation_e_symm,
    mem_range_boundaryProdInl_iff_support_mem]

/-- A point of the boundary of `X.prod Y` lies in the image of `X × ∂Y` exactly when the support
of its barycentric coordinates in the boundary triangulation of `X.prod Y` is a face of
`P ×ₗ ∂Q`. -/
theorem mem_range_boundaryProdInr_iff (x : (X.prod Y).boundary) :
    x ∈ range (boundaryProdInr X Y) ↔
      ((X.prod Y).boundaryTriangulation.e.symm x).val.support ∈ boundaryProdInrSubcomplex X Y := by
  rw [mem_boundaryProdInrSubcomplex_iff, map_support_boundaryTriangulation_e_symm,
    mem_range_boundaryProdInr_iff_support_mem]

/-- **The image of `∂X × Y` is the polyhedron of `∂P ×ₗ Q`** in the boundary triangulation of
`X.prod Y`. -/
theorem range_boundaryProdInl_eq_image :
    range (boundaryProdInl X Y) =
      (X.prod Y).boundaryTriangulation.e ''
        realizationPolyhedron (X.prod Y).boundaryTriangulation.K (boundaryProdInlSubcomplex X Y) :=
  ext fun x => (mem_range_boundaryProdInl_iff x).trans
    (OrderedTriangulation.mem_image_e_realizationPolyhedron _).symm

/-- **The image of `X × ∂Y` is the polyhedron of `P ×ₗ ∂Q`** in the boundary triangulation of
`X.prod Y`. -/
theorem range_boundaryProdInr_eq_image :
    range (boundaryProdInr X Y) =
      (X.prod Y).boundaryTriangulation.e ''
        realizationPolyhedron (X.prod Y).boundaryTriangulation.K (boundaryProdInrSubcomplex X Y) :=
  ext fun x => (mem_range_boundaryProdInr_iff x).trans
    (OrderedTriangulation.mem_image_e_realizationPolyhedron _).symm

/-- Every point of the boundary of `X.prod Y` lies in the image of `∂X × Y` or in that of
`X × ∂Y`. -/
theorem range_boundaryProdInl_union_range_boundaryProdInr :
    range (boundaryProdInl X Y) ∪ range (boundaryProdInr X Y) = univ :=
  eq_univ_of_forall fun x => by
    rw [mem_union, mem_range_boundaryProdInl_iff_mem_prod,
      mem_range_boundaryProdInr_iff_mem_prod]
    rcases mem_boundary_prod_iff.mp x.property with h | h
    · exact Or.inl ⟨h, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, h⟩

/-! ### The corner-rounded map -/

namespace BoundaryCollar

variable (cX : X.BoundaryCollar) (cY : Y.BoundaryCollar)

/-- The **corner-rounded map** of collars `cX` and `cY` of the boundaries of two cells: the map
`∂(X × Y) × Δ¹ → X × Y` sending `((x, y), u)` to the pair of the pushes of `x` along `cX` and
of `y` along `cY` at the time `u`. On `∂X × Y` it is `((x, y), u) ↦ (cX (x, a), cY.push (y, u))`
and on `X × ∂Y` it is `((x, y), u) ↦ (cX.push (x, u), cY (y, a))`, where `a` has parameter
`u / 4` (`SymplecticGeometry.PLCell.BoundaryCollar.prodFun_boundaryProdInl`,
`SymplecticGeometry.PLCell.BoundaryCollar.prodFun_boundaryProdInr`). -/
def prodFun (p : (X.prod Y).boundary × Convexity.StdSimplex ℝ (Fin 2)) : X.prod Y :=
  ((cX.push ((p.1.val : X × Y).1, p.2), cY.push ((p.1.val : X × Y).2, p.2)) : X × Y)

/-- The corner-rounded map is the pair of the pushes along the two collars. -/
theorem prodFun_def :
    cX.prodFun cY = fun p : (X.prod Y).boundary × Convexity.StdSimplex ℝ (Fin 2) =>
      ((cX.push ((p.1.val : X × Y).1, p.2), cY.push ((p.1.val : X × Y).2, p.2)) : X × Y) :=
  (rfl)

/-- The corner-rounded map sends `(p, u)` to the pair of the pushes of the coordinates of `p` at
the time `u`. -/
theorem prodFun_apply (p : (X.prod Y).boundary × Convexity.StdSimplex ℝ (Fin 2)) :
    cX.prodFun cY p =
      ((cX.push ((p.1.val : X × Y).1, p.2), cY.push ((p.1.val : X × Y).2, p.2)) : X × Y) := by
  rw [prodFun_def]

/-- On `∂X × Y`, the corner-rounded map sends `((x, y), u)` to `(cX (x, a), cY.push (y, u))`,
where `a` has parameter `u / 4`. -/
theorem prodFun_boundaryProdInl (p : X.boundary × Y) (u : Convexity.StdSimplex ℝ (Fin 2)) :
    cX.prodFun cY (boundaryProdInl X Y p, u) =
      ((cX (p.1, collarPushParam (Convexity.StdSimplex.single 0, u)), cY.push (p.2, u)) :
        X × Y) := by
  rw [prodFun_apply, coe_boundaryProdInl_apply, push_coe]

/-- On `X × ∂Y`, the corner-rounded map sends `((x, y), u)` to `(cX.push (x, u), cY (y, a))`,
where `a` has parameter `u / 4`. -/
theorem prodFun_boundaryProdInr (p : X × Y.boundary) (u : Convexity.StdSimplex ℝ (Fin 2)) :
    cX.prodFun cY (boundaryProdInr X Y p, u) =
      ((cX.push (p.1, u), cY (p.2, collarPushParam (Convexity.StdSimplex.single 0, u))) :
        X × Y) := by
  rw [prodFun_apply, coe_boundaryProdInr_apply, push_coe]

/-- At the vertex `0` of `Δ¹`, the corner-rounded map is the inclusion of the boundary. -/
@[simp]
theorem prodFun_single_zero (x : (X.prod Y).boundary) :
    cX.prodFun cY (x, Convexity.StdSimplex.single 0) = x := by
  rw [prodFun_apply, push_single_zero, push_single_zero]
  exact Prod.mk.eta

/-- **The corner-rounded map is piecewise linear** from the product of the boundary
triangulation of `X.prod Y` with the triangulation of `Δ¹` to the triangulation of
`X.prod Y`. -/
theorem isPLMap_prodFun :
    ((X.prod Y).boundaryTriangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).IsPLMap
      (X.prod Y).triangulation (cX.prodFun cY) := by
  have hv := (X.prod Y).isPLMap_boundary_val.comp (OrderedTriangulation.isPLMap_fst
    (X.prod Y).boundaryTriangulation (OrderedTriangulation.stdSimplex (Fin 2)))
  rw [prodFun_def, prod_triangulation]
  exact (cX.isPLMap_push.comp ((isPLMap_prod_fst.comp hv).prodMk
      (OrderedTriangulation.isPLMap_snd _ _))).prodMk
    (cY.isPLMap_push.comp ((isPLMap_prod_snd.comp hv).prodMk
      (OrderedTriangulation.isPLMap_snd _ _)))

/-- If `(x, y)` with `x ∈ ∂X` and `(x', y')` with `y' ∈ ∂Y` are sent to the same point by the
pairs of pushes at the times `u` and `u'`, then `u = u'`: writing `x' = cX (x₀, a)` and
`y = cY (y₀, b)`, comparing collar parameters gives `u / 4 ≥ u' / 4 + a / 2` and
`u' / 4 ≥ u / 4 + b / 2`. -/
private theorem eq_of_push_coe_eq_of_push_eq_push_coe {x : X.boundary} {x' : X} {y : Y}
    {y' : Y.boundary} {u u' : Convexity.StdSimplex ℝ (Fin 2)}
    (h₁ : cX.push (x, u) = cX.push (x', u')) (h₂ : cY.push (y, u) = cY.push (y', u')) :
    u = u' := by
  rw [push_coe] at h₁
  rw [push_coe] at h₂
  have hx' : x' ∈ range cX := by
    by_contra hx'
    rw [cX.push_of_notMem_range hx'] at h₁
    exact hx' ⟨_, h₁⟩
  have hy : y ∈ range cY := by
    by_contra hy
    rw [cY.push_of_notMem_range hy] at h₂
    exact hy ⟨_, h₂.symm⟩
  obtain ⟨q, rfl⟩ := hx'
  obtain ⟨r, rfl⟩ := hy
  rw [push_apply] at h₁ h₂
  have e₁ := congrArg (fun q => (Convexity.StdSimplex.homeomorphI q : ℝ))
    (congrArg Prod.snd (cX.injective h₁))
  have e₂ := congrArg (fun q => (Convexity.StdSimplex.homeomorphI q : ℝ))
    (congrArg Prod.snd (cY.injective h₂))
  simp only [coe_homeomorphI_collarPushParam_single_zero_left] at e₁ e₂
  simp only [coe_homeomorphI_collarPushParam] at e₁ e₂
  have ha := (Convexity.StdSimplex.homeomorphI q.2).property.1
  have hb := (Convexity.StdSimplex.homeomorphI r.2).property.1
  have h₁' := e₁.trans_ge (le_max_right _ _)
  have h₂' := e₂.symm.trans_ge (le_max_right _ _)
  exact Convexity.StdSimplex.homeomorphI.injective (Subtype.ext (by linarith))

/-- **The corner-rounded map is injective.** -/
theorem prodFun_injective : Function.Injective (cX.prodFun cY) := by
  -- Two points with the same image have the same time: on one side of the corner since a collar
  -- pushes boundary points injectively in time, across it by comparing collar parameters. At a
  -- fixed time, the pushes are injective.
  rintro ⟨x, u⟩ ⟨x', u'⟩ h
  rw [prodFun_apply, prodFun_apply] at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hu : u = u' := by
    rcases mem_boundary_prod_iff.mp x.property with hx | hy <;>
      rcases mem_boundary_prod_iff.mp x'.property with hx' | hy'
    · exact cX.eq_of_push_coe_eq_push_coe (x := ⟨_, hx⟩) (x' := ⟨_, hx'⟩) h₁
    · exact eq_of_push_coe_eq_of_push_eq_push_coe cX cY (x := ⟨_, hx⟩) (y' := ⟨_, hy'⟩) h₁ h₂
    · exact (eq_of_push_coe_eq_of_push_eq_push_coe cX cY (x := ⟨_, hx'⟩) (y' := ⟨_, hy⟩)
        h₁.symm h₂.symm).symm
    · exact cY.eq_of_push_coe_eq_push_coe (x := ⟨_, hy⟩) (x' := ⟨_, hy'⟩) h₂
  subst hu
  exact Prod.ext (Subtype.ext (Prod.ext (cX.push_injective u h₁) (cY.push_injective u h₂))) rfl

/-- A pair `(cX q, t)`, with `q` of parameter less than `1/4` and every collar parameter of `t` at
least that of `q`, is the image under the corner-rounded map of a point `((q.1, y), u)` with `u`
of parameter `4 * q.2 < 1`. -/
private theorem mk_apply_mem_image_prodFun {q : X.boundary × Convexity.StdSimplex ℝ (Fin 2)}
    {t : Y} (hq : (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1 / 4)
    (ht : ∀ r, cY r = t →
      (Convexity.StdSimplex.homeomorphI q.2 : ℝ) ≤ Convexity.StdSimplex.homeomorphI r.2) :
    ((cX q, t) : X × Y) ∈
      cX.prodFun cY '' (univ ×ˢ {u | (Convexity.StdSimplex.homeomorphI u : ℝ) < 1}) := by
  obtain ⟨u, hu, hpush⟩ := cX.exists_push_coe_eq_apply q hq.le
  obtain ⟨y, hy⟩ := cY.exists_push_eq u fun r hr => by linarith [ht r hr]
  refine ⟨(⟨((q.1.val, y) : X × Y), mem_boundary_prod_iff.mpr (Or.inl q.1.property)⟩, u),
    ⟨mem_univ _, show (_ : ℝ) < 1 by linarith⟩, ?_⟩
  rw [prodFun_apply]
  exact Prod.ext hpush hy

/-- A pair `(s, cY r)`, with `r` of parameter less than `1/4` and every collar parameter of `s` at
least that of `r`, is the image under the corner-rounded map of a point `((x, r.1), u)` with `u`
of parameter `4 * r.2 < 1`. -/
private theorem mk_apply_mem_image_prodFun' {r : Y.boundary × Convexity.StdSimplex ℝ (Fin 2)}
    {s : X} (hr : (Convexity.StdSimplex.homeomorphI r.2 : ℝ) < 1 / 4)
    (hs : ∀ q, cX q = s →
      (Convexity.StdSimplex.homeomorphI r.2 : ℝ) ≤ Convexity.StdSimplex.homeomorphI q.2) :
    ((s, cY r) : X × Y) ∈
      cX.prodFun cY '' (univ ×ˢ {u | (Convexity.StdSimplex.homeomorphI u : ℝ) < 1}) := by
  obtain ⟨u, hu, hpush⟩ := cY.exists_push_coe_eq_apply r hr.le
  obtain ⟨x, hx⟩ := cX.exists_push_eq u fun q hq => by linarith [hs q hq]
  refine ⟨(⟨((x, r.1.val) : X × Y), mem_boundary_prod_iff.mpr (Or.inr r.1.property)⟩, u),
    ⟨mem_univ _, show (_ : ℝ) < 1 by linarith⟩, ?_⟩
  rw [prodFun_apply]
  exact Prod.ext hx hpush

/-- **The image of `∂(X × Y) × [0, 1)` under the corner-rounded map** is the set of pairs
`(x, y)` such that `x` is `cX (x₀, a)` with `a` of parameter less than `1/4`, or `y` is
`cY (y₀, b)` with `b` of parameter less than `1/4`. -/
theorem image_prodFun_setOf_lt_one :
    cX.prodFun cY '' (univ ×ˢ {u | (Convexity.StdSimplex.homeomorphI u : ℝ) < 1}) =
      ({p : X × Y | p.1 ∈ cX '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1 / 4} ∨
        p.2 ∈ cY '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1 / 4}} :
        Set (X × Y)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, u⟩, ⟨-, hu : (_ : ℝ) < 1⟩, rfl⟩
    have hu' : (Convexity.StdSimplex.homeomorphI
        (collarPushParam (Convexity.StdSimplex.single 0, u)) : ℝ) < 1 / 4 := by
      rw [coe_homeomorphI_collarPushParam_single_zero_left]
      linarith
    rw [prodFun_apply]
    rcases mem_boundary_prod_iff.mp x.property with hx | hy
    · exact Or.inl ⟨(⟨_, hx⟩, _), hu', (cX.push_coe ⟨_, hx⟩ u).symm⟩
    · exact Or.inr ⟨(⟨_, hy⟩, _), hu', (cY.push_coe ⟨_, hy⟩ u).symm⟩
  · rintro ⟨s, t⟩
      (⟨q, hq : (_ : ℝ) < _, rfl : cX q = s⟩ | ⟨r, hr : (_ : ℝ) < _, rfl : cY r = t⟩)
    · by_cases ht : ∀ r, cY r = t →
          (Convexity.StdSimplex.homeomorphI q.2 : ℝ) ≤ Convexity.StdSimplex.homeomorphI r.2
      · exact mk_apply_mem_image_prodFun cX cY hq ht
      · push Not at ht
        obtain ⟨r, rfl, hr⟩ := ht
        exact mk_apply_mem_image_prodFun' cX cY (hr.trans hq) fun q' hq' => by
          rw [cX.injective hq']
          exact hr.le
    · by_cases hs : ∀ q, cX q = s →
          (Convexity.StdSimplex.homeomorphI r.2 : ℝ) ≤ Convexity.StdSimplex.homeomorphI q.2
      · exact mk_apply_mem_image_prodFun' cX cY hr hs
      · push Not at hs
        obtain ⟨q, rfl, hq⟩ := hs
        exact mk_apply_mem_image_prodFun cX cY (hq.trans hr) fun r' hr' => by
          rw [cY.injective hr']
          exact hq.le

/-- **The corner-rounded map is a topological collar** of the boundary of `X.prod Y` on
`∂(X × Y) × [0, 1)`, read through `Convexity.StdSimplex.homeomorphI`: it is an embedding, as an
injective continuous map from a compact space, and its image is open
(`SymplecticGeometry.PLCell.BoundaryCollar.image_prodFun_setOf_lt_one`), as the collars of `∂X`
and `∂Y` are open embeddings on `[0, 1)`. -/
theorem isCollar_prodFun :
    TauCeti.IsCollar (Subtype.val : (X.prod Y).boundary → X.prod Y) fun p =>
      cX.prodFun cY (p.1, Convexity.StdSimplex.homeomorphI.symm
        (inclusion Ico_subset_Icc_self p.2)) := by
  refine Convexity.StdSimplex.isCollar_of_isEmbedding
    ((cX.isPLMap_prodFun cY).isClosedEmbedding (cX.prodFun_injective cY)).isEmbedding ?_
    (cX.prodFun_single_zero cY)
  rw [image_prodFun_setOf_lt_one]
  exact ((cX.isOpen_image_setOf_lt (by norm_num)).preimage continuous_fst).union
    ((cY.isOpen_image_setOf_lt (by norm_num)).preimage continuous_snd)

/-- **The collar of the boundary of a product of cells** built from collars `cX` and `cY` of the
boundaries of the factors by rounding the corner: the corner-rounded map
`SymplecticGeometry.PLCell.BoundaryCollar.prodFun`, which sends `((x, y), u)` to the pair of the
pushes of `x` along `cX` and of `y` along `cY` at the time `u`. -/
def prod : (X.prod Y).BoundaryCollar where
  toFun := cX.prodFun cY
  isPLMap' := cX.isPLMap_prodFun cY
  injective' := cX.prodFun_injective cY
  isCollar' := cX.isCollar_prodFun cY

/-- The collar of the boundary of a product of cells is the corner-rounded map. -/
@[simp]
theorem coe_prod : ⇑(cX.prod cY) = cX.prodFun cY :=
  (rfl)

end BoundaryCollar

/-! ### Products of collared cells -/

/-- **The product of two collared cells is collared**: the face of `X.prod Y` at `(s, t)` is
isomorphic to the product of the faces of `X` at `s` and of `Y` at `t`
(`SymplecticGeometry.PLCell.faceProdIso`), whose boundary has the collar
`SymplecticGeometry.PLCell.BoundaryCollar.prod` built from collars of the boundaries of the two
faces. -/
theorem IsCollared.prod (hX : X.IsCollared) (hY : Y.IsCollared) : (X.prod Y).IsCollared := by
  refine isCollared_iff.mpr fun ⟨s, t⟩ => ?_
  obtain ⟨cX⟩ := isCollared_iff.mp hX s
  obtain ⟨cY⟩ := isCollared_iff.mp hY t
  exact (Iso.nonempty_boundaryCollar_iff (faceProdIso X Y s t)).mpr ⟨cX.prod cY⟩

end PLCell

end SymplecticGeometry

end
