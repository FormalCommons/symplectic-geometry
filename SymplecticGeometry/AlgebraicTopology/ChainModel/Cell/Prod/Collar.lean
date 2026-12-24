/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Collar
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pseudomanifold

/-!
# Collars of products of cells

This file is about the boundary `SymplecticGeometry.PLCell.boundary` of the product `X.prod Y` of
two cells, the first step towards collaring it from collars of `∂X` and `∂Y` by rounding the
corner [RourkeSanderson1972, Chapter 2].

A point `(x, y)` of `X.prod Y` lies in the boundary exactly when `x` lies in `∂X` or `y` in `∂Y`
(`SymplecticGeometry.PLCell.mem_boundary_prod_iff`), so that `∂(X × Y) = ∂X × Y ∪ X × ∂Y`
(`SymplecticGeometry.PLCell.boundary_prod`). The two pieces come with their triangulations:

* the inclusions `∂X × Y → ∂(X × Y)` and `X × ∂Y → ∂(X × Y)`
  (`SymplecticGeometry.PLCell.boundaryProdInl`, `SymplecticGeometry.PLCell.boundaryProdInr`) are
  piecewise linear from the products of the boundary triangulations with the triangulations of
  the cells to the boundary triangulation of the product;
* the boundary triangulation of the product restricts the triangulation of `X × Y` to the
  pseudomanifold boundary of the staircase product `P ×ₗ Q` of the subcomplexes of the greatest
  strata, and that boundary is the join of `∂P ×ₗ Q` and `P ×ₗ ∂Q`
  (`SymplecticGeometry.PLCell.pseudomanifoldBoundary_prod_subcomplex_top`);
* the image of each inclusion is the polyhedron of the corresponding one of these two subcomplexes
  in the triangulation of `X × Y` (`SymplecticGeometry.PLCell.boundary_prod_univ_eq_image`,
  `SymplecticGeometry.PLCell.mem_range_boundaryProdInl_iff`, and their mirror images), and the
  two images cover the boundary
  (`SymplecticGeometry.PLCell.range_boundaryProdInl_union_range_boundaryProdInr`), so that a map
  out of `∂(X × Y)` can be built from its restrictions to the two pieces.

## Main definitions

* `SymplecticGeometry.PLCell.boundaryProdInl`, `SymplecticGeometry.PLCell.boundaryProdInr`: the
  inclusions of `∂X × Y` and `X × ∂Y` into the boundary of `X.prod Y`.
* `SymplecticGeometry.PLCell.boundaryProdInlComplex`,
  `SymplecticGeometry.PLCell.boundaryProdInrComplex`: the subcomplexes `∂P ×ₗ Q` and `P ×ₗ ∂Q` of
  the boundary complex of the product.

## Main results

* `SymplecticGeometry.PLCell.mem_boundary_prod_iff`, `SymplecticGeometry.PLCell.boundary_prod`:
  the boundary of a product of cells.
* `SymplecticGeometry.PLCell.isPLMap_boundaryProdInl`,
  `SymplecticGeometry.PLCell.isPLMap_boundaryProdInr`: the two inclusions are piecewise linear.
* `SymplecticGeometry.PLCell.pseudomanifoldBoundary_prod_subcomplex_top`: the boundary complex of
  the product is the join of the two subcomplexes.
* `SymplecticGeometry.PLCell.mem_range_boundaryProdInl_iff`,
  `SymplecticGeometry.PLCell.mem_range_boundaryProdInr_iff`: the images of the inclusions are the
  polyhedra of the two subcomplexes of the boundary complex of the product.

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
  fun p q h => by
    have h' : ((p.1.val, p.2) : X × Y) = (q.1.val, q.2) :=
      congrArg (fun r : (X.prod Y).boundary => (r.val : X × Y)) h
    exact Prod.ext (Subtype.ext (Prod.ext_iff.mp h').1) (Prod.ext_iff.mp h').2

/-- The inclusion of `X × ∂Y` into the boundary of `X.prod Y` is injective. -/
theorem boundaryProdInr_injective : Function.Injective (boundaryProdInr X Y) :=
  fun p q h => by
    have h' : ((p.1, p.2.val) : X × Y) = (q.1, q.2.val) :=
      congrArg (fun r : (X.prod Y).boundary => (r.val : X × Y)) h
    exact Prod.ext (Prod.ext_iff.mp h').1 (Subtype.ext (Prod.ext_iff.mp h').2)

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
the boundary triangulation of the product restricts to, is the join of `∂P ×ₗ Q` and
`P ×ₗ ∂Q`. -/
theorem pseudomanifoldBoundary_prod_subcomplex_top :
    ((X.prod Y).subcomplex ⊤).pseudomanifoldBoundary ((X.prod Y).dim ⊤) =
      boundaryProdInlComplex X Y ⊔ boundaryProdInrComplex X Y := by
  ext σ
  rw [PreAbstractSimplicialComplex.mem_faces, PreAbstractSimplicialComplex.mem_faces,
    prod_subcomplex, prod_dim, fst_top_prod, snd_top_prod,
    PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProdLex_iff
      (X.isPseudomanifold ⊤).isPure (Y.isPseudomanifold ⊤).isPure,
    PreAbstractSimplicialComplex.mem_sup, boundaryProdInlComplex_def, boundaryProdInrComplex_def]
  constructor
  · rintro ⟨hσ, h | h⟩
    · exact Or.inl ((PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mpr
        ⟨h, ((PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mp hσ).2⟩)
    · exact Or.inr ((PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mpr
        ⟨((PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mp hσ).1, h⟩)
  · rintro (h | h)
    · have hσ := PreAbstractSimplicialComplex.orderedProdLex_mono
        (PreAbstractSimplicialComplex.pseudomanifoldBoundary_le _ _) le_rfl h
      exact ⟨hσ, Or.inl ((PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mp h).1⟩
    · have hσ := PreAbstractSimplicialComplex.orderedProdLex_mono le_rfl
        (PreAbstractSimplicialComplex.pseudomanifoldBoundary_le _ _) h
      exact ⟨hσ, Or.inr ((PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mp h).2⟩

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

/-- **The image of `∂X × Y` is the polyhedron of `∂P ×ₗ Q`**, a subcomplex of the complex
that the boundary triangulation of `X.prod Y` restricts
(`SymplecticGeometry.PLCell.boundaryProdInlComplex_le`): a point of the boundary lies in the image
of `boundaryProdInl` exactly when the support of its barycentric coordinates in the triangulation
of `X.prod Y` is a face of `∂P ×ₗ Q`. -/
theorem mem_range_boundaryProdInl_iff (x : (X.prod Y).boundary) :
    x ∈ range (boundaryProdInl X Y) ↔
      ((X.prod Y).triangulation.e.symm x.val).val.support ∈ boundaryProdInlComplex X Y := by
  rw [mem_range_boundaryProdInl_iff_mem_prod, boundary_prod_univ_eq_image,
    OrderedTriangulation.mem_image_e_realizationPolyhedron]

/-- **The image of `X × ∂Y` is the polyhedron of `P ×ₗ ∂Q`**, a subcomplex of the complex
that the boundary triangulation of `X.prod Y` restricts
(`SymplecticGeometry.PLCell.boundaryProdInrComplex_le`): a point of the boundary lies in the image
of `boundaryProdInr` exactly when the support of its barycentric coordinates in the triangulation
of `X.prod Y` is a face of `P ×ₗ ∂Q`. -/
theorem mem_range_boundaryProdInr_iff (x : (X.prod Y).boundary) :
    x ∈ range (boundaryProdInr X Y) ↔
      ((X.prod Y).triangulation.e.symm x.val).val.support ∈ boundaryProdInrComplex X Y := by
  rw [mem_range_boundaryProdInr_iff_mem_prod, univ_prod_boundary_eq_image,
    OrderedTriangulation.mem_image_e_realizationPolyhedron]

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

end PLCell

end SymplecticGeometry

end
