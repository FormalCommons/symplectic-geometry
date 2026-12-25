/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Collar.Basic
public import SymplecticGeometry.Topology.PL.Triangulation.Glue
public import SymplecticGeometry.Topology.PL.Triangulation.SpaceEq

/-!
# Gluing the collar's prism to the rest of the cell

Let `c : X.BoundaryCollar` be a collar of the boundary of a cell `X` and `T` a PL triangulation
of the boundary. The cell is the union of two closed sets: the image `range c` of the collar, and
the rest `Q`, the complement of the image of the points of parameter less than `1`. They meet in
level `1` of the collar (`BoundaryCollar.range_inter_compl_image_setOf_lt_one`).

Given

* a retriangulation `r` of `T.triangulation`, and a map `G` from the coordinate space of
  `T.triangulation` to that of `X.triangulation`, injective on the space of `r.complex` and affine
  on its closed simplices, sending the coordinate vector of `x` to that of `c (x, single 1)`, with
  image complex `N = r.complex.map G`;
* a finite complex `R` in the coordinate space of `X.triangulation` whose space is the set of
  coordinate vectors of the points of `Q` and whose restriction to level `1` is `N`,

as `exists_isSubdivision_space_eq_restrict_eq` and `exists_isSubdivision_coordComplex_map_eq`
provide them, we build the data `SymplecticGeometry.PLCell.BoundaryCollar.glueData` for gluing
two ordered triangulations (`OrderedTriangulation.GlueData`):

* on `range c`, the prism over `r` moved onto the image of the collar (`BoundaryCollar.prism`),
  with its subcomplex `r.prismLevel 1` at level `1`, which is full
  (`OrderedTriangulation.Retriangulation.mem_prismLevel_of_subset_vertices`);
* on `Q`, the triangulation `OrderedTriangulation.ofSpaceEqImage` given by `R`, its vertices
  ordered by a linear order (`BoundaryCollar.restVertexOrder`) that extends the order that `N`
  receives from `r` along the inclusion of the vertices of `N` into those of `R`, with the image
  of the vertex scheme of `N` as subcomplex;
* the vertex identification `Retriangulation.prismLevelOneMapOrderIso` followed by
  `AbstractSimplicialComplex.orderIsoVerticesMap` for that inclusion.

A point of level `1` of the prism has as coordinate vector in `X` the point with the same
barycentric coordinates on the corresponding vertices of `N`
(`BoundaryCollar.coord_eq_linearCombination_prismLevelOneMapOrderIso`), and so does the point of
`Q` with those coordinates in `R` (`OrderedTriangulation.coord_coe_homeomorphOfSpaceEqImage_apply`);
injectivity of the coordinates gives the compatibility of the two homeomorphisms.

The glued triangulation is related to `X.triangulation` by the identity, piecewise linearly in
both directions (`BoundaryCollar.isPLMap_id_glueData_triangulation`,
`BoundaryCollar.isPLMap_id_glueData_triangulation_symm`): both pieces sit piecewise linearly in
`X` (`BoundaryCollar.isPLMap_prism_val`, `OrderedTriangulation.isPLMap_val_ofSpaceEqImage`), so
`OrderedTriangulation.GlueData.isPLMap_id_of_isPLMap_val` applies. Data as above always exist
(`BoundaryCollar.exists_isPLMap_id_glueData_triangulation`). When the boundary is empty,
`range c`, `N` and level `1` are empty and no separate case is needed.

This is the triangulation of a collared cell in Pardon's proof of [Pardon2016, Lemma 8.7.7]: the
collar is triangulated as a product and glued to a triangulation of the rest of the cell along
level `1`.

## Main definitions

* `SymplecticGeometry.PLCell.BoundaryCollar.glueData`: the data for gluing the collar's prism to
  a triangulation of the rest of the cell.

## Main results

* `SymplecticGeometry.PLCell.BoundaryCollar.image_prism_e_realizationPolyhedron_prismLevel_one`:
  level `1` of the moved prism is level `1` of the collar.
* `SymplecticGeometry.PLCell.BoundaryCollar.isPLMap_id_glueData_triangulation_symm`: the identity
  of `X` is piecewise linear from `X.triangulation` to the glued triangulation.
* `SymplecticGeometry.PLCell.BoundaryCollar.exists_isPLMap_id_glueData_triangulation`: data for
  the gluing exist.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section



namespace SymplecticGeometry

open Set AbstractSimplicialComplex OrderedTriangulation

namespace PLCell

universe u

namespace BoundaryCollar

variable {X : PLCell.{u}} (c : X.BoundaryCollar) {T : X.BoundaryPLTriangulation}
  (r : T.triangulation.Retriangulation)

/-- **Level `1` of the moved prism is level `1` of the collar.** The polyhedron of the subcomplex
`r.prismLevel 1` of the prism moved onto the image of the collar is, under its triangulation
homeomorphism, the set of points `c (x, single 1)`. -/
theorem image_prism_e_realizationPolyhedron_prismLevel_one :
    (c.prism r).e '' realizationPolyhedron (c.prism r).K (r.prismLevel 1) =
      Subtype.val ⁻¹' range fun x => c (x, Convexity.StdSimplex.single 1) := by
  refine (r.prism.image_map_e_realizationPolyhedron (P := r.prismLevel 1) _).trans ?_
  rw [r.image_e_realizationPolyhedron_prismLevel_one]
  ext z
  obtain ⟨p, rfl⟩ := c.isClosedEmbedding.isEmbedding.toHomeomorph.surjective z
  rw [(Homeomorph.injective _).mem_set_image, mem_ofPred_eq, mem_preimage,
    Topology.IsEmbedding.toHomeomorph_apply_coe]
  refine ⟨fun hp => ⟨p.1, by rw [← hp]⟩, fun ⟨x, hx⟩ => ?_⟩
  exact (congrArg Prod.snd (c.injective hx)).symm

variable {G : (T.triangulation.ι → ℝ) → (X.triangulation.ι → ℝ)} {hG : InjOn G r.complex.space}
  {haffG : ∀ σ ∈ r.complex.faces, ∃ g : (T.triangulation.ι → ℝ) →ᵃ[ℝ] (X.triangulation.ι → ℝ),
    EqOn G g (convexHull ℝ (σ : Set _))}
  {N R : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ)}

/-- A complex `N` that is the restriction of `R` to a set is a subcomplex of `R`. -/
theorem le_of_restrict_eq {B : Set (X.triangulation.ι → ℝ)} (hRN : R.restrict B = N) : N ≤ R :=
  hRN ▸ Geometry.SimplicialComplex.restrict_le

/-- The **vertex order of the rest of the cell**: a linear order on the vertices of `R` for which
the inclusion of the vertices of the subcomplex `N = r.complex.map G` is strictly monotone, the
vertices of `N` being ordered as those of `r` (`Geometry.SimplicialComplex.Vertex.mapLinearOrder`).
-/
@[implicit_reducible]
def restVertexOrder (hGN : r.complex.map G hG haffG = N) (hNR : N ≤ R) :
    LinearOrder (Geometry.SimplicialComplex.Vertex R) :=
  letI := Geometry.SimplicialComplex.Vertex.mapLinearOrder r.complex hGN
  (exists_linearOrder_strictMono_of_injective
    (Geometry.SimplicialComplex.Vertex.inclusion_injective hNR)).choose

theorem strictMono_inclusion_restVertexOrder (hGN : r.complex.map G hG haffG = N) (hNR : N ≤ R) :
    letI := Geometry.SimplicialComplex.Vertex.mapLinearOrder r.complex hGN
    letI := restVertexOrder r hGN hNR
    StrictMono (Geometry.SimplicialComplex.Vertex.inclusion hNR) :=
  letI := Geometry.SimplicialComplex.Vertex.mapLinearOrder r.complex hGN
  (exists_linearOrder_strictMono_of_injective
    (Geometry.SimplicialComplex.Vertex.inclusion_injective hNR)).choose_spec

/-- The rest of the cell, the complement of the image of the points of parameter less than `1`,
is closed. -/
theorem isClosed_compl_image_setOf_lt_one :
    IsClosed (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ :=
  (c.isOpen_image_setOf_lt le_rfl).isClosed_compl

/-- The image of the collar and the rest of the cell cover the cell. -/
theorem range_union_compl_image_setOf_lt_one :
    range c ∪ (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ = univ :=
  eq_univ_of_forall fun z => by
    by_cases hz : z ∈ range c
    exacts [Or.inl hz, Or.inr fun ⟨q, _, hq⟩ => hz ⟨q, hq⟩]

/-- The **data for gluing the collar's prism to the rest of the cell.** On the image of the
collar, the prism over `r` moved there, glued along its subcomplex at level `1`; on the rest of
the cell, the triangulation given by `R`, with its vertices ordered by `restVertexOrder`, glued
along the vertex scheme of its restriction `N` to level `1`, carried to the vertices of `R`. The
vertex `(v, 1)` of the prism is identified with the vertex `G v` of `N`. -/
@[expose]
def glueData (hGN : r.complex.map G hG haffG = N)
    (hGc : ∀ x, G (T.triangulation.coord x) =
      X.triangulation.coord (c (x, Convexity.StdSimplex.single 1)))
    (hRf : R.faces.Finite)
    (hRQ : R.space = X.triangulation.coord ''
      (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ)
    (hRN : R.restrict
      (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)) = N) :
    GlueData (range c) (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ :=
  letI := Geometry.SimplicialComplex.Vertex.mapLinearOrder r.complex hGN
  letI := restVertexOrder r hGN (le_of_restrict_eq hRN)
  { isClosed_left := c.isClosedEmbedding.isClosed_range
    isClosed_right := c.isClosed_compl_image_setOf_lt_one
    union_eq_univ := c.range_union_compl_image_setOf_lt_one
    s := c.prism r
    t := X.triangulation.ofSpaceEqImage R hRf hRQ
    P := r.prismLevel 1
    Q := (Geometry.SimplicialComplex.Vertex.vertexScheme N).toPreAbstractSimplicialComplex.map
      (Geometry.SimplicialComplex.Vertex.inclusion (le_of_restrict_eq hRN))
    P_le := r.prismLevel_le 1
    Q_le := Geometry.SimplicialComplex.Vertex.map_inclusion_le _
    φ := (r.prismLevelOneMapOrderIso hGN).trans
      ((Geometry.SimplicialComplex.Vertex.vertexScheme N).orderIsoVerticesMap
        (strictMono_inclusion_restVertexOrder r hGN (le_of_restrict_eq hRN)))
    map_φ_le := by
      refine le_of_eq ?_
      rw [OrderIso.toEquiv_trans, Equiv.coe_trans, ← PreAbstractSimplicialComplex.map_map,
        ← Equiv.coe_toEmbedding, r.map_prismLevelOneMapOrderIso hGN]
      exact map_orderIsoVerticesMap _ _
    full := fun τ hτ hv => r.mem_prismLevel_of_subset_vertices τ hτ hv
    image_e_realizationPolyhedron := by
      rw [c.image_prism_e_realizationPolyhedron_prismLevel_one,
        ← c.range_inter_compl_image_setOf_lt_one]
      ext z
      simp only [mem_preimage, mem_inter_iff, Subtype.coe_prop, true_and]
    e_eq_e := by
      intro w x y hx hy
      apply X.triangulation.coord_injective
      -- The point `x` lies on the polyhedron of level `1`, by fullness.
      have hxP : x ∈ realizationPolyhedron (c.prism r).K (r.prismLevel 1) := by
        rw [mem_realizationPolyhedron]
        refine r.mem_prismLevel_of_subset_vertices _ (support_mem _ x) ?_
        rw [hx, Finsupp.mapDomain_support_of_injective Subtype.val_injective]
        intro p hp
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
        exact v.property
      set A' := (c.prism r).e '' realizationPolyhedron (c.prism r).K (r.prismLevel 1)
      set z : A' := ⟨(c.prism r).e x, mem_image_of_mem _ hxP⟩
      -- Its barycentric coordinates in the restriction to level `1` are `w`.
      have hw : (((c.prism r).restrict (r.prismLevel 1) (r.prismLevel_le 1) A' rfl).e.symm
          z).val = w :=
        Finsupp.mapDomain_injective Subtype.val_injective (by
          rw [restrict_e_symm_val, Homeomorph.symm_apply_apply, hx])
      have hz : ((c.prism r).e x : X) = ((z : range c) : X) := rfl
      rw [hz, c.coord_eq_linearCombination_prismLevelOneMapOrderIso r hGN hGc rfl z, hw,
        ofSpaceEqImage_e, Homeomorph.trans_apply, coord_coe_homeomorphOfSpaceEqImage_apply,
        Geometry.SimplicialComplex.Vertex.realizationToAmbient_realizationHomeomorph, hy,
        Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain]
      congr 2
      funext v
      simp only [Function.comp_apply, OrderIso.trans_apply, coe_orderIsoVerticesMap_apply,
        Geometry.SimplicialComplex.Vertex.inclusion_val] }


variable (hGN : r.complex.map G hG haffG = N)
  (hGc : ∀ x, G (T.triangulation.coord x) =
    X.triangulation.coord (c (x, Convexity.StdSimplex.single 1)))
  (hRf : R.faces.Finite)
  (hRQ : R.space = X.triangulation.coord ''
    (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ)
  (hRN : R.restrict
    (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)) = N)

/-- The triangulation of the image of the collar in `glueData` is the prism over `r` moved
there. -/
theorem glueData_s : (c.glueData r hGN hGc hRf hRQ hRN).s = c.prism r :=
  (rfl)

/-- The triangulation of the rest of the cell in `glueData` is the one given by `R`, with its
vertices ordered by `restVertexOrder`. -/
theorem glueData_t :
    (c.glueData r hGN hGc hRf hRQ hRN).t =
      letI := restVertexOrder r hGN (le_of_restrict_eq hRN)
      X.triangulation.ofSpaceEqImage R hRf hRQ :=
  (rfl)

/-- **The glued triangulation is piecewise linear into `X`.** The identity of `X` is piecewise
linear from the triangulation glued from `glueData` to `X.triangulation`: the inclusions of the
image of the collar and of the rest of the cell are piecewise linear from the moved prism and
from the triangulation given by `R`. -/
theorem isPLMap_id_glueData_triangulation :
    (c.glueData r hGN hGc hRf hRQ hRN).triangulation.IsPLMap X.triangulation id :=
  letI := restVertexOrder r hGN (le_of_restrict_eq hRN)
  GlueData.isPLMap_id_of_isPLMap_val _ (c.isPLMap_prism_val r)
    (X.triangulation.isPLMap_val_ofSpaceEqImage hRf hRQ)

/-- **`X.triangulation` is piecewise linear into the glued triangulation.** The identity of `X`
is piecewise linear from `X.triangulation` to the triangulation glued from `glueData`. -/
theorem isPLMap_id_glueData_triangulation_symm :
    X.triangulation.IsPLMap (c.glueData r hGN hGc hRf hRQ hRN).triangulation id :=
  IsPLMap.symm (f := Homeomorph.refl X) (c.isPLMap_id_glueData_triangulation r hGN hGc hRf hRQ hRN)

omit hGN hGc hRf hRQ hRN in
/-- **The collar's prism glues to the rest of the cell.** For every collar `c` and PL
triangulation `T` of the boundary there are data as in `glueData`: a retriangulation `r` of
`T.triangulation`, a map `G` carrying `r.complex` onto `N` and reading level `1` of the collar,
and a finite complex `R` on the coordinates of the rest of the cell restricting to `N` on level
`1`. The identity of `X` is piecewise linear from `X.triangulation` to the glued triangulation.
-/
theorem exists_isPLMap_id_glueData_triangulation (T : X.BoundaryPLTriangulation) :
    ∃ (r : T.triangulation.Retriangulation)
      (G : (T.triangulation.ι → ℝ) → (X.triangulation.ι → ℝ)) (hG : InjOn G r.complex.space)
      (haffG : ∀ σ ∈ r.complex.faces, ∃ g : (T.triangulation.ι → ℝ) →ᵃ[ℝ]
        (X.triangulation.ι → ℝ), EqOn G g (convexHull ℝ (σ : Set _)))
      (N R : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ))
      (hGN : r.complex.map G hG haffG = N)
      (hGc : ∀ x, G (T.triangulation.coord x) =
        X.triangulation.coord (c (x, Convexity.StdSimplex.single 1)))
      (hRf : R.faces.Finite)
      (hRQ : R.space = X.triangulation.coord ''
        (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ)
      (hRN : R.restrict
        (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)) = N),
      X.triangulation.IsPLMap (c.glueData r hGN hGc hRf hRQ hRN).triangulation id := by
  obtain ⟨P, F, hF, haff, hP, hPf, hFc, hPc⟩ := c.exists_isSubdivision_map_space_eq T
  obtain ⟨N, R, hNf, hN, hRf, hRQ, hRN⟩ :=
    c.exists_isSubdivision_space_eq_restrict_eq T hF haff hP hPf hFc hPc
  obtain ⟨L₁, G, hG, haffG, hL₁f, hL₁, hGc, hGN⟩ :=
    c.exists_isSubdivision_coordComplex_map_eq T hF haff hP hFc hN
  -- The retriangulation with complex `L₁`; `G` reads it as it reads `L₁`.
  let r := Retriangulation.ofIsSubdivision L₁ (hL₁f.2 hNf) hL₁
  obtain ⟨hG', haffG', hGN'⟩ : ∃ (hG' : InjOn G r.complex.space)
      (haffG' : ∀ σ ∈ r.complex.faces, ∃ g : (T.triangulation.ι → ℝ) →ᵃ[ℝ]
        (X.triangulation.ι → ℝ), EqOn G g (convexHull ℝ (σ : Set (T.triangulation.ι → ℝ)))),
      r.complex.map G hG' haffG' = N := by
    rw [Retriangulation.ofIsSubdivision_complex]
    exact ⟨hG, haffG, hGN⟩
  exact ⟨r, G, hG', haffG', N, R, hGN', hGc, hRf, hRQ, hRN,
    c.isPLMap_id_glueData_triangulation_symm r hGN' hGc hRf hRQ hRN⟩

end BoundaryCollar

end PLCell

end SymplecticGeometry

end
