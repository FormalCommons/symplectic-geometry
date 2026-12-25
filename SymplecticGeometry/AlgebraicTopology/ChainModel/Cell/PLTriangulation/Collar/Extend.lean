/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Collar.Glue

/-!
# Extending a PL triangulation of the boundary over a collared cell

Let `X` be a cell with a collar `c` of its boundary and `T` a PL triangulation of the boundary.
The triangulation of `X` glued from the collar's prism and the rest of the cell
(`SymplecticGeometry.PLCell.BoundaryCollar.glueData`, in `Collar/Glue.lean`) has level `0` of the
prism as a subcomplex, whose polyhedron is the boundary and whose vertices are those of
`T.triangulation`, with the same faces. Carrying the stratum subcomplexes of `T` into the glued
complex along this identification of vertices
(`SymplecticGeometry.PLCell.BoundaryCollar.glueDataVertex`), and taking the whole glued complex
for the greatest stratum, gives a PL triangulation of `X`
(`SymplecticGeometry.PLCell.BoundaryCollar.glueDataPLTriangulation`): a point lies in a proper
closed stratum exactly when it lies on the boundary and its barycentric coordinates in `T` are
supported on a face of the subcomplex of that stratum, and its barycentric coordinates in the
glued triangulation are those in `T`, carried along the identification of vertices
(`SymplecticGeometry.PLCell.BoundaryCollar.glueData_triangulation_e_symm_val`).

Since every collared cell has a collar of its boundary, and data for the gluing always exist
(`SymplecticGeometry.PLCell.BoundaryCollar.exists_isPLMap_id_glueData_triangulation`), every PL
triangulation of the boundary of a collared cell extends to a PL triangulation of the cell
(`SymplecticGeometry.PLCell.IsCollared.exists_triangulation_extending`). The two have different
vertex types, so "extends" says that an order isomorphism of the vertices of the boundary
subcomplex with those of `T` carries the faces and the stratum subcomplexes of the restriction to
the boundary onto those of `T`, and induces the identity of the boundary. The proof needs
no separate case for an empty boundary: then level `0` of the glued triangulation is empty.

This is the extension of triangulations in Pardon's proof of [Pardon2016, Lemma 8.7.7]: the
collar is triangulated as a product, with the given triangulation of the boundary at one end, and
glued to a triangulation of the rest of the cell.

## Main definitions

* `SymplecticGeometry.PLCell.BoundaryCollar.glueDataPLTriangulation`: the glued triangulation, with
  the stratum subcomplexes of `T` carried into it, as a PL triangulation of `X`.

## Main results

* `SymplecticGeometry.PLCell.BoundaryCollar.glueData_triangulation_e_symm_val`: on the boundary,
  the barycentric coordinates in the glued triangulation are those in `T`.
* `SymplecticGeometry.PLCell.IsCollared.exists_triangulation_extending`: a PL triangulation of the
  boundary of a collared cell extends over the cell.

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
  {G : (T.triangulation.ι → ℝ) → (X.triangulation.ι → ℝ)}
  {hG : InjOn G r.complex.space}
  {haffG : ∀ σ ∈ r.complex.faces,
    ∃ g : (T.triangulation.ι → ℝ) →ᵃ[ℝ] (X.triangulation.ι → ℝ),
      EqOn G g (convexHull ℝ (σ : Set _))}
  {N R : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ)}
  (hGN : r.complex.map G hG haffG = N)
  (hGc : ∀ x, G (T.triangulation.coord x) =
    X.triangulation.coord (c (x, Convexity.StdSimplex.single 1)))
  (hRf : R.faces.Finite)
  (hRQ : R.space = X.triangulation.coord ''
    (c '' {q | (Convexity.StdSimplex.homeomorphI q.2 : ℝ) < 1})ᶜ)
  (hRN : R.restrict
    (X.triangulation.coord '' range fun x => c (x, Convexity.StdSimplex.single 1)) = N)

/-- The vertex of the triangulation glued from `glueData` that corresponds to a vertex of
`T.triangulation`: a vertex of level `0`, through `glueDataLevelZeroOrderIso`. -/
def glueDataVertex (v : T.triangulation.ι) : (c.glueData r hGN hGc hRf hRQ hRN).triangulation.ι :=
  ((c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN).symm v : _)

/-- `glueDataVertex v` is the vertex of level `0` that corresponds to `v`. -/
theorem glueDataVertex_def (v : T.triangulation.ι) :
    c.glueDataVertex r hGN hGc hRf hRQ hRN v =
      ((c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN).symm v : _) :=
  (rfl)

/-- Distinct vertices of `T.triangulation` give distinct vertices of the glued triangulation. -/
theorem glueDataVertex_injective : Function.Injective (c.glueDataVertex r hGN hGc hRf hRQ hRN) :=
  Subtype.val_injective.comp (OrderIso.injective _)

/-- The vertex of the glued triangulation that corresponds to the image of a vertex `p` of level
`0` under `glueDataLevelZeroOrderIso` is `p` itself. -/
@[simp]
theorem glueDataVertex_glueDataLevelZeroOrderIso
    (p : (c.glueDataLevelZero r hGN hGc hRf hRQ hRN).vertices) :
    c.glueDataVertex r hGN hGc hRf hRQ hRN (c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN p) =
      p := by
  rw [glueDataVertex_def, OrderIso.symm_apply_apply]

/-- **Level `0` of the glued triangulation is the image of `T`.** The complex of `T.triangulation`,
carried along `glueDataVertex`, is the subcomplex `glueDataLevelZero` of the glued complex. -/
theorem map_glueDataVertex :
    T.triangulation.K.toPreAbstractSimplicialComplex.map (c.glueDataVertex r hGN hGc hRf hRQ hRN) =
      c.glueDataLevelZero r hGN hGc hRf hRQ hRN := by
  classical
  set F := c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN
  have h := PreAbstractSimplicialComplex.map_symm_of_map_eq F.toEquiv
    (c.map_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN)
  have hv :
      c.glueDataVertex r hGN hGc hRf hRQ hRN = Subtype.val ∘ ⇑F.toEquiv.symm.toEmbedding :=
    funext fun v => (c.glueDataVertex_def r hGN hGc hRf hRQ hRN v)
  rw [hv, ← PreAbstractSimplicialComplex.map_map, h]
  exact PreAbstractSimplicialComplex.map_val_toComplexOnVertices _

/-- **On the boundary, the glued triangulation has the coordinates of `T`.** The barycentric
coordinates of a point of the boundary in the triangulation glued from `glueData` are its
barycentric coordinates in `T.triangulation`, carried along `glueDataVertex`. -/
theorem glueData_triangulation_e_symm_val (x : X.boundary) :
    ((c.glueData r hGN hGc hRf hRQ hRN).triangulation.e.symm x).val =
      Finsupp.mapDomain (c.glueDataVertex r hGN hGc hRf hRQ hRN)
        (T.triangulation.e.symm x).val := by
  set D := c.glueData r hGN hGc hRf hRQ hRN
  have h := PLHomeomorph.e_symm_ofVertexEquiv_apply_val
    (s := D.triangulation.restrict (c.glueDataLevelZero r hGN hGc hRf hRQ hRN)
      (c.glueDataLevelZero_le r hGN hGc hRf hRQ hRN) X.boundary
      (c.boundary_eq_image_e_realizationPolyhedron_glueDataLevelZero r hGN hGc hRf hRQ hRN))
    (t := T.triangulation) (c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN).toEquiv
    (c.map_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN) x
  rw [c.coe_ofVertexEquiv_glueDataLevelZeroOrderIso, id] at h
  rw [h, ← Finsupp.mapDomain_comp, ← D.triangulation.restrict_e_symm_val
    (c.glueDataLevelZero_le r hGN hGc hRf hRQ hRN)
    (c.boundary_eq_image_e_realizationPolyhedron_glueDataLevelZero r hGN hGc hRf hRQ hRN)]
  congr 1
  funext p
  exact (c.glueDataVertex_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN p).symm

/-- The support of the barycentric coordinates of a point of the boundary in the glued
triangulation is the image under `glueDataVertex` of their support in `T.triangulation`. -/
theorem support_glueData_triangulation_e_symm_val (x : X.boundary) :
    ((c.glueData r hGN hGc hRf hRQ hRN).triangulation.e.symm x).val.support =
      (T.triangulation.e.symm x).val.support.image (c.glueDataVertex r hGN hGc hRf hRQ hRN) := by
  classical
  rw [c.glueData_triangulation_e_symm_val,
    Finsupp.mapDomain_support_of_injective (c.glueDataVertex_injective r hGN hGc hRf hRQ hRN)]

open Classical in
/-- The **stratum subcomplexes of the glued triangulation**: for a proper stratum `s`, the
subcomplex of `s` in `T`, carried along `glueDataVertex`; for the greatest stratum, the whole
glued complex. -/
def glueDataSubcomplex (s : X.Idx) :
    PreAbstractSimplicialComplex (c.glueData r hGN hGc hRf hRQ hRN).triangulation.ι :=
  if s = ⊤ then (c.glueData r hGN hGc hRf hRQ hRN).triangulation.K.toPreAbstractSimplicialComplex
  else (T.subcomplex s).map (c.glueDataVertex r hGN hGc hRf hRQ hRN)

/-- For the greatest stratum, `glueDataSubcomplex` is the whole glued complex. -/
theorem glueDataSubcomplex_top :
    c.glueDataSubcomplex r hGN hGc hRf hRQ hRN ⊤ =
      (c.glueData r hGN hGc hRf hRQ hRN).triangulation.K.toPreAbstractSimplicialComplex := by
  simp [glueDataSubcomplex]

/-- For a proper stratum, `glueDataSubcomplex` is the subcomplex of `T`, carried along
`glueDataVertex`. -/
theorem glueDataSubcomplex_of_ne_top {s : X.Idx} (hs : s ≠ ⊤) :
    c.glueDataSubcomplex r hGN hGc hRf hRQ hRN s =
      (T.subcomplex s).map (c.glueDataVertex r hGN hGc hRf hRQ hRN) := by
  simp [glueDataSubcomplex, hs]

/-- The carried subcomplex of a stratum of `T` lies in level `0` of the glued triangulation. -/
theorem map_subcomplex_glueDataVertex_le (s : X.Idx) :
    (T.subcomplex s).map (c.glueDataVertex r hGN hGc hRf hRQ hRN) ≤
      c.glueDataLevelZero r hGN hGc hRf hRQ hRN :=
  (PreAbstractSimplicialComplex.map_mono _ (T.subcomplex_le s)).trans
    (c.map_glueDataVertex r hGN hGc hRf hRQ hRN).le

/-- The stratum subcomplexes of the glued triangulation are subcomplexes of the glued complex. -/
theorem glueDataSubcomplex_le (s : X.Idx) :
    c.glueDataSubcomplex r hGN hGc hRf hRQ hRN s ≤
      (c.glueData r hGN hGc hRf hRQ hRN).triangulation.K.toPreAbstractSimplicialComplex := by
  by_cases hs : s = ⊤
  · rw [hs, glueDataSubcomplex_top]
  · rw [c.glueDataSubcomplex_of_ne_top r hGN hGc hRf hRQ hRN hs]
    exact (c.map_subcomplex_glueDataVertex_le r hGN hGc hRf hRQ hRN s).trans
      (c.glueDataLevelZero_le r hGN hGc hRf hRQ hRN)

/-- A point of `X` lies in the closed stratum of `s` exactly when its barycentric coordinates in
the glued triangulation are supported on a face of `glueDataSubcomplex s`. -/
theorem stratum_le_iff_glueDataSubcomplex (x : X) (s : X.Idx) :
    X.stratum x ≤ s ↔ (c.glueData r hGN hGc hRf hRQ hRN).triangulation.e.symm x ∈
      realizationPolyhedron (c.glueData r hGN hGc hRf hRQ hRN).triangulation.K
        (c.glueDataSubcomplex r hGN hGc hRf hRQ hRN s) := by
  by_cases hs : s = ⊤
  · rw [hs, glueDataSubcomplex_top, realizationPolyhedron_self]
    exact iff_of_true le_top (mem_univ _)
  rw [c.glueDataSubcomplex_of_ne_top r hGN hGc hRf hRQ hRN hs, mem_realizationPolyhedron]
  constructor
  · intro h
    have hx : x ∈ X.boundary := mem_boundary_iff.mpr fun h' => hs (top_le_iff.mp (h' ▸ h))
    have hT := (T.stratum_le_iff_support_mem ⟨x, hx⟩ s).mp h
    rw [show x = ((⟨x, hx⟩ : X.boundary) : X) from rfl,
      c.support_glueData_triangulation_e_symm_val]
    exact PreAbstractSimplicialComplex.image_mem_map_iff
      (c.glueDataVertex_injective r hGN hGc hRf hRQ hRN) |>.mpr hT
  · intro h
    have hx : x ∈ X.boundary := by
      rw [c.boundary_eq_image_e_realizationPolyhedron_glueDataLevelZero r hGN hGc hRf hRQ hRN,
        mem_image_e_realizationPolyhedron]
      exact c.map_subcomplex_glueDataVertex_le r hGN hGc hRf hRQ hRN s h
    rw [show x = ((⟨x, hx⟩ : X.boundary) : X) from rfl,
      c.support_glueData_triangulation_e_symm_val,
      PreAbstractSimplicialComplex.image_mem_map_iff
        (c.glueDataVertex_injective r hGN hGc hRf hRQ hRN)] at h
    exact (T.stratum_le_iff_support_mem ⟨x, hx⟩ s).mpr h

/-- **The glued triangulation as a PL triangulation of `X`.** The triangulation glued from
`glueData`, with the stratum subcomplexes `glueDataSubcomplex`: those of `T`, carried along
`glueDataVertex`, for the proper strata, and the whole glued complex for the greatest one.
The body is exposed so that its triangulation and subcomplexes are these by definition. -/
@[expose]
def glueDataPLTriangulation : X.PLTriangulation where
  triangulation := (c.glueData r hGN hGc hRf hRQ hRN).triangulation
  isPLMap_id := c.isPLMap_id_glueData_triangulation_symm r hGN hGc hRf hRQ hRN
  subcomplex := c.glueDataSubcomplex r hGN hGc hRf hRQ hRN
  subcomplex_le := c.glueDataSubcomplex_le r hGN hGc hRf hRQ hRN
  stratum_le_iff := c.stratum_le_iff_glueDataSubcomplex r hGN hGc hRf hRQ hRN

/-- The triangulation of `glueDataPLTriangulation` is the one glued from `glueData`. -/
@[simp]
theorem glueDataPLTriangulation_triangulation :
    (c.glueDataPLTriangulation r hGN hGc hRf hRQ hRN).triangulation =
      (c.glueData r hGN hGc hRf hRQ hRN).triangulation :=
  (rfl)

/-- The subcomplex of a stratum in `glueDataPLTriangulation` is `glueDataSubcomplex`. -/
@[simp]
theorem glueDataPLTriangulation_subcomplex (s : X.Idx) :
    (c.glueDataPLTriangulation r hGN hGc hRf hRQ hRN).subcomplex s =
      c.glueDataSubcomplex r hGN hGc hRf hRQ hRN s :=
  (rfl)

end BoundaryCollar

/-- **Extension of a PL triangulation of the boundary over a collared cell.** For a collared cell
`X` and a PL triangulation `T` of its boundary there is a PL triangulation `T'` of `X` that
restricts to `T` on the boundary: an order isomorphism `F` from the vertices of the boundary
subcomplex of `T'` to those of `T` carries the faces of the restriction of `T'` to the boundary
onto those of `T`, the piecewise-linear homeomorphism it induces is the identity of the boundary,
and it carries the subcomplex of each stratum in the restriction onto that in `T`. -/
theorem IsCollared.exists_triangulation_extending {X : PLCell.{u}} (hX : X.IsCollared)
    (T : X.BoundaryPLTriangulation) :
    ∃ (T' : X.PLTriangulation) (F : T'.boundarySubcomplex.vertices ≃o T.triangulation.ι)
      (hK : (T'.restrictBoundary T'.boundarySubcomplex_le
          T'.boundary_eq_image).triangulation.K.toPreAbstractSimplicialComplex.map
          F.toEquiv.toEmbedding = T.triangulation.K.toPreAbstractSimplicialComplex),
      ⇑(PLHomeomorph.ofVertexEquiv (s := (T'.restrictBoundary T'.boundarySubcomplex_le
        T'.boundary_eq_image).triangulation) (t := T.triangulation) F.toEquiv hK) = id ∧
      ∀ s, ((T'.restrictBoundary T'.boundarySubcomplex_le T'.boundary_eq_image).subcomplex
        s).map F.toEquiv.toEmbedding = T.subcomplex s := by
  classical
  obtain ⟨c⟩ := hX.nonempty_boundaryCollar
  obtain ⟨r, G, hG, haffG, N, R, hGN, hGc, hRf, hRQ, hRN, -⟩ :=
    c.exists_isPLMap_id_glueData_triangulation T
  -- The PL triangulation, and level `0` as a subcomplex with the boundary as polyhedron.
  obtain ⟨T', P, hP, hA, F, hK, hF⟩ : ∃ (T' : X.PLTriangulation)
      (P : PreAbstractSimplicialComplex T'.triangulation.ι)
      (hP : P ≤ T'.triangulation.K.toPreAbstractSimplicialComplex)
      (hA : X.boundary = T'.triangulation.e '' realizationPolyhedron T'.triangulation.K P)
      (F : P.vertices ≃o T.triangulation.ι)
      (hK : (T'.restrictBoundary hP hA).triangulation.K.toPreAbstractSimplicialComplex.map
          F.toEquiv.toEmbedding = T.triangulation.K.toPreAbstractSimplicialComplex),
      ⇑(PLHomeomorph.ofVertexEquiv (s := (T'.restrictBoundary hP hA).triangulation)
        (t := T.triangulation) F.toEquiv hK) = id :=
    ⟨c.glueDataPLTriangulation r hGN hGc hRf hRQ hRN, _,
      c.glueDataLevelZero_le r hGN hGc hRf hRQ hRN,
      c.boundary_eq_image_e_realizationPolyhedron_glueDataLevelZero r hGN hGc hRf hRQ hRN,
      c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN,
      c.map_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN,
      c.coe_ofVertexEquiv_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN⟩
  obtain rfl := T'.eq_boundarySubcomplex hP hA
  refine ⟨T', F, hK, hF, fun s => ?_⟩
  -- The subcomplexes of both stratified triangulations of the boundary triangulate the same
  -- closed strata, and `F` carries coordinates to coordinates.
  have hx (x : X.boundary) : (T.triangulation.e.symm x).val =
      Finsupp.mapDomain F.toEquiv
        ((T'.restrictBoundary hP hA).triangulation.e.symm x).val := by
    have h := PLHomeomorph.e_symm_ofVertexEquiv_apply_val
      (s := (T'.restrictBoundary hP hA).triangulation) (t := T.triangulation) F.toEquiv hK x
    rwa [hF, id] at h
  rw [Equiv.coe_toEmbedding]
  exact (T'.restrictBoundary hP hA).triangulation.map_eq_of_stratum_le_iff F.toEquiv
    hK hx (T'.restrictBoundary hP hA).subcomplex_le
    (T'.restrictBoundary hP hA).stratum_le_iff T.subcomplex_le T.stratum_le_iff s

end PLCell

end SymplecticGeometry

end
