/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Restrict
public import SymplecticGeometry.Topology.PL.Triangulation.SpaceEq
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Glue
import TauCeti.Analysis.Convex.SimplicialComplex.Relative
import TauCeti.Analysis.Convex.SimplicialComplex.CommonSubdivision.Finite

/-!
# Retriangulations of ordered triangulations

A **retriangulation** of an ordered triangulation `s` (`OrderedTriangulation.Retriangulation`)
is a finite geometric simplicial complex in the coordinate space `s.ι → ℝ` that subdivides the
coordinate complex of `s.K` (`AbstractSimplicialComplex.coordComplex`, whose simplices are
spanned by the standard basis vectors), together with an order of its vertices. A subdivision has
the underlying space of the complex it subdivides, so a retriangulation is a case of the
construction of `SymplecticGeometry/Topology/PL/Triangulation/SpaceEq.lean`: its vertex scheme
triangulates `M` (`Retriangulation.toOrderedTriangulation`, which is
`OrderedTriangulation.ofSpaceEq`), and the identity of `M` is a piecewise-linear homeomorphism
between this triangulation and `s` (`Retriangulation.toPLHomeomorph`, which is
`OrderedTriangulation.PLHomeomorph.ofSpaceEq`). Working in the coordinate space makes Tau Ceti's
subdivision theorems for geometric complexes available: a finite subdivision of a subcomplex of a
retriangulation extends to a retriangulation subdividing it, so do finite subdivisions of finitely
many subcomplexes that agree where they overlap, and two retriangulations have a common
refinement.

## Main definitions

* `OrderedTriangulation.Retriangulation`: retriangulations, with
  `Retriangulation.toOrderedTriangulation` and `Retriangulation.toPLHomeomorph`.
* `OrderedTriangulation.Retriangulation.defaultVerticesOrderIso`: the vertices of the trivial
  retriangulation, the coordinate complex, are the vectors `Pi.single v 1`, ordered as the
  vertices `v` of `s`.
* `OrderedTriangulation.Retriangulation.mapVertexLinearOrder`,
  `OrderedTriangulation.Retriangulation.mapVertexOrderIso`: for a map `G` injective on the space
  of a retriangulation `r` and affine on its closed simplices, the order of the vertices of `r`
  carried to those of the image complex `r.complex.map G` along `v ↦ G v`.

## Main results

* `OrderedTriangulation.Retriangulation.isPLMap_id`,
  `OrderedTriangulation.Retriangulation.isPLMap_id_symm`: the identity of `M` is piecewise linear
  between a retriangulation and `s`, in both directions.
* `OrderedTriangulation.Retriangulation.single_mem_vertices`: the vertices `Pi.single v 1` of the
  coordinate complex are vertices of every retriangulation.
* `OrderedTriangulation.Retriangulation.exists_isSubdivision_restrict_eq`: a retriangulation
  subdividing a given one and extending a given finite subdivision of a subcomplex.
* `OrderedTriangulation.Retriangulation.exists_isSubdivision_forall_restrictConvexHull_eq`: the
  same for finite subdivisions of finitely many subcomplexes that agree where they overlap, the
  agreement being read on closed simplices.
* `OrderedTriangulation.Retriangulation.exists_isSubdivision_isSubdivision`: two
  retriangulations have a common refinement.
* `OrderedTriangulation.Retriangulation.coe_default_e_symm_apply`: the barycentric coordinates
  of a point in the trivial retriangulation are its coordinates in `s`, moved along
  `v ↦ Pi.single v 1`.
* `OrderedTriangulation.Retriangulation.map_defaultVerticesOrderIso`,
  `OrderedTriangulation.Retriangulation.map_defaultVerticesOrderIso_symm`:
  `defaultVerticesOrderIso` carries the faces of `s` onto those of the trivial retriangulation,
  and its inverse carries them back.
* `OrderedTriangulation.Retriangulation.coe_ofVertexEquiv_defaultVerticesOrderIso`,
  `OrderedTriangulation.Retriangulation.coe_ofVertexEquiv_defaultVerticesOrderIso_symm`: the
  piecewise-linear homeomorphisms that `defaultVerticesOrderIso` and its inverse give between
  `s` and the trivial retriangulation are the identity of `M`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open AbstractSimplicialComplex Set
open Geometry.SimplicialComplex (Vertex)

namespace SymplecticGeometry

namespace OrderedTriangulation

universe u

variable {M : Type u} [TopologicalSpace M]

/-- A **retriangulation** of an ordered triangulation `s` of `M`: a finite geometric simplicial
complex in the coordinate space `s.ι → ℝ` that subdivides the coordinate complex of `s`, with a
linear order on its vertices. It triangulates `M` (`Retriangulation.toOrderedTriangulation`), and
the identity of `M` is a piecewise-linear homeomorphism between this triangulation and `s`
(`Retriangulation.toPLHomeomorph`). -/
structure Retriangulation (s : OrderedTriangulation M) where
  /-- The subdividing complex, in the barycentric coordinates of `s`. -/
  complex : Geometry.SimplicialComplex ℝ (s.ι → ℝ)
  /-- The subdividing complex has finitely many simplices. -/
  finite_faces : complex.faces.Finite
  /-- The complex subdivides the coordinate complex of `s`. -/
  isSubdivision : complex.IsSubdivision s.K.coordComplex
  /-- The order of the vertices, on the vertices of `complex` as a type of their own. -/
  [linearOrder : LinearOrder complex.Vertex]

namespace Retriangulation

attribute [instance] linearOrder

variable {s : OrderedTriangulation M}

/-- The retriangulation given by a finite subdivision of the coordinate complex, with its
vertices ordered by a chosen well-order. -/
def ofIsSubdivision (L : Geometry.SimplicialComplex ℝ (s.ι → ℝ)) (hL : L.faces.Finite)
    (h : L.IsSubdivision s.K.coordComplex) : s.Retriangulation where
  complex := L
  finite_faces := hL
  isSubdivision := h
  linearOrder := IsWellOrder.linearOrder WellOrderingRel

@[simp]
theorem ofIsSubdivision_complex (L : Geometry.SimplicialComplex ℝ (s.ι → ℝ))
    (hL : L.faces.Finite) (h : L.IsSubdivision s.K.coordComplex) :
    (ofIsSubdivision L hL h).complex = L :=
  (rfl)

/-- The trivial retriangulation: the coordinate complex itself, with its vertices
`Pi.single v 1` ordered as the vertices `v` of `s` (`Retriangulation.defaultVerticesOrderIso`). -/
instance : Inhabited s.Retriangulation :=
  ⟨{ complex := s.K.coordComplex
     finite_faces := s.K.finite_faces_coordComplex
     isSubdivision := Geometry.SimplicialComplex.IsSubdivision.refl _
     linearOrder := LinearOrder.lift'
       ((Vertex.equivVertices _).trans s.K.coordComplexVerticesEquiv.symm)
       ((Vertex.equivVertices _).trans s.K.coordComplexVerticesEquiv.symm).injective }⟩

@[simp]
theorem default_complex : (default : s.Retriangulation).complex = s.K.coordComplex :=
  (rfl)

/-- A retriangulation has the underlying space of the coordinate complex. -/
theorem space_complex (r : s.Retriangulation) : r.complex.space = s.K.coordComplex.space :=
  r.isSubdivision.space_eq

/-- Each standard basis vector `Pi.single v 1`, a vertex of the coordinate complex, is a vertex of
a retriangulation, since a subdivision keeps the vertices of the complex it subdivides. -/
theorem single_mem_vertices (r : s.Retriangulation) (v : s.ι) :
    Pi.single v (1 : ℝ) ∈ r.complex.vertices :=
  r.isSubdivision.vertices_subset (by simp)

instance (r : s.Retriangulation) : Finite r.complex.vertices :=
  (Geometry.SimplicialComplex.finite_vertices r.finite_faces).to_subtype
/-- The homeomorphism from the realization of the vertex scheme of a retriangulation `r` of `s`
onto `M`: `OrderedTriangulation.homeomorphOfSpaceEq` for `r.complex`, which has the underlying
space of the coordinate complex. It keeps the coordinate vectors in `s.ι → ℝ`
(`Retriangulation.coord_homeomorph_apply`). -/
def homeomorph (r : s.Retriangulation) : Realization r.complex.vertexScheme ≃ₜ M :=
  s.homeomorphOfSpaceEq r.finite_faces r.space_complex

/-- The homeomorphism of a retriangulation onto `M` is `homeomorphOfSpaceEq`. -/
theorem homeomorph_eq_homeomorphOfSpaceEq (r : s.Retriangulation) :
    r.homeomorph = s.homeomorphOfSpaceEq r.finite_faces r.space_complex :=
  (rfl)

/-- In the barycentric coordinates of `s`, the homeomorphism of a retriangulation onto `M` is
the comparison map of the realization of its vertex scheme into the coordinate space. -/
theorem coord_homeomorph_apply (r : s.Retriangulation)
    (y : Realization r.complex.vertexScheme) :
    s.coord (r.homeomorph y) = r.complex.realizationToAmbient y := by
  rw [homeomorph_eq_homeomorphOfSpaceEq, coord_homeomorphOfSpaceEq_apply]

/-- The ordered triangulation of `M` given by a retriangulation `r` of `s`: `ofSpaceEq` for
`r.complex`, ordered by `r`. Its vertex scheme is that of `r.complex` on the vertices of `r` as a
type of their own (`Geometry.SimplicialComplex.Vertex`), with the homeomorphism `r.homeomorph`
read through the relabelling `Geometry.SimplicialComplex.Vertex.realizationHomeomorph`. The body
is exposed so that its vertex type and complex are `r.complex.Vertex` and
`Vertex.vertexScheme r.complex` by definition, and it is `implicit_reducible`, so that `simp`
sees its vertex type as `r.complex.Vertex`. -/
@[expose, implicit_reducible]
def toOrderedTriangulation (r : s.Retriangulation) : OrderedTriangulation M :=
  s.ofSpaceEq r.complex r.finite_faces r.space_complex

/-- The ordered triangulation given by a retriangulation is the one given by its complex, which
has the underlying space of the coordinate complex. -/
theorem toOrderedTriangulation_eq_ofSpaceEq (r : s.Retriangulation) :
    r.toOrderedTriangulation = s.ofSpaceEq r.complex r.finite_faces r.space_complex :=
  (rfl)

@[simp]
theorem toOrderedTriangulation_e (r : s.Retriangulation) :
    r.toOrderedTriangulation.e = (Vertex.realizationHomeomorph r.complex).trans r.homeomorph :=
  s.ofSpaceEq_e r.finite_faces r.space_complex

/-- The triangulation homeomorphism of `r.toOrderedTriangulation` sends a point `y` to the image
under `r.homeomorph` of its relabelling along `Vertex.realizationHomeomorph`. -/
theorem toOrderedTriangulation_e_apply (r : s.Retriangulation)
    (y : Realization r.toOrderedTriangulation.K) :
    r.toOrderedTriangulation.e y = r.homeomorph (Vertex.realizationHomeomorph r.complex y) := by
  rw [toOrderedTriangulation_e]
  -- The realizations of `r.toOrderedTriangulation.K` and of `Vertex.vertexScheme r.complex` are
  -- the same type by definition, which `rw` cannot see through.
  exact Homeomorph.trans_apply _ _ y

/-- Relabelled along `Vertex.realizationHomeomorph`, the inverse of the
triangulation homeomorphism of `r.toOrderedTriangulation` is the inverse of `r.homeomorph`. -/
theorem realizationHomeomorph_toOrderedTriangulation_e_symm (r : s.Retriangulation) (x : M) :
    Vertex.realizationHomeomorph r.complex (r.toOrderedTriangulation.e.symm x) =
      r.homeomorph.symm x :=
  -- The realization of `r.toOrderedTriangulation.K` is that of `Vertex.vertexScheme r.complex` by
  -- definition, and the inverse of a composite of homeomorphisms is the composite of the inverses
  -- (`Homeomorph.symm_trans_apply`, which is `rfl`); `rw` cannot see through the first.
  (Vertex.realizationHomeomorph r.complex).apply_symm_apply (r.homeomorph.symm x)

/-- In the barycentric coordinates of `s`, the triangulation homeomorphism of
`r.toOrderedTriangulation` is the comparison map of the realization of the vertex scheme of
`r.complex` into the coordinate space, read through the relabelling
`Vertex.realizationHomeomorph`. -/
theorem coord_toOrderedTriangulation_e_apply (r : s.Retriangulation)
    (y : Realization r.toOrderedTriangulation.K) :
    s.coord (r.toOrderedTriangulation.e y) =
      r.complex.realizationToAmbient (Vertex.realizationHomeomorph r.complex y) := by
  rw [toOrderedTriangulation_e_apply, coord_homeomorph_apply]

/-- The vertices of the trivial retriangulation are ordered as the vertices of `s`: the order
isomorphism from `s.ι` sending `v` to the standard basis vector `Pi.single v 1`. -/
def defaultVerticesOrderIso : s.ι ≃o (default : s.Retriangulation).toOrderedTriangulation.ι where
  toEquiv := s.K.coordComplexVerticesEquiv.trans (Vertex.equivVertices _).symm
  map_rel_iff' {v w} := by
    -- The order of `default` is lifted along the inverse bijection (`LinearOrder.lift'`), which
    -- has no lemma stating its order: its comparisons unfold to those of the preimages.
    change ((Vertex.equivVertices _).trans s.K.coordComplexVerticesEquiv.symm)
        ((s.K.coordComplexVerticesEquiv.trans (Vertex.equivVertices _).symm) v) ≤
      ((Vertex.equivVertices _).trans s.K.coordComplexVerticesEquiv.symm)
        ((s.K.coordComplexVerticesEquiv.trans (Vertex.equivVertices _).symm) w) ↔ v ≤ w
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

@[simp]
theorem defaultVerticesOrderIso_apply_val (v : s.ι) :
    (defaultVerticesOrderIso v).val = Pi.single v 1 := by
  -- `defaultVerticesOrderIso` is an order isomorphism built on this bijection, and its
  -- application is that of the bijection by definition.
  change ((s.K.coordComplexVerticesEquiv.trans (Vertex.equivVertices _).symm) v).val = _
  rw [Equiv.trans_apply, Vertex.equivVertices_symm_apply_val,
    s.K.coe_coordComplexVerticesEquiv_apply]

/-- The inverse of `defaultVerticesOrderIso` sends the vertex `Pi.single v 1` of the trivial
retriangulation back to `v`. -/
@[simp]
theorem defaultVerticesOrderIso_symm_mk_single (v : s.ι)
    (hv : Pi.single v (1 : ℝ) ∈ (default : s.Retriangulation).complex.vertices) :
    defaultVerticesOrderIso.symm ⟨Pi.single v 1, hv⟩ = v :=
  defaultVerticesOrderIso.symm_apply_eq.mpr (Vertex.ext (defaultVerticesOrderIso_apply_val v).symm)

/-- In the order of the trivial retriangulation, the vertex `Pi.single v 1` is below
`Pi.single w 1` exactly when `v ≤ w`. -/
@[simp]
theorem default_mk_single_le_mk_single_iff {v w : s.ι}
    (hv : Pi.single v (1 : ℝ) ∈ (default : s.Retriangulation).complex.vertices)
    (hw : Pi.single w (1 : ℝ) ∈ (default : s.Retriangulation).complex.vertices) :
    (⟨_, hv⟩ : (default : s.Retriangulation).toOrderedTriangulation.ι) ≤ ⟨_, hw⟩ ↔ v ≤ w :=
  defaultVerticesOrderIso.symm.le_iff_le.symm.trans <| by
    rw [defaultVerticesOrderIso_symm_mk_single, defaultVerticesOrderIso_symm_mk_single]

/-- The order isomorphism `defaultVerticesOrderIso` carries the faces of `s` onto those of the
trivial retriangulation: a set of vertices `σ` of `s` is a face exactly when the standard basis
vectors `Pi.single v 1` of its vertices span a face of the coordinate complex. -/
theorem map_defaultVerticesOrderIso :
    s.K.toPreAbstractSimplicialComplex.map defaultVerticesOrderIso.toEquiv.toEmbedding =
      (default : s.Retriangulation).toOrderedTriangulation.K.toPreAbstractSimplicialComplex := by
  classical
  ext σ
  rw [PreAbstractSimplicialComplex.mem_faces, PreAbstractSimplicialComplex.mem_faces,
    Equiv.coe_toEmbedding, PreAbstractSimplicialComplex.mem_map_equiv_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
  -- The complex of `default.toOrderedTriangulation` is `Vertex.vertexScheme s.K.coordComplex` by
  -- definition.
  change _ ↔ σ ∈ Vertex.vertexScheme s.K.coordComplex
  rw [Vertex.mem_vertexScheme_iff, AbstractSimplicialComplex.mem_coordComplex_faces]
  have hσ : ((σ.map ⟨Vertex.val, Vertex.val_injective⟩ : Finset (s.ι → ℝ)) : Set (s.ι → ℝ)) =
      (fun v => Pi.single v (1 : ℝ)) '' ((σ.map defaultVerticesOrderIso.symm.toEquiv.toEmbedding :
        Finset s.ι) : Set s.ι) := by
    ext x
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk,
      exists_exists_and_eq_and]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [← defaultVerticesOrderIso_apply_val, OrderIso.coe_toEquiv,
      OrderIso.apply_symm_apply]
  refine ⟨fun h => ⟨_, h, hσ.symm⟩, fun ⟨τ, hτ, h⟩ => ?_⟩
  exact Finset.coe_inj.mp ((Set.image_injective.mpr
    (Pi.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0))) (h.trans hσ)) ▸ hτ

/-- The barycentric coordinates of a point `x` of `M` in the trivial retriangulation are its
barycentric coordinates in `s`, moved along `defaultVerticesOrderIso`: the coefficient of the
vertex `Pi.single v 1` is that of `v`. -/
theorem coe_default_e_symm_apply (x : M) :
    ((default : s.Retriangulation).toOrderedTriangulation.e.symm x).val =
      Finsupp.mapDomain defaultVerticesOrderIso (s.e.symm x).val := by
  classical
  -- `defaultVerticesOrderIso` as a bijection onto `Vertex default.complex`.
  let e : s.ι ≃ Vertex (default : s.Retriangulation).complex := defaultVerticesOrderIso.toEquiv
  -- The complex and vertex type of `default.toOrderedTriangulation` are
  -- `Vertex.vertexScheme default.complex` and `Vertex default.complex` by definition; `change`
  -- states the goal on the latter, where the lemmas of `Vertex` apply.
  change ((Vertex.realizationHomeomorph _).symm ((default : s.Retriangulation).homeomorph.symm x) :
      Realization (Vertex.vertexScheme (default : s.Retriangulation).complex)).val =
    Finsupp.mapDomain e (s.e.symm x).val
  set y := (Vertex.realizationHomeomorph _).symm ((default : s.Retriangulation).homeomorph.symm x)
  have h := coord_homeomorph_apply default (Vertex.realizationHomeomorph _ y)
  rw [Vertex.realizationToAmbient_realizationHomeomorph, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply, coord_apply,
    ← AbstractSimplicialComplex.linearExtension_single_apply,
    AbstractSimplicialComplex.linearExtension_apply] at h
  have hv : (Vertex.val : Vertex (default : s.Retriangulation).complex → s.ι → ℝ) =
      (fun v : s.ι => (Pi.single v 1 : s.ι → ℝ)) ∘ e.symm :=
    funext fun v => by
      rw [Function.comp_apply]
      exact (congrArg Vertex.val (e.apply_symm_apply v)).symm.trans
        (defaultVerticesOrderIso_apply_val (e.symm v))
  rw [hv, ← Finsupp.linearCombination_mapDomain] at h
  rw [Pi.linearIndependent_single_one s.ι ℝ h, ← Finsupp.mapDomain_comp, Equiv.self_comp_symm,
    Finsupp.mapDomain_id]

/-- The inverse of `defaultVerticesOrderIso` carries the faces of the trivial retriangulation
onto those of `s`. -/
theorem map_defaultVerticesOrderIso_symm :
    (default : s.Retriangulation).toOrderedTriangulation.K.toPreAbstractSimplicialComplex.map
        defaultVerticesOrderIso.toEquiv.symm.toEmbedding = s.K.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.map_symm_of_map_eq _ map_defaultVerticesOrderIso

/-- The piecewise-linear homeomorphism given by `defaultVerticesOrderIso`, from `s` to the
trivial retriangulation, is the identity of `M`. -/
@[simp]
theorem coe_ofVertexEquiv_defaultVerticesOrderIso :
    ⇑(PLHomeomorph.ofVertexEquiv (t := (default : s.Retriangulation).toOrderedTriangulation)
      defaultVerticesOrderIso.toEquiv map_defaultVerticesOrderIso) = id :=
  funext fun x => (default : s.Retriangulation).toOrderedTriangulation.e.symm.injective <|
    Subtype.ext <| by
      rw [PLHomeomorph.e_symm_ofVertexEquiv_apply_val, id, coe_default_e_symm_apply,
        OrderIso.coe_toEquiv]

/-- The piecewise-linear homeomorphism given by the inverse of `defaultVerticesOrderIso`, from
the trivial retriangulation to `s`, is the identity of `M`. -/
@[simp]
theorem coe_ofVertexEquiv_defaultVerticesOrderIso_symm :
    ⇑(PLHomeomorph.ofVertexEquiv (s := (default : s.Retriangulation).toOrderedTriangulation)
      (t := s) defaultVerticesOrderIso.toEquiv.symm map_defaultVerticesOrderIso_symm) = id :=
  funext fun x => s.e.symm.injective <| Subtype.ext <| by
    rw [PLHomeomorph.e_symm_ofVertexEquiv_apply_val, id, coe_default_e_symm_apply,
      ← Finsupp.mapDomain_comp]
    simp

/-- The identity of `M` is piecewise linear from a retriangulation of `s` to `s`: in barycentric
coordinates it is the linear map sending each vertex of the retriangulation to its position in
the coordinate space of `s`. -/
theorem isPLMap_id (r : s.Retriangulation) : r.toOrderedTriangulation.IsPLMap s id := by
  rw [toOrderedTriangulation_eq_ofSpaceEq]
  exact s.isPLMap_id_ofSpaceEq r.finite_faces r.space_complex

/-- The identity of `M` is piecewise linear from `s` to a retriangulation of `s`. -/
theorem isPLMap_id_symm (r : s.Retriangulation) : s.IsPLMap r.toOrderedTriangulation id := by
  rw [toOrderedTriangulation_eq_ofSpaceEq]
  exact s.isPLMap_id_ofSpaceEq_symm r.finite_faces r.space_complex

/-- The identity of `M`, as a piecewise-linear homeomorphism from a retriangulation of `s` to
`s`: `OrderedTriangulation.PLHomeomorph.ofSpaceEq` for `r.complex`. -/
def toPLHomeomorph (r : s.Retriangulation) : PLHomeomorph r.toOrderedTriangulation s :=
  PLHomeomorph.ofSpaceEq s r.finite_faces r.space_complex

/-- A retriangulation gives the piecewise-linear homeomorphism `PLHomeomorph.ofSpaceEq` of its
complex. -/
theorem toPLHomeomorph_eq_ofSpaceEq (r : s.Retriangulation) :
    r.toPLHomeomorph = PLHomeomorph.ofSpaceEq s r.finite_faces r.space_complex :=
  (rfl)

@[simp]
theorem coe_toPLHomeomorph (r : s.Retriangulation) : ⇑r.toPLHomeomorph = id := by
  rw [toPLHomeomorph_eq_ofSpaceEq]
  exact PLHomeomorph.coe_ofSpaceEq s r.finite_faces r.space_complex

@[simp]
theorem coe_toPLHomeomorph_symm (r : s.Retriangulation) : ⇑r.toPLHomeomorph.symm = id :=
  PLHomeomorph.coe_symm_eq_id r.coe_toPLHomeomorph

/-- **Relative retriangulation.** Let `r` be a retriangulation of `s`, `A` a subcomplex of
`r.complex`, and `L` a finite subdivision of `A`. Then some retriangulation `r'` of `s`
subdivides `r.complex` and agrees with `L` on the underlying space of `A`: its simplices lying in
`|A|` are exactly those of `L`. -/
theorem exists_isSubdivision_restrict_eq (r : s.Retriangulation)
    {A L : Geometry.SimplicialComplex ℝ (s.ι → ℝ)} (hA : A ≤ r.complex) (hLA : L.IsSubdivision A)
    (hL : L.faces.Finite) :
    ∃ r' : s.Retriangulation, r'.complex.IsSubdivision r.complex ∧
      r'.complex.restrict A.space = L := by
  have := Fintype.ofFinite s.ι
  obtain ⟨N, hN, hNA, hNf⟩ := hLA.exists_finite_extension hA r.finite_faces hL
  exact ⟨ofIsSubdivision N hNf (hN.trans r.isSubdivision), hN, hNA⟩

open Geometry.SimplicialComplex in
/-- **Relative retriangulation along finitely many subcomplexes.** Let `r` be a retriangulation
of `s`, `A i` finitely many subcomplexes of `r.complex`, and `L i` finite subdivisions of them
that agree where they overlap: the simplices of `L i` whose closed simplices lie in `|A j|` are
simplices of `L j`. Then some retriangulation `r'` of `s` subdivides `r.complex`, and for each
`j` its simplices whose closed simplices lie in `|A j|` are those of `L j`.

The overlap condition and the conclusion are read on closed simplices
(`Geometry.SimplicialComplex.restrictConvexHull`), not on vertices: `|A j|` need not be convex,
and a simplex of `L i` with its vertices in `|A j|` need not lie in `|A j|`. -/
theorem exists_isSubdivision_forall_restrictConvexHull_eq (r : s.Retriangulation) {J : Type*}
    [Finite J] {A L : J → Geometry.SimplicialComplex ℝ (s.ι → ℝ)} (hA : ∀ j, A j ≤ r.complex)
    (hLA : ∀ j, (L j).IsSubdivision (A j)) (hL : ∀ j, (L j).faces.Finite)
    (hLL : ∀ i j, (L i).restrictConvexHull (A j).space ≤ L j) :
    ∃ r' : s.Retriangulation, r'.complex.IsSubdivision r.complex ∧
      ∀ j, r'.complex.restrictConvexHull (A j).space = L j := by
  -- Glue the subcomplexes, and glue their subdivisions, which meet properly by `hLL`.
  have hAA : ∀ i j, ∀ ⦃s t⦄, s ∈ (A i).faces → t ∈ (A j).faces → _ :=
    fun i j _ _ hs ht => r.complex.inter_subset_convexHull (hA i hs) (hA j ht)
  have hLL' : ∀ i j, ∀ ⦃s t⦄, s ∈ (L i).faces → t ∈ (L j).faces → _ := fun i j _ _ =>
    inter_convexHull_subset_convexHull_of_space_inter_subset
      ((hLA i).space_inter_subset_space_inf (hLA j) (hA i) (hA j) (hLL i j))
  obtain ⟨r', hr', hr'A⟩ := r.exists_isSubdivision_restrict_eq ((glue_le_iff hAA).2 hA)
    (isSubdivision_glue hAA hLL' hLA) (finite_faces_glue hLL' hL)
  refine ⟨r', hr', fun j => ?_⟩
  have := Fintype.ofFinite s.ι
  rw [← (hLA j).space_eq]
  exact restrictConvexHull_space_of_le ((le_glue hLL' j).trans (hr'A ▸ restrict_le))

/-- **Common refinement.** Two retriangulations of `s` have a common subdivision which is again
a retriangulation of `s`. -/
theorem exists_isSubdivision_isSubdivision (r₁ r₂ : s.Retriangulation) :
    ∃ r : s.Retriangulation, r.complex.IsSubdivision r₁.complex ∧
      r.complex.IsSubdivision r₂.complex := by
  obtain ⟨N, hN₁, hN₂, hNf⟩ := Geometry.SimplicialComplex.exists_finite_isSubdivision_isSubdivision
    r₁.finite_faces r₂.finite_faces (r₁.space_complex.trans r₂.space_complex.symm)
  exact ⟨ofIsSubdivision N hNf (hN₁.trans r₁.isSubdivision), hN₁, hN₂⟩

/-! ### The order of `r` carried by a simplexwise affine injection -/

section Map

variable (r : s.Retriangulation) {F : Type*} [AddCommGroup F] [Module ℝ F] {G : (s.ι → ℝ) → F}
  {hG : InjOn G r.complex.space}
  {haffG : ∀ σ ∈ r.complex.faces, ∃ g : (s.ι → ℝ) →ᵃ[ℝ] F, EqOn G g (convexHull ℝ (σ : Set _))}
  {N : Geometry.SimplicialComplex ℝ F}

/-- Let `G` be injective on the space of `r.complex` and affine on each of its closed simplices,
and let `N` be the image complex `r.complex.map G`. This is the order of the vertices of `r`,
carried to the vertices of `N` by `v ↦ G v` (`Geometry.SimplicialComplex.Vertex.equivMap`). It is
not an instance, since `Vertex N` may carry other orders. -/
@[implicit_reducible]
def mapVertexLinearOrder (hGN : r.complex.map G hG haffG = N) : LinearOrder (Vertex N) :=
  LinearOrder.lift'
    ((Vertex.equivMap r.complex hG haffG).trans (Equiv.cast (congrArg _ hGN))).symm
    (Equiv.injective _)

/-- The bijection `v ↦ G v` from the vertices of `r` onto those of the image complex
`N = r.complex.map G`, as an order isomorphism for the order of `r` and the order
`mapVertexLinearOrder` that it carries to `N`. -/
def mapVertexOrderIso (hGN : r.complex.map G hG haffG = N) :
    @OrderIso r.complex.Vertex (Vertex N) _ (r.mapVertexLinearOrder hGN).toLE :=
  letI := r.mapVertexLinearOrder hGN
  { toEquiv := (Vertex.equivMap r.complex hG haffG).trans (Equiv.cast (congrArg _ hGN))
    map_rel_iff' {v w} := by
      -- The order of `N` is lifted along the inverse of this bijection (`LinearOrder.lift'`).
      change Equiv.symm _ (Equiv.trans _ _ v) ≤ Equiv.symm _ (Equiv.trans _ _ w) ↔ v ≤ w
      simp only [Equiv.symm_apply_apply] }

/-- The bijection underlying `mapVertexOrderIso` is `Vertex.equivMap`, read in `Vertex N`
along `r.complex.map G = N`. -/
theorem mapVertexOrderIso_toEquiv (hGN : r.complex.map G hG haffG = N) :
    (r.mapVertexOrderIso hGN).toEquiv =
      (Vertex.equivMap r.complex hG haffG).trans (Equiv.cast (congrArg _ hGN)) :=
  (rfl)

/-- The order isomorphism `mapVertexOrderIso` sends a vertex `v` of `r` to `G v`. -/
@[simp]
theorem mapVertexOrderIso_apply_val (hGN : r.complex.map G hG haffG = N) (v : r.complex.Vertex) :
    (r.mapVertexOrderIso hGN v).val = G v.val := by
  let _ := r.mapVertexLinearOrder hGN
  rw [← OrderIso.coe_toEquiv, mapVertexOrderIso_toEquiv]
  subst hGN
  rw [Equiv.trans_apply, Equiv.cast_apply, cast_eq, Vertex.equivMap_apply_val]

/-- **The order of the vertices of `N`.** Two vertices `G v` and `G w` of the image complex
`N = r.complex.map G` compare, for `mapVertexLinearOrder`, as the vertices `v` and `w` of `r`. -/
theorem mapVertexLinearOrder_le_iff (hGN : r.complex.map G hG haffG = N)
    (v w : r.complex.Vertex) :
    (r.mapVertexLinearOrder hGN).le (r.mapVertexOrderIso hGN v) (r.mapVertexOrderIso hGN w) ↔
      v ≤ w :=
  letI := r.mapVertexLinearOrder hGN
  (r.mapVertexOrderIso hGN).le_iff_le

end Map

end Retriangulation

end OrderedTriangulation

end SymplecticGeometry

end
