/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoVertex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Enum
import SymplecticGeometry.Data.Finset.Preimage
import SymplecticGeometry.Geometry.Convex.ConvexSpace.Topology
import SymplecticGeometry.Topology.PL.Triangulation.StdSimplex

/-!
# Faces of the standard simplex

The face of the standard simplex `PLCell.stdSimplex ι` on a nonempty finite linearly ordered type
`ι` at a nonempty set `V` of vertices is isomorphic to the standard simplex on `V`
(`SymplecticGeometry.PLCell.stdSimplexFaceIso`). A point whose weights are supported in `V` goes
to the point with the same weights on `V`: on points the isomorphism is the inverse of
`Convexity.StdSimplex.mapHomeomorphOfInjective` along the inclusion of `V`, that is, Tau Ceti's
`Convexity.StdSimplex.comap`. Its inverse, Mathlib's `Convexity.StdSimplex.map` along the
inclusion, is the realization of a map of vertices, hence piecewise linear
(`OrderedTriangulation.Realizes.isPLMap`). Its map of indices sends a nonempty set `W ⊆ V` to
its preimage under the inclusion. These identifications are compatible with the top stratum
(`SymplecticGeometry.PLCell.stdSimplexFaceIso_top_comp_stdSimplexCongr`) and with faces of faces
(`SymplecticGeometry.PLCell.stdSimplexFaceIso_face_comp_stdSimplexFaceIso`), up to the
isomorphisms `SymplecticGeometry.PLCell.stdSimplexCongr` along the evident equivalences of vertex
types. The isomorphism `stdSimplexCongr e` is the isomorphism `PLCell.Iso.ofVertexEquiv` given
by the equivalence of vertices `e` (`SymplecticGeometry.PLCell.stdSimplexCongr_eq_ofVertexEquiv`).

For the standard `n`-simplex `PLCell.simplex n`, in any universe, the face at `V` is then
isomorphic to the standard simplex of dimension `V.card - 1` in the same universe
(`SymplecticGeometry.PLCell.simplexFaceIso`): this is `stdSimplexFaceIso V` followed by the
increasing identification `SymplecticGeometry.PLCell.stdSimplexIsoSimplex` of the standard simplex
on `V` (`SymplecticGeometry.PLCell.simplexFaceIso_def`). The increasing enumeration
`SymplecticGeometry.PLCell.simplexEnum V` of `V` is `SymplecticGeometry.PLCell.stdSimplexEnum`
of `V` followed by the inclusion of `V`. So a point whose weights are supported in `V`
goes to the point with the same weights, listed in the order of `V`, and a nonempty set `W ⊆ V`
goes to its preimage under the enumeration.

These identifications are strictly transitive: at the top stratum, `simplexFaceIso` is
`PLCell.faceTopIso` (`SymplecticGeometry.PLCell.simplexFaceIso_top_comp_eqToHom`), and the face
of `simplexFaceIso n V` at `W`, followed by `simplexFaceIso` of the image of `W`, is
`PLCell.faceFaceIso` followed by `simplexFaceIso n W`
(`SymplecticGeometry.PLCell.simplexFaceIso_face_comp_simplexFaceIso`), both up to the
isomorphisms `CategoryTheory.eqToHom` of the groupoid of cells along equalities of dimensions.
The isomorphism `SymplecticGeometry.PLCell.simplexFaceFaceIso V W` reads the face at `W` of the
simplex as a face of the standard simplex of the face at `V`; it sends each point to its image
under `simplexFaceIso n V`. Both transitivity statements follow from the formula for the weights
and the uniqueness of increasing enumerations
(`SymplecticGeometry.PLCell.stdSimplexEnum_unique`, read on `V` as
`SymplecticGeometry.PLCell.simplexEnum_unique`). In the same way, the face at `V` of
`stdSimplexIsoSimplex h`, followed by `simplexFaceIso` at the image of `V`, is
`stdSimplexFaceIso V` followed by the increasing identification for `V`
(`SymplecticGeometry.PLCell.stdSimplexIsoSimplex_face_comp_simplexFaceIso`).
This is what makes the standard simplices with their faces an MF-set [Pardon2016, §8.7].

For `i : Fin (n + 2)`, the codimension-one face of `PLCell.simplex (n + 1)` opposite to the
vertex `i` is the stratum `SymplecticGeometry.PLCell.simplexFacet i`, the face
`stdSimplexFacet ⟨i⟩` of the standard simplex on `ULift (Fin (n + 2))`
(`SymplecticGeometry.PLCell.simplexFacet_def`), of vertex set `Finset.univ.erase ⟨i⟩` and of
dimension `n`. The increasing enumeration of its vertices is
`Fin.succAbove i`, up to a cast (`SymplecticGeometry.PLCell.simplexEnum_simplexFacet`).
These faces are distinct for distinct `i` (`SymplecticGeometry.PLCell.simplexFacet_injective`),
and every stratum of codimension one is one of them
(`SymplecticGeometry.PLCell.exists_simplexFacet_eq`), so that a sum over these strata is a sum
over the vertices (`SymplecticGeometry.PLCell.finsum_codimOne_simplex`).

## Main definitions

* `SymplecticGeometry.PLCell.stdSimplexFaceIso`: the face of the standard simplex on `ι` at `V`
  is the standard simplex on `V`.
* `SymplecticGeometry.PLCell.stdSimplexFaceVertexIso`: the order isomorphism of vertices that
  realizes `stdSimplexFaceIso` (`SymplecticGeometry.PLCell.realizes_stdSimplexFaceIso`).
* `SymplecticGeometry.PLCell.simplexEnum`: the increasing enumeration of a nonempty set of
  vertices of the standard simplex.
* `SymplecticGeometry.PLCell.simplexFaceIso`: the face of the standard simplex at `V` is the
  standard simplex of dimension `V.card - 1`.
* `SymplecticGeometry.PLCell.simplexFaceVertexIso`: the order isomorphism of vertices that
  realizes `simplexFaceIso` (`SymplecticGeometry.PLCell.realizes_simplexFaceIso`).
* `SymplecticGeometry.PLCell.simplexFacet i`: the codimension-one face of the standard
  `(n + 1)`-simplex opposite to the vertex `i`.

## Main results

* `SymplecticGeometry.PLCell.weights_stdSimplexFaceIso_apply`,
  `SymplecticGeometry.PLCell.coe_inv_stdSimplexFaceIso_apply`,
  `SymplecticGeometry.PLCell.coe_stdSimplexFaceIso_idxIso_apply`: the maps of points and of
  indices of `stdSimplexFaceIso`.
* `SymplecticGeometry.PLCell.stdSimplexFaceIso_top_comp_stdSimplexCongr`,
  `SymplecticGeometry.PLCell.stdSimplexFaceIso_face_comp_stdSimplexFaceIso`: the compatibility of
  `stdSimplexFaceIso` with the top stratum and with faces of faces.
* The instances `ContractibleSpace` and `LocallyPathConnectedSpace` on the faces of the standard
  simplex on `ι`, transported along `stdSimplexFaceIso`, and on the faces of the standard
  `n`-simplex.
* `SymplecticGeometry.PLCell.weights_simplexFaceIso_apply`,
  `SymplecticGeometry.PLCell.coe_inv_simplexFaceIso_apply`,
  `SymplecticGeometry.PLCell.coe_simplexFaceIso_idxIso_apply`: the maps of points and of indices
  of `simplexFaceIso`.
* `SymplecticGeometry.PLCell.simplexFaceIso_top_comp_eqToHom`: at the top stratum, the
  identification is `faceTopIso`.
* `SymplecticGeometry.PLCell.simplexFaceIso_face_comp_simplexFaceIso`: the identifications are
  compatible with faces of faces.
* `SymplecticGeometry.PLCell.stdSimplexIsoSimplex_face_comp_simplexFaceIso`: the increasing
  identifications of standard simplices are compatible with faces.
* `SymplecticGeometry.PLCell.simplex_dim_simplexFacet`,
  `SymplecticGeometry.PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one`: the face opposite to a
  vertex has dimension `n`, and so codimension one.
* `SymplecticGeometry.PLCell.simplex_dim_top_eq_add_one_iff`: the strata of codimension one are
  exactly the faces opposite to the vertices.
* `SymplecticGeometry.PLCell.simplexEnum_simplexFacet`: the increasing enumeration of the face
  opposite to `i` is `Fin.succAbove i`.
* `SymplecticGeometry.PLCell.coe_inv_simplexFaceIso_simplexFacet_eqToHom_apply`: read on the
  standard `n`-simplex, the inclusion of the face opposite to `i` is the push-forward of the
  weights along `Fin.succAbove i`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace PLCell

universe u

/-- The isomorphism `eqToHom` between standard simplices of equal dimensions keeps the weights,
read through the cast of vertices. -/
theorem weights_eqToHom_simplex_apply {m k : ℕ} (h : m = k) (x : simplex.{u} m)
    (i : ULift.{u} (Fin (k + 1))) :
    Convexity.StdSimplex.weights (eqToHom (congrArg simplex.{u} h) x) i =
      Convexity.StdSimplex.weights (x : Convexity.StdSimplex ℝ (ULift.{u} (Fin (m + 1))))
        ⟨Fin.cast (by rw [h]) i.down⟩ := by
  subst h
  rw [eqToHom_refl, id_apply, Fin.cast_eq_self]

/-- The barycentric coordinates of a point of the standard `m`-simplex, for its triangulation,
are its weights. -/
@[simp]
theorem coe_simplex_triangulation_e_symm_apply {m : ℕ} (y : simplex.{u} m) :
    ((simplex.{u} m).triangulation.e.symm y).val = Convexity.StdSimplex.weights y :=
  OrderedTriangulation.coe_stdSimplex_e_symm_apply y

/-- The isomorphism `eqToHom` between standard simplices of equal dimensions, followed by a
push-forward of the weights along `f`, is the push-forward along `f` read through the cast of
vertices. -/
theorem map_eqToHom_simplex_apply {α : Type*} {m k : ℕ} (h : m = k) (x : simplex.{u} m)
    (f : ULift.{u} (Fin (k + 1)) → α) :
    Convexity.StdSimplex.map (R := ℝ) f (eqToHom (congrArg simplex.{u} h) x) =
      Convexity.StdSimplex.map (fun j => f ⟨Fin.cast (congrArg (· + 1) h) j.down⟩)
        (x : Convexity.StdSimplex ℝ (ULift.{u} (Fin (m + 1)))) := by
  subst h
  rw [eqToHom_refl, id_apply]
  -- The cast along `rfl` is the identity, and `ULift` has structure eta.
  rfl

/-! ### Faces of the standard simplex on a finite linearly ordered type -/

section StdSimplex

variable {ι : Type u} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- A stratum of the standard simplex is indexed by a nonempty set of vertices, so the standard
simplex on that set is defined. -/
instance instNonemptyCoeSortIdx (V : (stdSimplex ι).Idx) : Nonempty V.val :=
  V.property.coe_sort

/-- The points of the face of the standard simplex at `V` are those whose weights are supported
in the range of the inclusion of `V`. -/
private theorem stdSimplex_stratum_le_iff_subset_range {V : (stdSimplex ι).Idx}
    {x : stdSimplex ι} :
    (stdSimplex ι).stratum x ≤ V ↔ ↑(Convexity.StdSimplex.weights x).support ⊆
      Set.range (Subtype.val : V.val → ι) := by
  rw [stdSimplex_stratum_le_iff, Subtype.range_coe_subtype, Finset.setOfPred_mem, Finset.coe_subset]

/-- The face of the standard simplex at `V` is homeomorphic to the standard simplex on `V`, by
reading the weights along the inclusion of `V`. -/
private def stdSimplexFaceHomeomorph (V : (stdSimplex ι).Idx) :
    (stdSimplex ι).face V ≃ₜ stdSimplex V.val :=
  ((Homeomorph.refl (stdSimplex ι)).subtype fun _ =>
    stdSimplex_stratum_le_iff_subset_range).trans
    (Convexity.StdSimplex.mapHomeomorphOfInjective Subtype.val_injective).symm

private theorem stdSimplexFaceHomeomorph_apply (V : (stdSimplex ι).Idx)
    (x : (stdSimplex ι).face V) :
    stdSimplexFaceHomeomorph V x =
      (Convexity.StdSimplex.mapHomeomorphOfInjective Subtype.val_injective).symm
        ⟨x.val, stdSimplex_stratum_le_iff_subset_range.mp x.property⟩ :=
  (rfl)

private theorem coe_stdSimplexFaceHomeomorph_symm_apply (V : (stdSimplex ι).Idx)
    (y : stdSimplex V.val) :
    ((stdSimplexFaceHomeomorph V).symm y).val =
      Convexity.StdSimplex.map (Subtype.val : V.val → ι) y := by
  set e := Convexity.StdSimplex.mapHomeomorphOfInjective (R := ℝ)
    (Subtype.val_injective (p := (· ∈ V.val)))
  -- Apply `e` to `stdSimplexFaceHomeomorph V ((stdSimplexFaceHomeomorph V).symm y) = y`.
  have h : (e (stdSimplexFaceHomeomorph V ((stdSimplexFaceHomeomorph V).symm y)) :
      Convexity.StdSimplex ℝ ι) = e y := by
    rw [Homeomorph.apply_symm_apply]
  rwa [stdSimplexFaceHomeomorph_apply, Homeomorph.apply_symm_apply,
    Convexity.StdSimplex.coe_mapHomeomorphOfInjective_apply] at h

/-- The map of indices of `stdSimplexFaceIso`, read backwards: a nonempty subset of `V` goes to
its image under the inclusion of `V`. -/
private def stdSimplexFaceIdxIso (V : (stdSimplex ι).Idx) :
    (stdSimplex V.val).Idx ≃o ((stdSimplex ι).face V).Idx where
  toFun U := ⟨⟨U.val.map (Function.Embedding.subtype _), U.property.map⟩, fun _ hj => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
      exact i.property⟩
  invFun W := ⟨W.val.val.preimage Subtype.val Subtype.val_injective.injOn, by
      obtain ⟨j, hj⟩ := W.val.property
      exact ⟨⟨j, W.property hj⟩, Finset.mem_preimage.mpr hj⟩⟩
  left_inv U := Subtype.ext (Finset.preimage_map _ _)
  right_inv W := Subtype.ext (Subtype.ext (Finset.map_preimage_of_subset_range fun j hj =>
    ⟨⟨j, W.property hj⟩, rfl⟩))
  map_rel_iff' := Finset.map_subset_map

private theorem coe_coe_stdSimplexFaceIdxIso_apply (V : (stdSimplex ι).Idx)
    (U : (stdSimplex V.val).Idx) :
    (stdSimplexFaceIdxIso V U).val.val = U.val.map (Function.Embedding.subtype _) :=
  (rfl)

/-- **The face of the standard simplex on `ι` at a nonempty set `V` of vertices is the standard
simplex on `V`.** A point whose weights are supported in `V` goes to the point with the same
weights on `V`; a nonempty set `W ⊆ V` of vertices goes to its preimage under the inclusion of
`V`. -/
def stdSimplexFaceIso (V : (stdSimplex ι).Idx) : (stdSimplex ι).face V ⟶ stdSimplex V.val where
  toPLHomeomorph :=
    { toHomeomorph := stdSimplexFaceHomeomorph V
      isPLMap := by
        refine OrderedTriangulation.IsPLMap.symm (f := (stdSimplexFaceHomeomorph V).symm) ?_
        -- The inverse pushes the weights forward along the inclusion of `V`.
        refine OrderedTriangulation.Realizes.isPLMap (g := fun i :
            (stdSimplex V.val).triangulation.ι => (⟨i.val,
              PreAbstractSimplicialComplex.mem_vertices_simplex_iff.2 i.property⟩ :
            ((stdSimplex ι).face V).triangulation.ι))
          (OrderedTriangulation.Realizes.of_comp ((stdSimplex ι).faceVertexEmb V).injective
            realizes_faceVertexEmb ?_)
        -- Read in `stdSimplex ι`, the composite pushes the weights forward along the inclusion of
        -- `V`. `realizes_stdSimplex_map` is stated for `OrderedTriangulation.stdSimplex`, the
        -- triangulation of `stdSimplex` by definition (`stdSimplex_triangulation`).
        have h : (stdSimplex V.val).triangulation.Realizes (stdSimplex ι).triangulation
            Subtype.val (Convexity.StdSimplex.map (R := ℝ) Subtype.val) :=
          OrderedTriangulation.realizes_stdSimplex_map _
        convert h using 1
        · exact funext fun _ => faceVertexEmb_apply _
        · exact funext (coe_stdSimplexFaceHomeomorph_symm_apply V) }
  idxIso := (stdSimplexFaceIdxIso V).symm
  stratum_apply' x := by
    rw [OrderIso.eq_symm_apply]
    refine Subtype.ext (Subtype.ext ?_)
    -- Pushed forward along the inclusion of `V`, the image of `x` is `x` again; pushing
    -- forward along an embedding maps the support of the weights.
    have hx : Convexity.StdSimplex.map Subtype.val (stdSimplexFaceHomeomorph V x) = x.val := by
      rw [← coe_stdSimplexFaceHomeomorph_symm_apply, Homeomorph.symm_apply_apply]
    rw [coe_coe_stdSimplexFaceIdxIso_apply, face_stratum, stdSimplex_stratum, stdSimplex_stratum,
      ← Finsupp.support_mapDomain_embedding, ← Convexity.StdSimplex.weights_map (R := ℝ)]
    exact congrArg (fun z => (Convexity.StdSimplex.weights z).support) hx

private theorem coe_stdSimplexFaceIso (V : (stdSimplex ι).Idx) :
    ⇑(stdSimplexFaceIso V) = stdSimplexFaceHomeomorph V :=
  (rfl)

/-- The faces of the standard simplex are contractible, being homeomorphic to standard
simplices. -/
instance (V : (stdSimplex ι).Idx) : ContractibleSpace ((stdSimplex ι).face V) :=
  (stdSimplexFaceHomeomorph V).contractibleSpace

/-- The faces of the standard simplex are locally path-connected, being homeomorphic to standard
simplices. -/
instance (V : (stdSimplex ι).Idx) : LocallyPathConnectedSpace ((stdSimplex ι).face V) :=
  (stdSimplexFaceHomeomorph V).symm.locallyPathConnectedSpace

/-- The isomorphism from the face of the standard simplex at `V` to the standard simplex on `V`
keeps the weights of a point. -/
@[simp]
theorem weights_stdSimplexFaceIso_apply (V : (stdSimplex ι).Idx) (x : (stdSimplex ι).face V)
    (i : V.val) :
    Convexity.StdSimplex.weights (stdSimplexFaceIso V x) i =
      Convexity.StdSimplex.weights (x.val : Convexity.StdSimplex ℝ ι) i := by
  rw [coe_stdSimplexFaceIso, stdSimplexFaceHomeomorph_apply,
    Convexity.StdSimplex.weights_mapHomeomorphOfInjective_symm_apply]

/-- The inverse of the isomorphism from the face of the standard simplex at `V` to the standard
simplex on `V` pushes the weights forward along the inclusion of `V`. -/
@[simp]
theorem coe_inv_stdSimplexFaceIso_apply (V : (stdSimplex ι).Idx) (y : stdSimplex V.val) :
    (inv (stdSimplexFaceIso V) y).val = Convexity.StdSimplex.map (Subtype.val : V.val → ι) y := by
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (stdSimplexFaceIso V)).2 y
  rw [IsIso.hom_inv_id_apply, coe_stdSimplexFaceIso, ← coe_stdSimplexFaceHomeomorph_symm_apply,
    Homeomorph.symm_apply_apply]

/-- The isomorphism from the face of the standard simplex at `V` to the standard simplex on `V`
sends a nonempty set `W ⊆ V` of vertices to its preimage under the inclusion of `V`. -/
@[simp]
theorem coe_stdSimplexFaceIso_idxIso_apply (V : (stdSimplex ι).Idx)
    (W : ((stdSimplex ι).face V).Idx) :
    ((stdSimplexFaceIso V).idxIso W).val =
      W.val.val.preimage Subtype.val Subtype.val_injective.injOn :=
  (rfl)

/-- The inverse of the map of indices of `stdSimplexFaceIso V` sends a nonempty subset of `V` to
its image under the inclusion of `V`. -/
@[simp]
theorem coe_coe_stdSimplexFaceIso_idxIso_symm_apply (V : (stdSimplex ι).Idx)
    (U : (stdSimplex V.val).Idx) :
    ((stdSimplexFaceIso V).idxIso.symm U).val.val = U.val.map (Function.Embedding.subtype _) :=
  (rfl)

/-- The vertices of the face of the standard simplex at `V` are, in order, the vertices in `V`:
this is the map of vertices of `stdSimplexFaceIso V` (`realizes_stdSimplexFaceIso`). -/
def stdSimplexFaceVertexIso (V : (stdSimplex ι).Idx) :
    ((stdSimplex ι).face V).triangulation.ι ≃o V.val :=
  Set.orderIsoOfEq _ _ (by rw [stdSimplex_subcomplex,
    PreAbstractSimplicialComplex.vertices_simplex])

/-- The vertex of `V` of a vertex `j` of the face at `V` is `j`, read in the vertices of the
standard simplex. -/
@[simp]
theorem coe_stdSimplexFaceVertexIso_apply (V : (stdSimplex ι).Idx)
    (j : ((stdSimplex ι).face V).triangulation.ι) :
    (stdSimplexFaceVertexIso V j : ι) = (stdSimplex ι).faceVertexEmb V j :=
  (faceVertexEmb_apply _).symm

/-- The inclusion of the vertices of the face of the standard simplex at `V` into those of the
standard simplex is `stdSimplexFaceVertexIso V` followed by the inclusion of `V`. -/
theorem toEmbedding_stdSimplexFaceVertexIso_trans_subtype (V : (stdSimplex ι).Idx) :
    (stdSimplexFaceVertexIso V).toEquiv.toEmbedding.trans (Function.Embedding.subtype (· ∈ V.val)) =
      (stdSimplex ι).faceVertexEmb V :=
  Function.Embedding.ext (coe_stdSimplexFaceVertexIso_apply V)

/-- The isomorphism `stdSimplexFaceIso V` from the face of the standard simplex at `V` to the
standard simplex on `V` is realized by `stdSimplexFaceVertexIso V`, the inclusion of the vertices
of the face into `V`. -/
theorem realizes_stdSimplexFaceIso (V : (stdSimplex ι).Idx) :
    ((stdSimplex ι).face V).triangulation.Realizes (stdSimplex V.val).triangulation
      (stdSimplexFaceVertexIso V).toEquiv.toEmbedding (stdSimplexFaceIso V) := by
  -- `realizes_stdSimplex_map` is stated for `OrderedTriangulation.stdSimplex`, the triangulation
  -- of `stdSimplex` by definition (`stdSimplex_triangulation`).
  have hmap : (stdSimplex V.val).triangulation.Realizes (stdSimplex ι).triangulation Subtype.val
      (Convexity.StdSimplex.map (R := ℝ) Subtype.val) :=
    OrderedTriangulation.realizes_stdSimplex_map _
  refine OrderedTriangulation.Realizes.of_comp (u := (stdSimplex ι).triangulation)
    (g' := (Subtype.val : V.val → ι)) (Subtype.val_injective (p := (· ∈ V.val)))
    (f' := Convexity.StdSimplex.map (R := ℝ) Subtype.val)
    hmap ?_
  -- Pushed forward along the inclusion of `V`, the image of a point `x` of the face is `x`.
  have h : Convexity.StdSimplex.map (R := ℝ) (Subtype.val : V.val → ι) ∘ stdSimplexFaceIso V =
      Subtype.val := funext fun x => by
    rw [Function.comp_apply, ← coe_inv_stdSimplexFaceIso_apply, IsIso.hom_inv_id_apply]
  have hv : Subtype.val ∘ (stdSimplexFaceVertexIso V).toEquiv.toEmbedding =
      (stdSimplex ι).faceVertexEmb V :=
    congrArg DFunLike.coe (toEmbedding_stdSimplexFaceVertexIso_trans_subtype V)
  rw [h, hv]
  exact realizes_faceVertexEmb

/-- The isomorphism of standard simplices along an equivalence `e : ι ≃ κ` of vertex types is
the isomorphism `Iso.ofVertexEquiv e h hg`, for every order isomorphism of strata `h` with the
compatibility `hg`; for instance `h` may be the order isomorphism of strata of
`stdSimplexCongr e`, which takes images under `e`. -/
theorem stdSimplexCongr_eq_ofVertexEquiv {κ : Type u} [LinearOrder κ] [Fintype κ] [Nonempty κ]
    (e : ι ≃ κ) (h : (stdSimplex ι).Idx ≃o (stdSimplex κ).Idx)
    (hg : ∀ s σ, σ.map e.toEmbedding ∈ (stdSimplex κ).subcomplex (h s) ↔
      σ ∈ (stdSimplex ι).subcomplex s) :
    stdSimplexCongr e = Iso.ofVertexEquiv e h hg :=
  Iso.eq_ofVertexEquiv e h hg _ (realizes_stdSimplexCongr e)

/-- At the top stratum, the isomorphism from the face of the standard simplex on `ι` to the
standard simplex on the set of all vertices, followed by the isomorphism along the equivalence of
that set with `ι`, is the isomorphism `faceTopIso` from the face at the top stratum to the
cell. -/
theorem stdSimplexFaceIso_top_comp_stdSimplexCongr :
    stdSimplexFaceIso (⊤ : (stdSimplex ι).Idx) ≫
        stdSimplexCongr (Equiv.subtypeUnivEquiv Finset.mem_univ) =
      (stdSimplex ι).faceTopIso := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [comp_apply, weights_stdSimplexCongr_apply, weights_stdSimplexFaceIso_apply, coe_faceTopIso]
  -- The inverse of `Equiv.subtypeUnivEquiv` sends `i` to `⟨i, _⟩` by definition.
  rfl

/-- The identifications of the faces of the standard simplex on `ι` with standard simplices are
compatible with faces of faces: for `W ⊆ V`, the face at `W` of the isomorphism
`stdSimplexFaceIso V`, followed by `stdSimplexFaceIso` at the preimage of `W` under the inclusion
of `V` and the isomorphism along the equivalence of that preimage with `W`, is the isomorphism
`faceFaceIso` of a face of a face with a face, followed by `stdSimplexFaceIso W`. -/
theorem stdSimplexFaceIso_face_comp_stdSimplexFaceIso (V : (stdSimplex ι).Idx)
    (W : ((stdSimplex ι).face V).Idx) :
    (stdSimplexFaceIso V).face W ≫ stdSimplexFaceIso ((stdSimplexFaceIso V).idxIso W) ≫
        stdSimplexCongr ((Equiv.subtypeEquivRight (q := fun j : V.val => j.val ∈ W.val.val)
          fun j => (Iff.of_eq (congrArg (j ∈ ·) (coe_stdSimplexFaceIso_idxIso_apply V W))).trans
            Finset.mem_preimage).trans
          (Equiv.subtypeSubtypeEquivSubtype fun hj => W.property hj)) =
      (stdSimplex ι).faceFaceIso V W ≫ stdSimplexFaceIso W.val := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [comp_apply, comp_apply, weights_stdSimplexCongr_apply, weights_stdSimplexFaceIso_apply,
    Iso.face_apply_coe, weights_stdSimplexFaceIso_apply, comp_apply,
    weights_stdSimplexFaceIso_apply, faceFaceIso_apply_coe]
  -- The inverse of the equivalence sends `i` to `⟨⟨i, _⟩, _⟩` by definition.
  rfl

/- `simp` computes the vertices of the image of a face under the order isomorphism of faces
that an equivalence of vertices realizing `stdSimplexFaceIso V` gives
(`Iso.faceOrderIso_apply_val`): `stdSimplex_triangulation` is not a `simp` lemma, since
rewriting the triangulation of a standard simplex would keep the general lemmas on
`X.triangulation` from applying. -/

example (V : (stdSimplex ι).Idx)
    (e : ((stdSimplex ι).face V).triangulation.ι ≃ (stdSimplex V.val).triangulation.ι)
    (he : ((stdSimplex ι).face V).triangulation.Realizes (stdSimplex V.val).triangulation e
      (stdSimplexFaceIso V))
    (σ : TauCeti.SetLike.Face ((stdSimplex ι).face V).triangulation.K) :
    (Iso.faceOrderIso (stdSimplexFaceIso V) e he σ).val = σ.val.map e.toEmbedding := by
  simp

/-- A nonempty set `V` of vertices of the standard simplex on `ι`, seen as a finite type, has
`V.card - 1 + 1` elements, the number of vertices of the standard simplex of dimension
`V.card - 1`. -/
theorem stdSimplex_idx_card_eq (V : (stdSimplex ι).Idx) :
    Fintype.card V.val = V.val.card - 1 + 1 := by
  rw [Fintype.card_coe, Nat.sub_one_add_one V.property.card_ne_zero]

end StdSimplex

variable {n : ℕ}

/-- The cardinality of a nonempty set of vertices of the standard simplex, as the number of
vertices of a standard simplex. -/
theorem simplex_idx_card_eq (V : (simplex.{u} n).Idx) : V.val.card = V.val.card - 1 + 1 :=
  (Nat.sub_one_add_one V.property.card_ne_zero).symm

/-- The **increasing enumeration** of a nonempty set `V` of vertices of the standard `n`-simplex
by the vertices of the standard simplex of dimension `V.card - 1`: the increasing enumeration
`stdSimplexEnum` of `V`, seen as a type, followed by the inclusion of `V`. -/
def simplexEnum (V : (simplex.{u} n).Idx) :
    ULift.{u} (Fin (V.val.card - 1 + 1)) ↪o ULift.{u} (Fin (n + 1)) :=
  (stdSimplexEnum (stdSimplex_idx_card_eq V)).toOrderEmbedding.trans (OrderEmbedding.subtype _)

/-- The increasing enumeration of `V` is `stdSimplexEnum` of `V`, seen as a type, followed by
the inclusion of `V`. -/
theorem coe_stdSimplexEnum_eq_simplexEnum (V : (simplex.{u} n).Idx)
    (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    (stdSimplexEnum (stdSimplex_idx_card_eq V) i : ULift.{u} (Fin (n + 1))) = simplexEnum V i :=
  (rfl)

/-- The increasing enumeration of `V` is Mathlib's `Finset.orderEmbOfFin`, read through
`ULift`. -/
theorem simplexEnum_apply (V : (simplex.{u} n).Idx) (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    simplexEnum V i = V.val.orderEmbOfFin (simplex_idx_card_eq V) i.down := by
  rw [← coe_stdSimplexEnum_eq_simplexEnum, coe_stdSimplexEnum_apply]

/-- The increasing enumeration of `V` takes its values in `V`. -/
@[simp]
theorem simplexEnum_mem (V : (simplex.{u} n).Idx) (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    simplexEnum V i ∈ V.val := by
  rw [← coe_stdSimplexEnum_eq_simplexEnum]
  exact Subtype.property _

/-- The values of the increasing enumeration of `V` are the vertices of `V`. -/
@[simp]
theorem range_simplexEnum (V : (simplex.{u} n).Idx) :
    Set.range (simplexEnum V) = ↑V.val := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (simplexEnum_mem V)) fun j hj => ?_
  obtain ⟨i, hi⟩ := (stdSimplexEnum (stdSimplex_idx_card_eq V)).surjective ⟨j, hj⟩
  exact ⟨i, by rw [← coe_stdSimplexEnum_eq_simplexEnum, hi]⟩

/-- A strictly increasing map from the vertices of the standard simplex of dimension
`V.card - 1` to those of `V` is the increasing enumeration of `V`. -/
theorem simplexEnum_unique (V : (simplex.{u} n).Idx)
    {f : ULift.{u} (Fin (V.val.card - 1 + 1)) → ULift.{u} (Fin (n + 1))}
    (hfs : ∀ i, f i ∈ V.val) (hmono : StrictMono f) : f = simplexEnum V := by
  have h := stdSimplexEnum_unique (stdSimplex_idx_card_eq V) (f := fun i => ⟨f i, hfs i⟩)
    fun _ _ hij => hmono hij
  funext i
  rw [← coe_stdSimplexEnum_eq_simplexEnum, ← h]

/-- **The face of the standard simplex at a nonempty set `V` of vertices is the standard simplex
of dimension `V.card - 1`.** A point whose weights are supported in `V` goes to the point with
the same weights, listed in the increasing order of `V` (`simplexEnum V`); a nonempty set
`W ⊆ V` of vertices goes to its preimage under this enumeration. It is `stdSimplexFaceIso V`
followed by the increasing identification `stdSimplexIsoSimplex` of the standard simplex on `V`
with the standard simplex of dimension `V.card - 1` (`simplexFaceIso_def`). -/
def simplexFaceIso (n : ℕ) (V : (simplex.{u} n).Idx) :
    (simplex.{u} n).face V ⟶ simplex.{u} (V.val.card - 1) :=
  stdSimplexFaceIso V ≫ stdSimplexIsoSimplex (stdSimplex_idx_card_eq V)

/-- The isomorphism from the face of the standard simplex at `V` to a standard simplex is
`stdSimplexFaceIso V`, followed by the increasing identification of the standard simplex on `V`
with the standard simplex of dimension `V.card - 1`. -/
theorem simplexFaceIso_def (n : ℕ) (V : (simplex.{u} n).Idx) :
    simplexFaceIso n V = stdSimplexFaceIso V ≫ stdSimplexIsoSimplex (stdSimplex_idx_card_eq V) :=
  (rfl)

/-- The faces of the standard `n`-simplex are contractible, being homeomorphic to standard
simplices. -/
instance (V : (simplex.{u} n).Idx) : ContractibleSpace ((simplex.{u} n).face V) :=
  inferInstanceAs (ContractibleSpace ((stdSimplex (ULift.{u} (Fin (n + 1)))).face V))

/-- The faces of the standard `n`-simplex are locally path-connected, being homeomorphic to
standard simplices. -/
instance (V : (simplex.{u} n).Idx) : LocallyPathConnectedSpace ((simplex.{u} n).face V) :=
  inferInstanceAs (LocallyPathConnectedSpace ((stdSimplex (ULift.{u} (Fin (n + 1)))).face V))

/-- The isomorphism from the face of the standard simplex at `V` to a standard simplex keeps the
weights of a point, listed in the order of `V`. -/
@[simp]
theorem weights_simplexFaceIso_apply (V : (simplex.{u} n).Idx) (x : (simplex.{u} n).face V)
    (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    Convexity.StdSimplex.weights (simplexFaceIso n V x) i =
      Convexity.StdSimplex.weights x.val (simplexEnum V i) := by
  rw [simplexFaceIso_def, comp_apply, weights_stdSimplexIsoSimplex_apply,
    weights_stdSimplexFaceIso_apply, coe_stdSimplexEnum_eq_simplexEnum]

/-- The inverse of the isomorphism from the face of the standard simplex at `V` to a standard
simplex pushes the weights forward along the increasing enumeration of `V`. -/
@[simp]
theorem coe_inv_simplexFaceIso_apply (V : (simplex.{u} n).Idx)
    (y : simplex.{u} (V.val.card - 1)) :
    (inv (simplexFaceIso n V) y).val =
      Convexity.StdSimplex.map (simplexEnum V) y := by
  rw [simplexFaceIso_def, IsIso.inv_comp, comp_apply, coe_inv_stdSimplexFaceIso_apply,
    coe_inv_stdSimplexIsoSimplex_apply, Convexity.StdSimplex.map_map]
  exact congrArg (Convexity.StdSimplex.map · y) (funext (coe_stdSimplexEnum_eq_simplexEnum V))

/-- The isomorphism from the face of the standard simplex at `V` to a standard simplex sends a
nonempty set `W ⊆ V` of vertices to its preimage under the increasing enumeration of `V`. -/
@[simp]
theorem coe_simplexFaceIso_idxIso_apply (V : (simplex.{u} n).Idx)
    (W : ((simplex.{u} n).face V).Idx) :
    ((simplexFaceIso n V).idxIso W).val =
      W.val.val.preimage (simplexEnum V)
        (simplexEnum V).injective.injOn := by
  ext i
  rw [simplexFaceIso_def, comp_idxIso, OrderIso.trans_apply, coe_stdSimplexIsoSimplex_idxIso_apply,
    coe_stdSimplexFaceIso_idxIso_apply, Finset.mem_map_equiv, Finset.mem_preimage,
    Finset.mem_preimage, OrderIso.toEquiv_symm, Equiv.symm_symm, OrderIso.coe_toEquiv,
    coe_stdSimplexEnum_eq_simplexEnum]

/-- The inverse of the map of indices of `simplexFaceIso n V` sends a nonempty set of vertices
to its image under the increasing enumeration of `V`. -/
@[simp]
theorem coe_coe_simplexFaceIso_idxIso_symm_apply (V : (simplex.{u} n).Idx)
    (U : (simplex.{u} (V.val.card - 1)).Idx) :
    ((simplexFaceIso n V).idxIso.symm U).val.val =
      U.val.map (simplexEnum V).toEmbedding := by
  rw [simplexFaceIso_def, comp_idxIso, OrderIso.symm_trans_apply,
    coe_coe_stdSimplexFaceIso_idxIso_symm_apply, coe_stdSimplexIsoSimplex_idxIso_symm_apply,
    Finset.map_map]
  exact congrArg (Finset.map · U.val)
    (Function.Embedding.ext (coe_stdSimplexEnum_eq_simplexEnum V))

/-- The map of indices of `simplexFaceIso n V` keeps the number of vertices. -/
theorem card_coe_simplexFaceIso_idxIso_apply (V : (simplex.{u} n).Idx)
    (W : ((simplex.{u} n).face V).Idx) :
    ((simplexFaceIso n V).idxIso W).val.card = W.val.val.card := by
  rw [← (simplexFaceIso n V).idxIso.symm_apply_apply W, OrderIso.apply_symm_apply,
    coe_coe_simplexFaceIso_idxIso_symm_apply, Finset.card_map]

/-- The increasing enumeration of all vertices of the standard `n`-simplex is the identity, up to
the cast along `univ.card - 1 + 1 = n + 1`. -/
theorem simplexEnum_top_apply
    (i : ULift.{u} (Fin ((⊤ : (simplex.{u} n).Idx).val.card - 1 + 1))) :
    simplexEnum ⊤ i = ⟨Fin.cast (congrArg (· + 1) (simplex_dim_top (n := n))) i.down⟩ := by
  have hc : (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))).card - 1 + 1 = n + 1 := by
    rw [card_univ_simplex, Nat.add_sub_cancel]
  have h := simplexEnum_unique (⊤ : (simplex.{u} n).Idx)
    (f := fun j => ⟨Fin.cast hc j.down⟩) (fun _ => Finset.mem_univ _)
    fun _ _ hij => Fin.cast_strictMono hc hij
  rw [← h]
  rfl

/-- At the top stratum, the isomorphism from the face of the standard simplex to a standard
simplex, followed by the isomorphism `eqToHom` between standard simplices of dimensions
`univ.card - 1` and `n`, is the isomorphism `faceTopIso` from the face at the top stratum to the
cell. -/
theorem simplexFaceIso_top_comp_eqToHom (n : ℕ) :
    simplexFaceIso n ⊤ ≫ eqToHom (congrArg simplex (simplex_dim_top (n := n))) =
      (simplex.{u} n).faceTopIso := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [comp_apply, weights_eqToHom_simplex_apply simplex_dim_top, weights_simplexFaceIso_apply,
    coe_faceTopIso, simplexEnum_top_apply]
  exact congrArg _ (ULift.ext (Fin.ext rfl))

/-- If a nonempty set `W` of vertices of the standard `n`-simplex is the image of a nonempty set
`U` of vertices of the standard simplex of dimension `V.card - 1` under the increasing
enumeration of `V`, then the increasing enumeration of `U`, followed by that of `V`, is the
increasing enumeration of `W`, read through the cast of vertices along `U.card = W.card`. -/
theorem simplexEnum_simplexEnum_of_coe_eq_map (V : (simplex.{u} n).Idx)
    {U : (simplex.{u} (V.val.card - 1)).Idx} {W : (simplex.{u} n).Idx}
    (hW : W.val = U.val.map (simplexEnum V).toEmbedding)
    (i : ULift.{u} (Fin (W.val.card - 1 + 1))) :
    simplexEnum V (simplexEnum U ⟨Fin.cast (by rw [hW, Finset.card_map]) i.down⟩) =
      simplexEnum W i := by
  -- The left side is strictly increasing in `i` with values in `W`, so it is the increasing
  -- enumeration of `W`.
  have hc : W.val.card - 1 + 1 = U.val.card - 1 + 1 := by rw [hW, Finset.card_map]
  refine congrFun (simplexEnum_unique W
    (f := fun j => simplexEnum V (simplexEnum U ⟨Fin.cast hc j.down⟩)) (fun j => ?_)
    fun _ _ hij => (simplexEnum V).strictMono
      ((simplexEnum U).strictMono (ULift.up_lt.mpr (Fin.cast_strictMono hc hij)))) i
  exact (Finset.ext_iff.mp hW _).mpr (Finset.mem_map_of_mem _ (simplexEnum_mem U _))

/-- The increasing enumeration of the image `U` of a stratum `W` of the face of the standard
simplex at `V` under `simplexFaceIso n V`, followed by the increasing enumeration of `V`, is the
increasing enumeration of `W`, read through the cast of vertices along `U.card = W.card`. -/
theorem simplexEnum_simplexEnum_of_simplexFaceIso_idxIso_eq (V : (simplex.{u} n).Idx)
    (W : ((simplex.{u} n).face V).Idx) {U : (simplex.{u} (V.val.card - 1)).Idx}
    (hU : (simplexFaceIso n V).idxIso W = U) (i : ULift.{u} (Fin (W.val.val.card - 1 + 1))) :
    simplexEnum V (simplexEnum U
        ⟨Fin.cast (by rw [← hU, card_coe_simplexFaceIso_idxIso_apply]) i.down⟩) =
      simplexEnum W.val i :=
  simplexEnum_simplexEnum_of_coe_eq_map V
    (by rw [← coe_coe_simplexFaceIso_idxIso_symm_apply, ← hU, OrderIso.symm_apply_apply]) i

/-- The identifications of the faces of standard simplices with standard simplices are compatible
with faces of faces: for `W ⊆ V`, the face at `W` of the isomorphism `simplexFaceIso n V`,
followed by `simplexFaceIso` at the image of `W` (and the isomorphism `eqToHom` between
standard simplices of equal dimensions), is the isomorphism `faceFaceIso` of a face of a face
with a face, followed by `simplexFaceIso n W`. -/
theorem simplexFaceIso_face_comp_simplexFaceIso (V : (simplex.{u} n).Idx)
    (W : ((simplex.{u} n).face V).Idx) :
    (simplexFaceIso n V).face W ≫ simplexFaceIso _ ((simplexFaceIso n V).idxIso W) ≫
      eqToHom (congrArg simplex
        (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V W))) =
      (simplex.{u} n).faceFaceIso V W ≫ simplexFaceIso n W.val := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [comp_apply, comp_apply,
    weights_eqToHom_simplex_apply (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V W)),
    weights_simplexFaceIso_apply, Iso.face_apply_coe, weights_simplexFaceIso_apply, comp_apply,
    weights_simplexFaceIso_apply, faceFaceIso_apply_coe,
    simplexEnum_simplexEnum_of_simplexFaceIso_idxIso_eq V W rfl]

/-- For a stratum `W` of the face at `V` of the standard `n`-simplex, the isomorphism from the
face of the simplex at `W` to the face of the standard simplex of the face at `V` at the image of
`W` under `simplexFaceIso n V`: the inverse of `faceFaceIso`, followed by the face of
`simplexFaceIso n V` at `W`. -/
noncomputable def simplexFaceFaceIso (V : (simplex.{u} n).Idx) (W : ((simplex.{u} n).face V).Idx) :
    (simplex.{u} n).face W.val ⟶
      (simplex.{u} (V.val.card - 1)).face ((simplexFaceIso n V).idxIso W) :=
  inv ((simplex.{u} n).faceFaceIso V W) ≫ (simplexFaceIso n V).face W

theorem simplexFaceFaceIso_def (V : (simplex.{u} n).Idx) (W : ((simplex.{u} n).face V).Idx) :
    simplexFaceFaceIso V W = inv ((simplex.{u} n).faceFaceIso V W) ≫ (simplexFaceIso n V).face W :=
  (rfl)

/-- `simplexFaceFaceIso V W` maps a point `x` of the face at `W` to the image under
`simplexFaceIso n V` of `x`, as a point of the face at `V`. -/
@[simp]
theorem simplexFaceFaceIso_apply_coe (V : (simplex.{u} n).Idx) (W : ((simplex.{u} n).face V).Idx)
    (x : (simplex.{u} n).face W.val) :
    (simplexFaceFaceIso V W x).val =
      simplexFaceIso n V ⟨x.val, le_trans (α := (simplex.{u} n).Idx) x.property W.property⟩ := by
  rw [simplexFaceFaceIso_def, comp_apply, Iso.face_apply_coe]
  exact congrArg _ (Subtype.ext (inv_faceFaceIso_apply_coe_coe _ _ _ x))

section StdSimplexIsoSimplex

variable {κ : Type u} [LinearOrder κ] [Fintype κ] [Nonempty κ]

/-- The increasing enumeration of the image `U` of a stratum `V` of the standard simplex on `κ`
under the increasing identification, followed by the increasing enumeration of `κ`, is the
increasing enumeration of `V`, read through the cast of vertices along `U.card = V.card`. -/
theorem stdSimplexEnum_simplexEnum_of_stdSimplexIsoSimplex_idxIso_eq
    (h : Fintype.card κ = n + 1) (V : (stdSimplex κ).Idx) {U : (simplex.{u} n).Idx}
    (hU : (stdSimplexIsoSimplex h).idxIso V = U) (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    stdSimplexEnum h (simplexEnum U
        ⟨Fin.cast (by rw [← hU, card_coe_stdSimplexIsoSimplex_idxIso_apply]) i.down⟩) =
      (stdSimplexEnum (stdSimplex_idx_card_eq V) i : κ) := by
  -- Both sides are strictly increasing in `i` with values in `V`, so both are the increasing
  -- enumeration of `V`.
  have hmem : ∀ u : ULift.{u} (Fin (n + 1)), u ∈ U.val → stdSimplexEnum h u ∈ V.val := by
    intro u hu
    rw [← hU, coe_stdSimplexIsoSimplex_idxIso_apply] at hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
    simpa using hj
  have hcU : V.val.card - 1 + 1 = U.val.card - 1 + 1 := by
    rw [← hU, card_coe_stdSimplexIsoSimplex_idxIso_apply]
  have := stdSimplexEnum_unique (stdSimplex_idx_card_eq V)
    (f := fun j => ⟨stdSimplexEnum h (simplexEnum U ⟨Fin.cast hcU j.down⟩),
      hmem _ (simplexEnum_mem U _)⟩)
    fun _ _ hij => (stdSimplexEnum h).strictMono ((simplexEnum U).strictMono
      (ULift.up_lt.mpr (Fin.cast_strictMono hcU hij)))
  exact congrArg Subtype.val (congrFun this i)

/-- The increasing identifications are compatible with faces: the face at `V` of the increasing
identification of the standard simplex on `κ` with the standard `n`-simplex, followed by
`simplexFaceIso` at the image of `V` (and the isomorphism `eqToHom` between standard simplices of
equal dimensions), is `stdSimplexFaceIso V` followed by the increasing identification of the
standard simplex on `V` with the standard simplex of dimension `V.card - 1`. -/
theorem stdSimplexIsoSimplex_face_comp_simplexFaceIso (h : Fintype.card κ = n + 1)
    (V : (stdSimplex κ).Idx) :
    (stdSimplexIsoSimplex h).face V ≫ simplexFaceIso n ((stdSimplexIsoSimplex h).idxIso V) ≫
      eqToHom (congrArg simplex
        (congrArg (· - 1) (card_coe_stdSimplexIsoSimplex_idxIso_apply h V))) =
      stdSimplexFaceIso V ≫ stdSimplexIsoSimplex (stdSimplex_idx_card_eq V) := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [comp_apply, comp_apply, weights_eqToHom_simplex_apply
      (congrArg (· - 1) (card_coe_stdSimplexIsoSimplex_idxIso_apply h V)),
    weights_simplexFaceIso_apply, Iso.face_apply_coe, weights_stdSimplexIsoSimplex_apply,
    comp_apply, weights_stdSimplexIsoSimplex_apply, weights_stdSimplexFaceIso_apply,
    stdSimplexEnum_simplexEnum_of_stdSimplexIsoSimplex_idxIso_eq h V rfl]

end StdSimplexIsoSimplex

/-- The vertices of the face of the standard simplex at `V` are, in order, the vertices of the
standard simplex of dimension `V.card - 1`: a vertex goes to its position in the increasing
enumeration of `V`. -/
def simplexFaceVertexIso (V : (simplex.{u} n).Idx) :
    ((simplex.{u} n).face V).triangulation.ι ≃o ULift.{u} (Fin (V.val.card - 1 + 1)) :=
  (stdSimplexFaceVertexIso V).trans (stdSimplexEnum (stdSimplex_idx_card_eq V)).symm

/-- The increasing enumeration of `V` sends the position of a vertex of the face at `V` back to
that vertex. -/
@[simp]
theorem simplexEnum_simplexFaceVertexIso (V : (simplex.{u} n).Idx)
    (w : ((simplex.{u} n).face V).triangulation.ι) :
    simplexEnum V (simplexFaceVertexIso V w) = (simplex.{u} n).faceVertexEmb V w := by
  rw [← coe_stdSimplexEnum_eq_simplexEnum, simplexFaceVertexIso, OrderIso.trans_apply,
    OrderIso.apply_symm_apply]
  -- `simplex n` is the standard simplex on `ULift (Fin (n + 1))` (`simplex_eq_stdSimplex`).
  exact coe_stdSimplexFaceVertexIso_apply V w

/-- The inclusion of the vertices of the face of the standard simplex at `V` into those of the
standard simplex is `simplexFaceVertexIso V`, the position of a vertex in `V`, followed by the
increasing enumeration of `V`. -/
@[simp]
theorem toEmbedding_simplexFaceVertexIso_trans_simplexEnum (V : (simplex.{u} n).Idx) :
    (simplexFaceVertexIso V).toEquiv.toEmbedding.trans (simplexEnum V).toEmbedding =
      (simplex.{u} n).faceVertexEmb V :=
  Function.Embedding.ext (simplexEnum_simplexFaceVertexIso V)

/-- The map of vertices `simplexFaceVertexIso V` realizes the isomorphism `simplexFaceIso n V`:
the barycentric coordinates of the image of a point are those of the point, pushed forward along
`simplexFaceVertexIso V`. -/
theorem realizes_simplexFaceIso (V : (simplex.{u} n).Idx) :
    ((simplex.{u} n).face V).triangulation.Realizes (simplex.{u} (V.val.card - 1)).triangulation
      (simplexFaceVertexIso V).toEquiv.toEmbedding (simplexFaceIso n V) := by
  rw [simplexFaceIso_def, ConcreteCategory.coe_comp, stdSimplexIsoSimplex_def,
    simplexFaceVertexIso, OrderIso.toEquiv_trans, Equiv.coe_toEmbedding, Equiv.coe_trans]
  -- `simplex n` is the standard simplex on `ULift (Fin (n + 1))` (`simplex_eq_stdSimplex`).
  exact (realizes_stdSimplexCongr (stdSimplexEnum (stdSimplex_idx_card_eq V)).symm.toEquiv).comp
    (realizes_stdSimplexFaceIso V)

/-- The vertex of the face of the standard simplex at `V` whose position in the increasing
enumeration of `V` is `i` is the `i`-th vertex of `V`. -/
theorem faceVertexEmb_simplexFaceVertexIso_symm (V : (simplex.{u} n).Idx)
    (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    (simplex.{u} n).faceVertexEmb V ((simplexFaceVertexIso V).symm i) = simplexEnum V i := by
  rw [← simplexEnum_simplexFaceVertexIso, OrderIso.apply_symm_apply]

/- `simp` computes the vertices of the image of a face under the order isomorphism of faces
that `simplexFaceVertexIso V` gives (`Iso.faceOrderIso_apply_val`), and those of its inverse:
`simplex_triangulation` is not a `simp` lemma, since rewriting the triangulation of a standard
simplex would keep the general lemmas on `X.triangulation` from applying. -/

example (V : (simplex.{u} n).Idx)
    (σ : TauCeti.SetLike.Face ((simplex.{u} n).face V).triangulation.K) :
    (Iso.faceOrderIso (simplexFaceIso n V) (simplexFaceVertexIso V).toEquiv
      (realizes_simplexFaceIso V) σ).val =
      σ.val.map (simplexFaceVertexIso V).toEquiv.toEmbedding := by
  simp

example (V : (simplex.{u} n).Idx)
    (τ : TauCeti.SetLike.Face (simplex.{u} (V.val.card - 1)).triangulation.K) :
    ((Iso.faceOrderIso (simplexFaceIso n V) (simplexFaceVertexIso V).toEquiv
      (realizes_simplexFaceIso V)).symm τ).val =
      τ.val.map (simplexFaceVertexIso V).toEquiv.symm.toEmbedding := by
  simp

/-! ### The faces of codimension one -/

/-- The **face of the standard `(n + 1)`-simplex opposite to the vertex `i`**: the stratum whose
set of vertices is that of all vertices but `i`, that is `stdSimplexFacet ⟨i⟩`
(`simplexFacet_def`). -/
def simplexFacet (i : Fin (n + 2)) : (simplex.{u} (n + 1)).Idx :=
  stdSimplexFacet (⟨i⟩ : ULift.{u} (Fin (n + 2)))

/-- The face of the standard `(n + 1)`-simplex opposite to `i` is the face of the standard simplex
on `ULift (Fin (n + 2))` opposite to `⟨i⟩`. -/
theorem simplexFacet_def (i : Fin (n + 2)) :
    simplexFacet.{u} i = stdSimplexFacet (⟨i⟩ : ULift.{u} (Fin (n + 2))) :=
  (rfl)

/-- The face opposite to `i` has the vertices other than `i`. -/
@[simp]
theorem coe_simplexFacet (i : Fin (n + 2)) :
    (simplexFacet.{u} i).val = Finset.univ.erase ⟨i⟩ :=
  coe_stdSimplexFacet _

/-- The vertex `i` is not a vertex of the face opposite to `i`. -/
theorem notMem_simplexFacet (i : Fin (n + 2)) :
    (⟨i⟩ : ULift.{u} (Fin (n + 2))) ∉ (simplexFacet.{u} i).val :=
  notMem_stdSimplexFacet _

/-- The face opposite to a vertex of the standard `(n + 1)`-simplex has `n + 1` vertices. -/
theorem card_simplexFacet (i : Fin (n + 2)) : (simplexFacet.{u} i).val.card = n + 1 := by
  rw [simplexFacet_def, card_stdSimplexFacet, Fintype.card_ulift, Fintype.card_fin,
    Nat.add_sub_cancel]

/-- The number of vertices of the face opposite to a vertex of the standard `(n + 1)`-simplex,
less one, is `n`: this is the dimension of the standard simplex that `simplexFaceIso`
identifies the face with. -/
theorem card_simplexFacet_sub_one (i : Fin (n + 2)) : (simplexFacet.{u} i).val.card - 1 = n := by
  rw [card_simplexFacet, Nat.add_sub_cancel]

/-- The face opposite to a vertex of the standard `(n + 1)`-simplex is a proper face. -/
theorem simplexFacet_ne_top (i : Fin (n + 2)) : simplexFacet.{u} i ≠ ⊤ := by
  rw [simplexFacet_def]
  exact stdSimplexFacet_ne_top _

/-- In a standard simplex of positive dimension, the vertices other than `i` are the vertices of
a proper face: the face opposite to `i`. -/
theorem exists_ne_top_coe_eq_erase {D : ℕ} (hD : 1 ≤ D) (i : Fin (D + 1)) :
    ∃ W : (simplex.{u} D).Idx, W ≠ ⊤ ∧ W.val = Finset.univ.erase ⟨i⟩ := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  exact ⟨simplexFacet i, simplexFacet_ne_top i, coe_simplexFacet i⟩

/-- The face opposite to a vertex of the standard `(n + 1)`-simplex has dimension `n`. -/
theorem simplex_dim_simplexFacet (i : Fin (n + 2)) :
    (simplex.{u} (n + 1)).dim (simplexFacet i) = n :=
  (stdSimplex_dim_stdSimplexFacet _).trans <| by
    rw [Fintype.card_ulift, Fintype.card_fin]; omega

/-- The face opposite to a vertex of the standard `(n + 1)`-simplex has codimension one. -/
theorem simplex_dim_top_eq_dim_simplexFacet_add_one (i : Fin (n + 2)) :
    (simplex.{u} (n + 1)).dim ⊤ = (simplex.{u} (n + 1)).dim (simplexFacet i) + 1 :=
  stdSimplex_dim_top_eq_dim_stdSimplexFacet_add_one _

/-- Faces opposite to distinct vertices are distinct. -/
theorem simplexFacet_injective : Function.Injective (simplexFacet.{u} (n := n)) := fun i j h => by
  rw [simplexFacet_def, simplexFacet_def] at h
  exact congrArg ULift.down (stdSimplexFacet_injective h)

/-- Every stratum of codimension one of the standard `(n + 1)`-simplex is the face opposite to
a vertex. -/
theorem exists_simplexFacet_eq {s : (simplex.{u} (n + 1)).Idx}
    (hs : (simplex.{u} (n + 1)).dim ⊤ = (simplex.{u} (n + 1)).dim s + 1) :
    ∃ i, simplexFacet i = s :=
  (exists_stdSimplexFacet_eq hs).elim fun ⟨i⟩ hi => ⟨i, (simplexFacet_def i).trans hi⟩

/-- A stratum of the standard `(n + 1)`-simplex has codimension one exactly when it is the face
opposite to a vertex. -/
theorem simplex_dim_top_eq_add_one_iff {s : (simplex.{u} (n + 1)).Idx} :
    (simplex.{u} (n + 1)).dim ⊤ = (simplex.{u} (n + 1)).dim s + 1 ↔ ∃ i, simplexFacet i = s :=
  ⟨exists_simplexFacet_eq, fun ⟨i, hi⟩ => hi ▸ simplex_dim_top_eq_dim_simplexFacet_add_one i⟩

/-- **A sum over the strata of codimension one of the standard `(n + 1)`-simplex is a sum over its
vertices**: the vertex `i` contributes the term of the face `simplexFacet i` opposite to it. -/
theorem finsum_codimOne_simplex {M : Type*} [AddCommMonoid M]
    (f : {s : (simplex.{u} (n + 1)).Idx //
      (simplex.{u} (n + 1)).dim ⊤ = (simplex.{u} (n + 1)).dim s + 1} → M) :
    ∑ᶠ s, f s =
      ∑ i : Fin (n + 2), f ⟨simplexFacet i, simplex_dim_top_eq_dim_simplexFacet_add_one i⟩ := by
  refine (finsum_comp_equiv
    (Equiv.ulift.symm.trans (stdSimplexFacetEquiv (ULift.{u} (Fin (n + 2)))))
    (f := f)).symm.trans ?_
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => congrArg f (Subtype.ext ?_)
  rw [Equiv.trans_apply, Equiv.ulift_symm_apply, coe_stdSimplexFacetEquiv_apply]
  exact (simplexFacet_def i).symm

/-- The increasing enumeration of the vertices of the face opposite to `i` is `Fin.succAbove i`,
up to the cast along the number of its vertices. -/
theorem simplexEnum_simplexFacet (i : Fin (n + 2))
    (j : ULift.{u} (Fin ((simplexFacet.{u} i).val.card - 1 + 1))) :
    simplexEnum (simplexFacet i) j =
      ⟨i.succAbove (Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one i)) j.down)⟩ := by
  have hc := congrArg (· + 1) (card_simplexFacet_sub_one.{u} i)
  have hmem (v : ULift.{u} (Fin (n + 2))) (hv : v.down ≠ i) : v ∈ (simplexFacet.{u} i).val := by
    rw [coe_simplexFacet]
    exact Finset.mem_erase.mpr ⟨fun h => hv (congrArg ULift.down h), Finset.mem_univ _⟩
  exact congrFun (simplexEnum_unique (simplexFacet i)
    (f := fun j => ⟨i.succAbove (Fin.cast hc j.down)⟩) (fun j => hmem _ (Fin.succAbove_ne i _))
    fun _ _ hjk => (Fin.strictMono_succAbove i) (Fin.cast_strictMono hc hjk)).symm j

/-- The isomorphism `simplexFaceIso` from the face opposite to `i` to a standard simplex sends the
stratum of that face whose vertices are all but `i` and `Fin.succAbove i j` to the face opposite
to `j`, up to the cast along the number of vertices of the face opposite to `i`. -/
theorem coe_simplexFaceIso_simplexFacet_idxIso_apply_of_coe_eq (i : Fin (n + 2))
    (j : Fin (n + 1)) (W : ((simplex.{u} (n + 1)).face (simplexFacet i)).Idx)
    (hW : W.val.val = (Finset.univ.erase ⟨i⟩).erase ⟨i.succAbove j⟩) :
    ((simplexFaceIso (n + 1) (simplexFacet i)).idxIso W).val =
      Finset.univ.erase ⟨Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one i).symm) j⟩ := by
  ext t
  rw [coe_simplexFaceIso_idxIso_apply, Finset.mem_preimage, simplexEnum_simplexFacet, hW]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, ULift.ext_iff,
    Fin.succAbove_right_inj, Fin.succAbove_ne, not_false_eq_true]
  simp [Fin.ext_iff]

/-- A stratum `V` of the standard `(n + 2)`-simplex with `n + 1` vertices that lies in the faces
opposite to two distinct vertices `i` and `j`: the vertex `j` of the face opposite to `i` is
`Fin.succAbove i j'`, the vertex `i` of the face opposite to `j` is `Fin.succAbove j i'`, and
`simplexFaceIso` sends `V` to the face opposite to `j'` in the first and to the face opposite to
`i'` in the second, up to the casts along the numbers of vertices of the faces. -/
theorem exists_coe_simplexFaceIso_simplexFacet_idxIso_apply_eq {i j : Fin (n + 3)} (hij : i ≠ j)
    (V : (simplex.{u} (n + 2)).Idx) (hi : V ≤ simplexFacet i) (hj : V ≤ simplexFacet j)
    (hV : V.val.card = n + 1) :
    ∃ j' i' : Fin (n + 2), i.succAbove j' = j ∧ j.succAbove i' = i ∧
      ((simplexFaceIso (n + 2) (simplexFacet i)).idxIso ⟨V, hi⟩).val =
        Finset.univ.erase ⟨Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one i).symm) j'⟩ ∧
      ((simplexFaceIso (n + 2) (simplexFacet j)).idxIso ⟨V, hj⟩).val =
        Finset.univ.erase ⟨Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one j).symm) i'⟩ := by
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
  have hVij : V.val = (Finset.univ.erase ⟨i⟩).erase ⟨j⟩ :=
    coe_eq_erase_erase_of_le_stdSimplexFacet (fun h => hij (congrArg ULift.down h))
      (by rwa [simplexFacet_def] at hi) (by rwa [simplexFacet_def] at hj) (by rw [hV]; simp)
  exact ⟨j', i', hj', hi',
    coe_simplexFaceIso_simplexFacet_idxIso_apply_of_coe_eq i j' ⟨V, hi⟩ (hVij.trans (by rw [hj'])),
    coe_simplexFaceIso_simplexFacet_idxIso_apply_of_coe_eq j i' ⟨V, hj⟩
      (hVij.trans (Finset.erase_right_comm.trans (by rw [hi'])))⟩

/-- The inclusion of the face of the standard `(n + 1)`-simplex opposite to `i`, read on the
standard `n`-simplex through the inverse of `simplexFaceIso` and the cast along the number of
vertices of the face, pushes the weights forward along `Fin.succAbove i`. -/
theorem coe_inv_simplexFaceIso_simplexFacet_eqToHom_apply (i : Fin (n + 2))
    (x : simplex.{u} n) :
    (inv (simplexFaceIso (n + 1) (simplexFacet i))
        (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i).symm) x)).val =
      Convexity.StdSimplex.map (fun m : ULift.{u} (Fin (n + 1)) => (⟨i.succAbove m.down⟩ :
        ULift.{u} (Fin (n + 2)))) x := by
  rw [coe_inv_simplexFaceIso_apply, map_eqToHom_simplex_apply (card_simplexFacet_sub_one i).symm]
  refine congrArg (Convexity.StdSimplex.map · _) (funext fun m => ?_)
  rw [simplexEnum_simplexFacet, Fin.cast_cast, Fin.cast_eq_self]

end PLCell

end SymplecticGeometry

end
