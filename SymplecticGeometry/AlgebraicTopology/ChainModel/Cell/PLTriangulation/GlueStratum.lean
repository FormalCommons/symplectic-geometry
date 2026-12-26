/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.LowerSet
public import SymplecticGeometry.Topology.PL.Triangulation.Glue
import SymplecticGeometry.Order.Extension.Common

/-!
# Adding a closed stratum to a PL triangulation of a cell by gluing

Let `X` be a cell, `D` a lower set of its strata and `s` a stratum that is not in `D` but all of
whose strict lower bounds are. The union of the closed strata over `LowerSet.Iic s ⊔ D` is then
the union of two closed pieces: the face of `X` at `s`, and the union over `D`; they meet in the
boundary of the face. Given a chain-stratified PL triangulation `T` of the face and a PL
triangulation `S` of the union over `D`, with an equivalence `φ` from the vertices of the
subcomplex of `T` over the strata below the top of the face (the boundary of the face) to those
of the subcomplex of `S` over the strata below `s`, which carries faces to faces and agrees on
barycentric coordinates, this file builds the data
(`SymplecticGeometry.OrderedTriangulation.GlueData`) for gluing the two triangulations along
these subcomplexes.

`GlueData` asks for an order isomorphism of vertices, and `φ` need not be monotone. So the
vertices of `T` are first ordered anew, by a linear order for which `φ` is an order isomorphism
(`Function.Injective.extendLinearOrder`, for the injection through the inverse of `φ`), and `T`
is replaced by `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.reorder` for
that order. The two pieces of the gluing data are the transports of the reordered `T` and of `S`
onto the pieces of the union over `LowerSet.Iic s ⊔ D`,
`SymplecticGeometry.PLCell.PLTriangulation.mapFaceRestrict` and
`SymplecticGeometry.PLCell.LowerSetPLTriangulation.mapRestrict`. This is the step of Pardon's
induction that adds the closed stratum of `s`.

Gluing along these data
(`SymplecticGeometry.OrderedTriangulation.GlueData.stratifiedPLTriangulation`)
gives a PL triangulation of the union over `LowerSet.Iic s ⊔ D`
(`SymplecticGeometry.PLCell.PLTriangulation.glue`), which is chain-stratified when `S` is
(`SymplecticGeometry.PLCell.PLTriangulation.isChainStratified_glue`).

## Main definitions

* `SymplecticGeometry.PLCell.PLTriangulation.glueOrderIso`: `φ` as an order isomorphism, for a
  linear order on the vertices of `T` for which `φ` is strictly monotone.
* `SymplecticGeometry.PLCell.PLTriangulation.glueData`: the data for gluing the reordered `T` and
  `S`, transported onto the two pieces, along the boundary of the face.
* `SymplecticGeometry.PLCell.PLTriangulation.glue`: the glued PL triangulation of the union over
  `LowerSet.Iic s ⊔ D`.

## Main results

* `SymplecticGeometry.PLCell.PLTriangulation.isChainStratified_glue`: the glued PL triangulation
  is chain-stratified when `S` is.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open Set AbstractSimplicialComplex AbstractSimplicialComplex.GlueVertex

namespace SymplecticGeometry

namespace PLCell

namespace PLTriangulation

open OrderedTriangulation (GlueData StratifiedPLTriangulation)

universe u

variable {X : PLCell.{u}} {D : LowerSet X.Idx} {s : X.Idx} (T : (X.face s).PLTriangulation)
  {S : X.LowerSetPLTriangulation D}
  (φ : (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices ≃
    (S.lowerSetSubcomplex (LowerSet.Iio s)).vertices)

/-! ### Ordering the vertices of the face so that `φ` is monotone -/

/-- The equivalence `φ` as an order isomorphism, from the vertices of the subcomplex over the
strata below the top of the face of `T`, ordered by `Function.Injective.extendLinearOrder` for the
injection of the vertices of the subcomplex of `S` over the strata below `s` into those of `T`
through the inverse of `φ`, to the vertices of that subcomplex of `S`. -/
def glueOrderIso :
    letI := (Subtype.val_injective.comp φ.symm.injective).extendLinearOrder
    (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices ≃o
      (S.lowerSetSubcomplex (LowerSet.Iio s)).vertices :=
  letI := (Subtype.val_injective.comp φ.symm.injective).extendLinearOrder
  (StrictMono.orderIsoOfRightInverse φ.symm
    (fun _ _ h => Subtype.coe_lt_coe.mp
      ((Subtype.val_injective.comp φ.symm.injective).strictMono_extendLinearOrder h)) φ
    φ.symm_apply_apply).symm

/-- `glueOrderIso T φ` is `φ`. -/
theorem glueOrderIso_toEquiv : (T.glueOrderIso φ).toEquiv = φ :=
  (rfl)

/-- `glueOrderIso T φ` sends a vertex where `φ` does. -/
@[simp]
theorem glueOrderIso_apply (v : (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices) :
    T.glueOrderIso φ v = φ v :=
  (rfl)

/-! ### The gluing data -/

variable {T φ}

/-- The **data for gluing a PL triangulation of the face at `s` to one of the union over `D`**,
on the union of the closed strata over `LowerSet.Iic s ⊔ D`, where `s ∉ D` and every stratum
below `s` lies in `D`. The left piece is the closed stratum of `s`, triangulated by `T` reordered
by `Function.Injective.extendLinearOrder` for the injection through the inverse of `φ`, and
transported by `mapFaceRestrict`; the right piece is the union over `D`, triangulated by `S`
transported by `mapRestrict`. They are glued along the subcomplex of the reordered `T` over the
strata below the top of the face, and the subcomplex of `S` over the strata below `s`, by
`glueOrderIso T φ`. The hypotheses are that `T` is chain-stratified, so that
the first subcomplex is full; that `φ` carries faces to faces; and that barycentric coordinates
that correspond under `φ` give the same point of `X`. The body is exposed so that its pieces and
subcomplexes are these by definition. -/
@[expose]
def glueData (hs : s ∉ D) (hD : ∀ t < s, t ∈ D) (hT : T.IsChainStratified)
    (hφ : ((T.lowerSetSubcomplex (LowerSet.Iio ⊤)).toComplexOnVertices
        |>.toPreAbstractSimplicialComplex |>.map φ) ≤
      (S.lowerSetSubcomplex (LowerSet.Iio s)).toComplexOnVertices.toPreAbstractSimplicialComplex)
    (he : ∀ (w : (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices →₀ ℝ)
      (x : Realization T.triangulation.K) (y : Realization S.triangulation.K),
      x.val = Finsupp.mapDomain Subtype.val w →
        y.val = Finsupp.mapDomain (fun v => (φ v : S.triangulation.ι)) w →
          (T.triangulation.e x).val = (S.triangulation.e y).val) :
    GlueData
      (Subtype.val ⁻¹' unionClosedStrata X.stratum (LowerSet.Iic s) :
        Set (unionClosedStrata X.stratum (LowerSet.Iic s ⊔ D)))
      (Subtype.val ⁻¹' unionClosedStrata X.stratum D) where
  isClosed_left := (PLTriangulation.refl X).isClosed_preimage_val_preimage_lowerSet _ _
  isClosed_right := (PLTriangulation.refl X).isClosed_preimage_val_preimage_lowerSet _ _
  union_eq_univ := eq_univ_of_forall fun x => x.property
  s := (mapFaceRestrict (LowerSet.Iic_le.mp le_sup_left)
    (T.reorder (Subtype.val_injective.comp φ.symm.injective).extendLinearOrder)).triangulation
  t := (S.mapRestrict le_sup_right).triangulation
  P := T.lowerSetSubcomplex (LowerSet.Iio ⊤)
  Q := S.lowerSetSubcomplex (LowerSet.Iio s)
  P_le := T.lowerSetSubcomplex_le _
  Q_le := S.lowerSetSubcomplex_le _
  φ := T.glueOrderIso φ
  map_φ_le := by rw [glueOrderIso_toEquiv]; exact hφ
  full := hT.isFull_lowerSetSubcomplex _
  image_e_realizationPolyhedron := by
    -- The triangulation homeomorphism of the left piece is that of `T` followed by the inclusion
    -- `facePLHomeomorphRestrict`, so it carries the polyhedron of the subcomplex below the top
    -- of the face onto the image of the boundary of the face. The reordered `T` has the
    -- triangulation homeomorphism of `T` by definition (`reorder_triangulation_e`), which cannot
    -- be rewritten here, since the type of the points of the realization depends on it.
    calc _ = X.facePLHomeomorphRestrict (LowerSet.Iic_le.mp le_sup_left) ''
          (T.triangulation.e '' realizationPolyhedron T.triangulation.K
            (T.lowerSetSubcomplex (LowerSet.Iio ⊤))) :=
          (image_congr fun x _ => mapFaceRestrict_triangulation_e_apply _ _ x).trans
            (image_image _ _ _).symm
      _ = X.facePLHomeomorphRestrict (LowerSet.Iic_le.mp le_sup_left) ''
          ((X.face s).stratum ⁻¹' (LowerSet.Iio ⊤ : LowerSet (X.face s).Idx)) := by
          rw [T.preimage_lowerSet]
      _ = _ := ?_
    ext z
    rw [← OrderedTriangulation.PLHomeomorph.coe_toHomeomorph, Homeomorph.image_eq_preimage_symm,
      mem_preimage, mem_preimage, LowerSet.coe_Iio, mem_Iio]
    refine Subtype.coe_lt_coe.symm.trans ?_
    rw [face_stratum, OrderedTriangulation.PLHomeomorph.coe_toHomeomorph_symm,
      coe_facePLHomeomorphRestrict_symm_apply]
    -- The top of the strata `Iic s` of the face is `s`.
    exact ⟨hD _, fun h => lt_of_le_of_ne z.property fun h' => hs <| by
      have h'' : X.stratum z.val.val ∈ D := h
      rwa [h'] at h''⟩
  e_eq_e w x y hx hy := by
    -- As in `image_e_realizationPolyhedron`, the reordered `T` has the triangulation
    -- homeomorphism of `T` by definition.
    exact Subtype.ext <| (coe_coe_mapFaceRestrict_triangulation_e_apply _ _ x).trans <|
      (he w x y hx (hy.trans (congrArg (Finsupp.mapDomain · w)
        (funext fun v => congrArg Subtype.val (T.glueOrderIso_apply φ v))))).trans
        (LowerSetPLTriangulation.coe_coe_mapRestrict_triangulation_e_apply _ S y).symm

variable (hs : s ∉ D) (hD : ∀ t < s, t ∈ D) (hT : T.IsChainStratified)
  (hφ : ((T.lowerSetSubcomplex (LowerSet.Iio ⊤)).toComplexOnVertices
      |>.toPreAbstractSimplicialComplex |>.map φ) ≤
    (S.lowerSetSubcomplex (LowerSet.Iio s)).toComplexOnVertices.toPreAbstractSimplicialComplex)
  (he : ∀ (w : (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices →₀ ℝ)
    (x : Realization T.triangulation.K) (y : Realization S.triangulation.K),
    x.val = Finsupp.mapDomain Subtype.val w →
      y.val = Finsupp.mapDomain (fun v => (φ v : S.triangulation.ι)) w →
        (T.triangulation.e x).val = (S.triangulation.e y).val)

/-- The left piece of `glueData` is the triangulation of `T`, reordered by
`Function.Injective.extendLinearOrder` for the injection through the inverse of `φ`, and
transported onto the closed stratum of `s` by `mapFaceRestrict`. -/
theorem glueData_s : (glueData hs hD hT hφ he).s =
    (mapFaceRestrict (LowerSet.Iic_le.mp le_sup_left)
      (T.reorder (Subtype.val_injective.comp φ.symm.injective).extendLinearOrder)).triangulation :=
  (rfl)

/-- The right piece of `glueData` is the triangulation of `S`, transported onto the union over `D`
by `mapRestrict`. -/
theorem glueData_t : (glueData hs hD hT hφ he).t = (S.mapRestrict le_sup_right).triangulation :=
  (rfl)

/-- The subcomplex of the left piece along which `glueData` glues is the subcomplex of `T` over the
strata below the top of the face. -/
theorem glueData_P : (glueData hs hD hT hφ he).P = T.lowerSetSubcomplex (LowerSet.Iio ⊤) :=
  (rfl)

/-- The subcomplex of the right piece along which `glueData` glues is the subcomplex of `S` over
the strata below `s`. -/
theorem glueData_Q : (glueData hs hD hT hφ he).Q = S.lowerSetSubcomplex (LowerSet.Iio s) :=
  (rfl)

/-- The identification of vertices of `glueData` is `glueOrderIso T φ`. -/
theorem glueData_φ : (glueData hs hD hT hφ he).φ = T.glueOrderIso φ :=
  (rfl)

/-! ### The glued PL triangulation -/

/-- The **PL triangulation of the union of the closed strata over `LowerSet.Iic s ⊔ D`** obtained
by gluing a chain-stratified PL triangulation `T` of the face at `s` to a PL triangulation `S` of
the union over `D` along the boundary of the face, by `φ`: the stratified PL triangulation
`OrderedTriangulation.GlueData.stratifiedPLTriangulation` of `glueData hs hD hT hφ he`. Its
triangulation is the glued triangulation, and its subcomplex at a stratum `u` joins the images of
the subcomplexes of `u` in the two pieces. The body is exposed so that its triangulation and
subcomplexes are these by definition. -/
@[expose]
def glue : X.LowerSetPLTriangulation (LowerSet.Iic s ⊔ D) :=
  (glueData hs hD hT hφ he).stratifiedPLTriangulation
    (StratifiedPLTriangulation.isPLMap_lowerSetTriangulation_iff.mpr <|
      ((PLTriangulation.refl X).isPLMap_restrictLowerSetTriangulation_val _).comp
        ((mapFaceRestrict (LowerSet.Iic_le.mp le_sup_left)
          (T.reorder (Subtype.val_injective.comp φ.symm.injective).extendLinearOrder))
          |>.isPLMap_id_symm))
    (StratifiedPLTriangulation.isPLMap_lowerSetTriangulation_iff.mpr <|
      ((PLTriangulation.refl X).isPLMap_restrictLowerSetTriangulation_val _).comp
        (S.mapRestrict le_sup_right).isPLMap_id_symm)
    (mapFaceRestrict (LowerSet.Iic_le.mp le_sup_left)
      (T.reorder (Subtype.val_injective.comp φ.symm.injective).extendLinearOrder)).subcomplex
    (S.mapRestrict le_sup_right).subcomplex
    (mapFaceRestrict (LowerSet.Iic_le.mp le_sup_left)
      (T.reorder (Subtype.val_injective.comp φ.symm.injective).extendLinearOrder)).subcomplex_le
    (S.mapRestrict le_sup_right).subcomplex_le
    (mapFaceRestrict (LowerSet.Iic_le.mp le_sup_left)
      (T.reorder (Subtype.val_injective.comp φ.symm.injective).extendLinearOrder)).stratum_le_iff
    (S.mapRestrict le_sup_right).stratum_le_iff

/-- The triangulation of `glue` is the triangulation glued from `glueData`. -/
@[simp]
theorem glue_triangulation :
    (glue hs hD hT hφ he).triangulation = (glueData hs hD hT hφ he).triangulation :=
  (rfl)

/-- The subcomplex of a stratum `u` in `glue` joins the image of the subcomplex of `u` in the
transport of the reordered `T` onto the closed stratum of `s` and the image, under the
identification of vertices `glueOrderIso T φ`, of the subcomplex of `u` in `S`. -/
@[simp]
theorem glue_subcomplex (u : X.Idx) :
    (glue hs hD hT hφ he).subcomplex u =
      ((mapFaceRestrict (LowerSet.Iic_le.mp le_sup_left)
          (T.reorder (Subtype.val_injective.comp φ.symm.injective).extendLinearOrder)).subcomplex
            u).map inl ⊔
        (S.subcomplex u).map (inr (T.glueOrderIso φ).toEquiv) :=
  (rfl)

/-- The stratum of the vertex `inl v` of `glue` is the stratum of the point that the vertex `v`
of the left piece of `glueData` gives. -/
@[simp]
theorem vertexStratum_glue_inl (v : (glueData hs hD hT hφ he).s.ι) :
    (glue hs hD hT hφ he).vertexStratum (inl v) =
      X.stratum ((glueData hs hD hT hφ he).s.e (vertex _ v)) :=
  GlueData.vertexStratum_stratifiedPLTriangulation_inl _ _ _ _ _ _ _ _ _ v

/-- The stratum of the vertex `inr (glueOrderIso T φ) w` of `glue` is the stratum of the point
that the vertex `w` of the right piece of `glueData` gives. -/
@[simp]
theorem vertexStratum_glue_inr (w : (glueData hs hD hT hφ he).t.ι) :
    (glue hs hD hT hφ he).vertexStratum (inr (T.glueOrderIso φ).toEquiv w) =
      X.stratum ((glueData hs hD hT hφ he).t.e (vertex _ w)) :=
  GlueData.vertexStratum_stratifiedPLTriangulation_inr _ _ _ _ _ _ _ _ _ w

/-! The strata of the vertices of `glue` are found by plain `simp`: the union of the closed strata
over `LowerSet.Iic s ⊔ D` is `unionClosedStrata`, which `simp` does not rewrite in the types of
its points, so `vertexStratum_glue_inl` and `vertexStratum_glue_inr` match. -/

example (v : (glueData hs hD hT hφ he).s.ι) {u : X.Idx}
    (h : X.stratum ((glueData hs hD hT hφ he).s.e (vertex _ v)) = u) :
    (glue hs hD hT hφ he).vertexStratum (inl v) = u := by
  simp [h]

example (w : (glueData hs hD hT hφ he).t.ι) {u : X.Idx}
    (h : X.stratum ((glueData hs hD hT hφ he).t.e (vertex _ w)) = u) :
    (glue hs hD hT hφ he).vertexStratum (inr (T.glueOrderIso φ).toEquiv w) = u := by
  simp [h]

/-- **The glued PL triangulation is chain-stratified** when `S` is: `T` is chain-stratified by
hypothesis, hence so are its reordering and the transports of both pieces, and gluing keeps
chain-stratification. -/
theorem isChainStratified_glue (hS : S.IsChainStratified) :
    (glue hs hD hT hφ he).IsChainStratified := by
  have hL := (mapFaceRestrict (D' := LowerSet.Iic s ⊔ D) (LowerSet.Iic_le.mp le_sup_left)
    (T.reorder (Subtype.val_injective.comp φ.symm.injective).extendLinearOrder))
    |>.isChainStratified_iff_exists_mem_subcomplex.mp
    ((isChainStratified_mapFaceRestrict_iff _ _).mpr ((T.isChainStratified_reorder_iff _).mpr hT))
  have hR := (S.mapRestrict (D' := LowerSet.Iic s ⊔ D) le_sup_right)
    |>.isChainStratified_iff_exists_mem_subcomplex.mp
    ((S.isChainStratified_mapRestrict_iff _).mpr hS)
  simp only [StratifiedPLTriangulation.vertexStratum_def] at hL hR
  exact (glueData hs hD hT hφ he).isChainStratified_stratifiedPLTriangulation _ _ _ _ _ _ _ _ hL hR

end PLTriangulation

end PLCell

end SymplecticGeometry

end
