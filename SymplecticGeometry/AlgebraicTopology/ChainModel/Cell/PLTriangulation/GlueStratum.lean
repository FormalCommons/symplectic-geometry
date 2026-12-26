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
# Gluing data for adding a closed stratum to a PL triangulation of a cell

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
(`SymplecticGeometry.PLCell.PLTriangulation.glueLinearOrder`, from
`exists_linearOrder_strictMono_of_injective`), and `T` is replaced by
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.reorder` for that order. The
two pieces of the gluing data are the transports of the reordered `T` and of `S` onto the pieces
of the union over `LowerSet.Iic s ⊔ D`,
`SymplecticGeometry.PLCell.PLTriangulation.mapFaceRestrict` and
`SymplecticGeometry.PLCell.LowerSetPLTriangulation.mapRestrict`. This is the step of Pardon's
induction that adds the closed stratum of `s`.

## Main definitions

* `SymplecticGeometry.PLCell.PLTriangulation.glueLinearOrder`: a linear order on the vertices of
  `T` for which `φ` is strictly monotone.
* `SymplecticGeometry.PLCell.PLTriangulation.glueOrderIso`: `φ` as an order isomorphism, for that
  order.
* `SymplecticGeometry.PLCell.PLTriangulation.glueData`: the data for gluing the reordered `T` and
  `S`, transported onto the two pieces, along the boundary of the face.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open Set AbstractSimplicialComplex

namespace SymplecticGeometry

namespace PLCell

namespace PLTriangulation

open OrderedTriangulation (GlueData)

universe u

variable {X : PLCell.{u}} {D : LowerSet X.Idx} {s : X.Idx} (T : (X.face s).PLTriangulation)
  {S : X.LowerSetPLTriangulation D}
  (φ : (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices ≃
    (S.lowerSetSubcomplex (LowerSet.Iio s)).vertices)

/-! ### Ordering the vertices of the face so that `φ` is monotone -/

/-- A linear order on the vertices of a PL triangulation `T` of the face of `X` at `s` for which
the map from the vertices of the subcomplex of `S` over the strata below `s` back to the vertices
of `T`, through the inverse of `φ`, is strictly monotone. It is chosen, and is not an
instance. -/
@[implicit_reducible]
def glueLinearOrder : LinearOrder T.triangulation.ι :=
  Classical.choose <| exists_linearOrder_strictMono_of_injective
    (f := fun q => (φ.symm q : T.triangulation.ι)) (Subtype.val_injective.comp φ.symm.injective)

/-- For `glueLinearOrder T φ`, the map from the vertices of the subcomplex of `S` over the strata
below `s` to the vertices of `T`, through the inverse of `φ`, is strictly monotone. -/
theorem strictMono_glueLinearOrder :
    letI := T.glueLinearOrder φ
    StrictMono fun q => (φ.symm q : T.triangulation.ι) :=
  Classical.choose_spec <| exists_linearOrder_strictMono_of_injective
    (f := fun q => (φ.symm q : T.triangulation.ι)) (Subtype.val_injective.comp φ.symm.injective)

/-- The equivalence `φ` as an order isomorphism, from the vertices of the subcomplex over the
strata below the top of the face of `T` reordered by `glueLinearOrder T φ`, to the vertices of
the subcomplex of `S` over the strata below `s`. -/
def glueOrderIso :
    letI := T.glueLinearOrder φ
    (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices ≃o
      (S.lowerSetSubcomplex (LowerSet.Iio s)).vertices where
  toEquiv := φ
  map_rel_iff' {a b} := by
    let := T.glueLinearOrder φ
    have h := (T.strictMono_glueLinearOrder φ).le_iff_le (a := φ a) (b := φ b)
    simp only [Equiv.symm_apply_apply] at h
    exact h.symm.trans Subtype.coe_le_coe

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
by `glueLinearOrder T φ` and transported by `mapFaceRestrict`; the right piece is the union over
`D`, triangulated by `S` transported by `mapRestrict`. They are glued along the subcomplex of the
reordered `T` over the strata below the top of the face, and the subcomplex of `S` over the
strata below `s`, by `glueOrderIso T φ`. The hypotheses are that `T` is chain-stratified, so that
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
      (Subtype.val ⁻¹' (X.stratum ⁻¹' (LowerSet.Iic s : Set X.Idx)) :
        Set (X.stratum ⁻¹' ((LowerSet.Iic s ⊔ D : LowerSet X.Idx) : Set X.Idx)))
      (Subtype.val ⁻¹' (X.stratum ⁻¹' (D : Set X.Idx))) where
  isClosed_left := isClosed_preimage_val_preimage_lowerSet _ _
  isClosed_right := isClosed_preimage_val_preimage_lowerSet _ _
  union_eq_univ := eq_univ_of_forall fun x => x.property
  s := (mapFaceRestrict (LowerSet.Iic_le.mp le_sup_left)
    (T.reorder (T.glueLinearOrder φ))).triangulation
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
    have hr : ((((S.mapRestrict le_sup_right).triangulation.e y :
        Subtype.val ⁻¹' (X.stratum ⁻¹' (D : Set X.Idx))) :
          X.stratum ⁻¹' ((LowerSet.Iic s ⊔ D : LowerSet X.Idx) : Set X.Idx)) : X) =
        S.triangulation.e y :=
      (congrArg Subtype.val (congrArg Subtype.val
        (LowerSetPLTriangulation.mapRestrict_triangulation_e_apply le_sup_right S y))).trans
        (OrderedTriangulation.StratifiedPLTriangulation.coe_coe_lowerSetPLHomeomorphRestrict_apply
          (refl X) le_sup_right _)
    have hl : ((((mapFaceRestrict (LowerSet.Iic_le.mp le_sup_left)
        (T.reorder (T.glueLinearOrder φ))).triangulation.e x :
          Subtype.val ⁻¹' (X.stratum ⁻¹' (LowerSet.Iic s : Set X.Idx))) :
          X.stratum ⁻¹' ((LowerSet.Iic s ⊔ D : LowerSet X.Idx) : Set X.Idx)) : X) =
        (T.triangulation.e x).val :=
      -- As above, the reordered `T` has the triangulation homeomorphism of `T` by definition.
      (congrArg Subtype.val (congrArg Subtype.val
        (mapFaceRestrict_triangulation_e_apply _ _ x))).trans
        (coe_coe_facePLHomeomorphRestrict_apply (LowerSet.Iic_le.mp le_sup_left) _)
    exact Subtype.ext <| hl.trans <|
      (he w x y hx (hy.trans (congrArg (Finsupp.mapDomain · w)
        (funext fun v => congrArg Subtype.val (T.glueOrderIso_apply φ v))))).trans hr.symm

variable (hs : s ∉ D) (hD : ∀ t < s, t ∈ D) (hT : T.IsChainStratified)
  (hφ : ((T.lowerSetSubcomplex (LowerSet.Iio ⊤)).toComplexOnVertices
      |>.toPreAbstractSimplicialComplex |>.map φ) ≤
    (S.lowerSetSubcomplex (LowerSet.Iio s)).toComplexOnVertices.toPreAbstractSimplicialComplex)
  (he : ∀ (w : (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices →₀ ℝ)
    (x : Realization T.triangulation.K) (y : Realization S.triangulation.K),
    x.val = Finsupp.mapDomain Subtype.val w →
      y.val = Finsupp.mapDomain (fun v => (φ v : S.triangulation.ι)) w →
        (T.triangulation.e x).val = (S.triangulation.e y).val)

/-- The left piece of `glueData` is the triangulation of `T`, reordered by `glueLinearOrder T φ`
and transported onto the closed stratum of `s` by `mapFaceRestrict`. -/
theorem glueData_s : (glueData hs hD hT hφ he).s =
    (mapFaceRestrict (LowerSet.Iic_le.mp le_sup_left)
      (T.reorder (T.glueLinearOrder φ))).triangulation :=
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

end PLTriangulation

end PLCell

end SymplecticGeometry

end
