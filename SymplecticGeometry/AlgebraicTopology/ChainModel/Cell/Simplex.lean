/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace

/-!
# Faces of the standard simplex

The face of the standard simplex `PLCell.simplex n` at a nonempty set `V` of vertices is
isomorphic to the standard simplex of dimension `V.card - 1`
(`SymplecticGeometry.PLCell.simplexFaceIso`). The isomorphism keeps the order of the vertices: it
is read through the increasing enumeration `V.orderEmbOfFin` of `V`, so that a point whose
weights are supported in `V` goes to the point with the same weights, listed in the order of `V`.
Its inverse is Mathlib's `Convexity.StdSimplex.map` along the enumeration, which is the
realization of a map of vertices, hence piecewise linear
(`OrderedTriangulation.isPLMap_of_mapDomain`). Its map of indices sends a nonempty set `W ⊆ V`
to its preimage under the enumeration.

These identifications are strictly transitive: at the top stratum, `simplexFaceIso` is
`PLCell.faceTopIso` (`SymplecticGeometry.PLCell.simplexFaceIso_top_trans_ofEq`), and the face of
`simplexFaceIso n V` at `W`, followed by `simplexFaceIso` of the image of `W`, is
`PLCell.faceFaceIso` followed by `simplexFaceIso n W`
(`SymplecticGeometry.PLCell.simplexFaceIso_face_trans_simplexFaceIso`), both up to the casts
`PLCell.Iso.ofEq` along equalities of dimensions. Both follow from the uniqueness of increasing
enumerations (`Finset.orderEmbOfFin_unique`). This is what makes the standard simplices with
their faces an MF-set [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.PLCell.simplexFaceIso`: the face of the standard simplex at `V` is the
  standard simplex of dimension `V.card - 1`.

## Main results

* `SymplecticGeometry.PLCell.weights_simplexFaceIso_apply`,
  `SymplecticGeometry.PLCell.coe_simplexFaceIso_symm_apply`,
  `SymplecticGeometry.PLCell.coe_simplexFaceIso_idxIso_apply`: the maps of points and of indices.
* `SymplecticGeometry.PLCell.simplexFaceIso_top_trans_ofEq`: at the top stratum, the
  identification is `faceTopIso`.
* `SymplecticGeometry.PLCell.simplexFaceIso_face_trans_simplexFaceIso`: the identifications are
  compatible with faces of faces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

namespace SymplecticGeometry

namespace PLCell

/-- The cast between standard simplices of equal dimensions keeps the weights, read through the
cast of vertices. -/
theorem Iso.weights_ofEq_simplex_apply {m k : ℕ} (h : m = k) (x : simplex m) (i : Fin (k + 1)) :
    Convexity.StdSimplex.weights (Iso.ofEq (congrArg simplex h) x) i =
      Convexity.StdSimplex.weights (x : Convexity.StdSimplex ℝ (Fin (m + 1)))
        (Fin.cast (by rw [h]) i) := by
  subst h
  rw [Iso.ofEq_rfl, Iso.coe_refl, id, Fin.cast_eq_self]

variable {n : ℕ}

/-- The cardinality of a nonempty set of vertices of the standard simplex, as the number of
vertices of a standard simplex. -/
theorem simplex_idx_card_eq (V : (simplex n).Idx) : V.val.card = V.val.card - 1 + 1 :=
  (Nat.sub_one_add_one V.property.card_ne_zero).symm

/-- The weights of a point of the face of the standard simplex at `V`, read in the order of
`V`. -/
private def simplexFaceToFun (V : (simplex n).Idx) (x : (simplex n).face V) :
    simplex (V.val.card - 1) where
  weights := Finsupp.comapDomain (V.val.orderEmbOfFin (simplex_idx_card_eq V))
    (Convexity.StdSimplex.weights x.val) (V.val.orderEmbOfFin _).injective.injOn
  nonneg i := Convexity.StdSimplex.weights_nonneg _
  total := by
    rw [← Convexity.StdSimplex.total x.val]
    refine Finsupp.sum_comapDomain (V.val.orderEmbOfFin (simplex_idx_card_eq V)) _
      (fun _ r => r) ⟨fun _ h => h, (V.val.orderEmbOfFin _).injective.injOn, fun j hj => ?_⟩
    have hjV : j ∈ Set.range (V.val.orderEmbOfFin (simplex_idx_card_eq V)) := by
      rw [Finset.range_orderEmbOfFin]
      exact simplex_stratum_le_iff.mp x.property hj
    obtain ⟨i, rfl⟩ := hjV
    exact ⟨i, hj, rfl⟩

private theorem weights_simplexFaceToFun (V : (simplex n).Idx) (x : (simplex n).face V)
    (i : Fin (V.val.card - 1 + 1)) :
    Convexity.StdSimplex.weights (simplexFaceToFun V x) i =
      Convexity.StdSimplex.weights x.val (V.val.orderEmbOfFin (simplex_idx_card_eq V) i) :=
  (rfl)

/-- The point of the face of the standard simplex at `V` given by weights on the vertices of
`V`, listed in their order. -/
private def simplexFaceInvFun (V : (simplex n).Idx) (y : simplex (V.val.card - 1)) :
    (simplex n).face V :=
  ⟨Convexity.StdSimplex.map (V.val.orderEmbOfFin (simplex_idx_card_eq V)) y,
    simplex_stratum_le_iff.mpr fun j hj => by
      classical
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj)
      exact Finset.orderEmbOfFin_mem _ _ i⟩

private theorem coe_simplexFaceInvFun (V : (simplex n).Idx) (y : simplex (V.val.card - 1)) :
    (simplexFaceInvFun V y).val =
      Convexity.StdSimplex.map (V.val.orderEmbOfFin (simplex_idx_card_eq V)) y :=
  (rfl)

/-- The face of the standard simplex at `V` is homeomorphic to the standard simplex of dimension
`V.card - 1`. -/
private def simplexFaceHomeomorph (V : (simplex n).Idx) :
    (simplex n).face V ≃ₜ simplex (V.val.card - 1) where
  toFun := simplexFaceToFun V
  invFun := simplexFaceInvFun V
  left_inv x := Subtype.ext <| Convexity.StdSimplex.weights_inj.mp <| by
    rw [coe_simplexFaceInvFun, Convexity.StdSimplex.weights_map]
    refine Finsupp.mapDomain_comapDomain _ (V.val.orderEmbOfFin _).injective _ fun j hj => ?_
    rw [Finset.range_orderEmbOfFin]
    exact simplex_stratum_le_iff.mp x.property hj
  right_inv y := Convexity.StdSimplex.weights_inj.mp <| by
    ext i
    rw [weights_simplexFaceToFun, coe_simplexFaceInvFun, Convexity.StdSimplex.weights_map]
    exact Finsupp.mapDomain_apply_of_injective (V.val.orderEmbOfFin _).injective _ _
  continuous_toFun := by
    refine (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr ?_
    refine continuous_pi fun i => ?_
    simp only [Function.comp_apply, weights_simplexFaceToFun]
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Convexity.StdSimplex.continuous_map _ _

/-- The map of indices of `simplexFaceIso`, read backwards: a nonempty set of vertices of the
standard simplex of dimension `V.card - 1` goes to its image under the enumeration of `V`. -/
private def simplexFaceIdxIso (V : (simplex n).Idx) :
    (simplex (V.val.card - 1)).Idx ≃o ((simplex n).face V).Idx where
  toFun U := ⟨⟨U.val.map (V.val.orderEmbOfFin (simplex_idx_card_eq V)).toEmbedding,
      U.property.map⟩, fun j hj => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
        exact Finset.orderEmbOfFin_mem _ _ i⟩
  invFun W := ⟨W.val.val.preimage _ (V.val.orderEmbOfFin _).injective.injOn, by
      obtain ⟨j, hj⟩ := W.val.property
      have hjV : j ∈ Set.range (V.val.orderEmbOfFin (simplex_idx_card_eq V)) := by
        rw [Finset.range_orderEmbOfFin]
        exact W.property hj
      obtain ⟨i, rfl⟩ := hjV
      exact ⟨i, Finset.mem_preimage.mpr hj⟩⟩
  left_inv U := Subtype.ext (Finset.preimage_map _ _)
  right_inv W := by
    refine Subtype.ext (Subtype.ext (Finset.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      simpa using hi
    · have hjV : j ∈ Set.range (V.val.orderEmbOfFin (simplex_idx_card_eq V)) := by
        rw [Finset.range_orderEmbOfFin]
        exact W.property hj
      obtain ⟨i, rfl⟩ := hjV
      exact Finset.mem_map_of_mem _ (by simpa using hj)
  map_rel_iff' := Finset.map_subset_map

/-- **The face of the standard simplex at a nonempty set `V` of vertices is the standard simplex
of dimension `V.card - 1`.** A point whose weights are supported in `V` goes to the point with
the same weights, listed in the increasing order of `V` (`Finset.orderEmbOfFin`); a nonempty set
`W ⊆ V` of vertices goes to its preimage under this enumeration. -/
def simplexFaceIso (n : ℕ) (V : (simplex n).Idx) :
    Iso ((simplex n).face V) (simplex (V.val.card - 1)) where
  toPLHomeomorph :=
    { toHomeomorph := simplexFaceHomeomorph V
      isPLMap := by
        refine OrderedTriangulation.IsPLMap.symm (f := (simplexFaceHomeomorph V).symm) ?_
        -- The inverse pushes the weights forward along the enumeration of `V`.
        refine OrderedTriangulation.isPLMap_of_mapDomain
          (fun i => ⟨V.val.orderEmbOfFin (simplex_idx_card_eq V) i,
            PreAbstractSimplicialComplex.mem_vertices.mpr
              (PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.singleton_nonempty _,
                Finset.singleton_subset_iff.mpr (Finset.orderEmbOfFin_mem _ _ i)⟩)⟩)
          fun y => ?_
        apply Finsupp.mapDomain_injective ((simplex n).faceVertexEmb V).injective
        refine (face_e_symm_val _).trans ?_
        refine (OrderedTriangulation.coe_simplex_e_symm_apply n _).trans ?_
        refine (Convexity.StdSimplex.weights_map _ _).trans ?_
        refine Eq.trans ?_ Finsupp.mapDomain_comp
        -- The barycentric coordinates of `y` are the weights of its image in the simplex.
        have hy := OrderedTriangulation.coe_simplex_e_symm_apply _
          ((OrderedTriangulation.simplex (V.val.card - 1)).e y)
        rw [Homeomorph.symm_apply_apply] at hy
        convert (congrArg (Finsupp.mapDomain (V.val.orderEmbOfFin (simplex_idx_card_eq V))) hy).symm
          using 2
        -- The triangulation of `simplex` is `OrderedTriangulation.simplex` by definition
        -- (`simplex_triangulation`).
        · rfl
        · exact faceVertexEmb_apply _ }
  idxIso := (simplexFaceIdxIso V).symm
  stratum_apply' x := by
    refine Subtype.ext (Finset.ext fun i => ?_)
    -- The strata of the standard simplices are the supports of the weights, and the map of
    -- indices is the preimage under the enumeration of `V`, by the definitions.
    change i ∈ (Convexity.StdSimplex.weights (simplexFaceToFun V x)).support ↔
      i ∈ (Convexity.StdSimplex.weights x.val).support.preimage
        (V.val.orderEmbOfFin (simplex_idx_card_eq V)) (V.val.orderEmbOfFin _).injective.injOn
    rw [Finset.mem_preimage, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
      weights_simplexFaceToFun]

/-- The isomorphism from the face of the standard simplex at `V` to a standard simplex keeps the
weights of a point, listed in the order of `V`. -/
@[simp]
theorem weights_simplexFaceIso_apply (V : (simplex n).Idx) (x : (simplex n).face V)
    (i : Fin (V.val.card - 1 + 1)) :
    Convexity.StdSimplex.weights (simplexFaceIso n V x) i =
      Convexity.StdSimplex.weights x.val (V.val.orderEmbOfFin (simplex_idx_card_eq V) i) :=
  (rfl)

/-- The inverse of the isomorphism from the face of the standard simplex at `V` to a standard
simplex pushes the weights forward along the increasing enumeration of `V`. -/
@[simp]
theorem coe_simplexFaceIso_symm_apply (V : (simplex n).Idx) (y : simplex (V.val.card - 1)) :
    ((simplexFaceIso n V).symm y).val =
      Convexity.StdSimplex.map (V.val.orderEmbOfFin (simplex_idx_card_eq V)) y := by
  obtain ⟨x, rfl⟩ := EquivLike.surjective (simplexFaceIso n V) y
  rw [Iso.symm_apply_apply]
  exact congrArg Subtype.val ((simplexFaceHomeomorph V).left_inv x).symm

/-- The isomorphism from the face of the standard simplex at `V` to a standard simplex sends a
nonempty set `W ⊆ V` of vertices to its preimage under the increasing enumeration of `V`. -/
@[simp]
theorem coe_simplexFaceIso_idxIso_apply (V : (simplex n).Idx) (W : ((simplex n).face V).Idx) :
    ((simplexFaceIso n V).idxIso W).val =
      W.val.val.preimage (V.val.orderEmbOfFin (simplex_idx_card_eq V))
        (V.val.orderEmbOfFin _).injective.injOn :=
  (rfl)

/-- The inverse of the map of indices of `simplexFaceIso n V` sends a nonempty set of vertices
to its image under the increasing enumeration of `V`. -/
@[simp]
theorem coe_coe_simplexFaceIso_idxIso_symm_apply (V : (simplex n).Idx)
    (U : (simplex (V.val.card - 1)).Idx) :
    ((simplexFaceIso n V).idxIso.symm U).val.val =
      U.val.map (V.val.orderEmbOfFin (simplex_idx_card_eq V)).toEmbedding :=
  (rfl)

/-- The map of indices of `simplexFaceIso n V` keeps the number of vertices. -/
theorem card_coe_simplexFaceIso_idxIso_apply (V : (simplex n).Idx)
    (W : ((simplex n).face V).Idx) :
    ((simplexFaceIso n V).idxIso W).val.card = W.val.val.card := by
  rw [← (simplexFaceIso n V).idxIso.symm_apply_apply W, OrderIso.apply_symm_apply,
    coe_coe_simplexFaceIso_idxIso_symm_apply, Finset.card_map]

/-- At the top stratum, the isomorphism from the face of the standard simplex to a standard
simplex, followed by the cast between standard simplices of dimensions `univ.card - 1` and `n`,
is the isomorphism `faceTopIso` from the face at the top stratum to the cell. -/
theorem simplexFaceIso_top_trans_ofEq (n : ℕ) :
    (simplexFaceIso n ⊤).trans (Iso.ofEq (congrArg simplex (simplex_dim_top (n := n)))) =
      (simplex n).faceTopIso := by
  ext x
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [Iso.trans_apply, Iso.weights_ofEq_simplex_apply simplex_dim_top, weights_simplexFaceIso_apply,
    coe_faceTopIso]
  -- The increasing enumeration of all vertices is the identity, up to the cast.
  have h := Finset.orderEmbOfFin_unique (simplex_idx_card_eq (⊤ : (simplex n).Idx))
    (f := Fin.cast (by rw [← simplex_idx_card_eq, coe_top_simplex, Finset.card_univ,
      Fintype.card_fin])) (fun _ => Finset.mem_univ _) (Fin.cast_strictMono _)
  rw [← h, Fin.cast_cast, Fin.cast_eq_self]


/-- The identifications of the faces of standard simplices with standard simplices are compatible
with faces of faces: for `W ⊆ V`, the face at `W` of the isomorphism `simplexFaceIso n V`,
followed by `simplexFaceIso` at the image of `W` (and the cast between standard simplices of
equal dimensions), is the isomorphism `faceFaceIso` of a face of a face with a face, followed by
`simplexFaceIso n W`. -/
theorem simplexFaceIso_face_trans_simplexFaceIso (V : (simplex n).Idx)
    (W : ((simplex n).face V).Idx) :
    (((simplexFaceIso n V).face W).trans
        (simplexFaceIso _ ((simplexFaceIso n V).idxIso W))).trans
      (Iso.ofEq (congrArg simplex
        (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V W)))) =
      ((simplex n).faceFaceIso V W).trans (simplexFaceIso n W.val) := by
  ext x
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [Iso.trans_apply, Iso.trans_apply,
    Iso.weights_ofEq_simplex_apply (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V W)),
    weights_simplexFaceIso_apply, Iso.face_apply_coe, weights_simplexFaceIso_apply,
    Iso.trans_apply, weights_simplexFaceIso_apply, faceFaceIso_apply_coe]
  -- The enumeration of the image of `W`, read through the enumeration of `V`, is increasing with
  -- values in `W`, so it is the enumeration of `W`, up to the cast.
  have hc : W.val.val.card - 1 + 1 = ((simplexFaceIso n V).idxIso W).val.card - 1 + 1 := by
    rw [card_coe_simplexFaceIso_idxIso_apply]
  have h := Finset.orderEmbOfFin_unique (simplex_idx_card_eq W.val)
    (f := fun j => V.val.orderEmbOfFin (simplex_idx_card_eq V)
      (((simplexFaceIso n V).idxIso W).val.orderEmbOfFin (simplex_idx_card_eq _)
        (Fin.cast hc j)))
    (fun j => by
      have hj := Finset.orderEmbOfFin_mem _ (simplex_idx_card_eq ((simplexFaceIso n V).idxIso W))
        (Fin.cast hc j)
      exact Finset.mem_preimage.mp
        ((congrArg (_ ∈ ·) (coe_simplexFaceIso_idxIso_apply V W)).mp hj))
    (((V.val.orderEmbOfFin _).strictMono.comp (Finset.orderEmbOfFin _ _).strictMono).comp
      (Fin.cast_strictMono hc))
  rw [← h]

end PLCell

end SymplecticGeometry

end
