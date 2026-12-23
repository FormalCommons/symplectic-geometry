/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
import SymplecticGeometry.Data.Finset.Preimage
import SymplecticGeometry.Geometry.Convex.ConvexSpace.Topology

/-!
# Faces of the standard simplex

The face of the standard simplex `PLCell.simplex n`, in any universe, at a nonempty set `V` of
vertices is isomorphic to the standard simplex of dimension `V.card - 1` in the same universe
(`SymplecticGeometry.PLCell.simplexFaceIso`). The isomorphism keeps the order of the vertices: it
is read through the increasing enumeration `SymplecticGeometry.PLCell.simplexEnum V` of `V`,
which is `V.orderEmbOfFin` read through `ULift` on both sides, so that a point whose
weights are supported in `V` goes to the point with the same weights, listed in the order of `V`.
On points it is the inverse of `Convexity.StdSimplex.mapHomeomorphOfInjective` along the
enumeration, that is, Tau Ceti's `Convexity.StdSimplex.comap`. Its inverse, Mathlib's
`Convexity.StdSimplex.map` along the enumeration, is the realization of a map of vertices, hence
piecewise linear
(`OrderedTriangulation.isPLMap_of_mapDomain`). Its map of indices sends a nonempty set `W ⊆ V`
to its preimage under the enumeration.

These identifications are strictly transitive: at the top stratum, `simplexFaceIso` is
`PLCell.faceTopIso` (`SymplecticGeometry.PLCell.simplexFaceIso_top_comp_eqToHom`), and the face
of `simplexFaceIso n V` at `W`, followed by `simplexFaceIso` of the image of `W`, is
`PLCell.faceFaceIso` followed by `simplexFaceIso n W`
(`SymplecticGeometry.PLCell.simplexFaceIso_face_comp_simplexFaceIso`), both up to the
isomorphisms `CategoryTheory.eqToHom` of the groupoid of cells along equalities of dimensions.
Both follow from the uniqueness of increasing enumerations (`Finset.orderEmbOfFin_unique`, read
through `ULift` as `SymplecticGeometry.PLCell.simplexEnum_unique`).
This is what makes the standard simplices with their faces an MF-set [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.PLCell.simplexEnum`: the increasing enumeration of a nonempty set of
  vertices of the standard simplex.
* `SymplecticGeometry.PLCell.simplexFaceIso`: the face of the standard simplex at `V` is the
  standard simplex of dimension `V.card - 1`.

## Main results

* `SymplecticGeometry.PLCell.weights_simplexFaceIso_apply`,
  `SymplecticGeometry.PLCell.coe_simplexFaceIso_symm_apply`,
  `SymplecticGeometry.PLCell.coe_simplexFaceIso_idxIso_apply`: the maps of points and of indices.
* `SymplecticGeometry.PLCell.simplexFaceIso_top_comp_eqToHom`: at the top stratum, the
  identification is `faceTopIso`.
* `SymplecticGeometry.PLCell.simplexFaceIso_face_comp_simplexFaceIso`: the identifications are
  compatible with faces of faces.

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

variable {n : ℕ}

/-- The cardinality of a nonempty set of vertices of the standard simplex, as the number of
vertices of a standard simplex. -/
theorem simplex_idx_card_eq (V : (simplex.{u} n).Idx) : V.val.card = V.val.card - 1 + 1 :=
  (Nat.sub_one_add_one V.property.card_ne_zero).symm

/-- The **increasing enumeration** of a nonempty set `V` of vertices of the standard `n`-simplex
by the vertices of the standard simplex of dimension `V.card - 1`: Mathlib's
`Finset.orderEmbOfFin`, read on both sides through `ULift`. -/
def simplexEnum (V : (simplex.{u} n).Idx) :
    ULift.{u} (Fin (V.val.card - 1 + 1)) ↪o ULift.{u} (Fin (n + 1)) :=
  ULift.orderIso.toOrderEmbedding.trans (V.val.orderEmbOfFin (simplex_idx_card_eq V))

/-- The increasing enumeration of `V` is Mathlib's `Finset.orderEmbOfFin`, read through
`ULift`. -/
theorem simplexEnum_apply (V : (simplex.{u} n).Idx) (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    simplexEnum V i = V.val.orderEmbOfFin (simplex_idx_card_eq V) i.down :=
  (rfl)

/-- The increasing enumeration of `V` takes its values in `V`. -/
theorem simplexEnum_mem (V : (simplex.{u} n).Idx) (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    simplexEnum V i ∈ V.val := by
  rw [simplexEnum_apply]
  exact Finset.orderEmbOfFin_mem _ _ _

/-- The values of the increasing enumeration of `V` are the vertices of `V`. -/
theorem range_simplexEnum (V : (simplex.{u} n).Idx) :
    Set.range (simplexEnum V) = ↑V.val := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (simplexEnum_mem V)) fun j hj => ?_
  rw [← Finset.range_orderEmbOfFin V.val (simplex_idx_card_eq V)] at hj
  obtain ⟨i, rfl⟩ := hj
  exact ⟨⟨i⟩, rfl⟩

/-- A strictly increasing map from the vertices of the standard simplex of dimension
`V.card - 1` to those of `V` is the increasing enumeration of `V`. -/
theorem simplexEnum_unique (V : (simplex.{u} n).Idx)
    {f : ULift.{u} (Fin (V.val.card - 1 + 1)) → ULift.{u} (Fin (n + 1))}
    (hfs : ∀ i, f i ∈ V.val) (hmono : StrictMono f) : f = simplexEnum V := by
  have h := Finset.orderEmbOfFin_unique (simplex_idx_card_eq V) (f := fun i => f ⟨i⟩)
    (fun i => hfs ⟨i⟩) fun _ _ hij => hmono hij
  funext i
  rw [simplexEnum_apply, ← h]

/-- Every vertex of `V` is a value of the increasing enumeration of `V`. -/
private theorem mem_range_simplexEnum {V : (simplex.{u} n).Idx} {j : ULift.{u} (Fin (n + 1))}
    (hj : j ∈ V.val) : j ∈ Set.range (simplexEnum V) := by
  rwa [range_simplexEnum]

/-- The points of the face of the standard simplex at `V` are those whose weights are supported
in the range of the increasing enumeration of `V`. -/
private theorem simplex_stratum_le_iff_subset_range {V : (simplex.{u} n).Idx} {x : simplex.{u} n} :
    (simplex.{u} n).stratum x ≤ V ↔ ↑(Convexity.StdSimplex.weights x).support ⊆
      Set.range (simplexEnum V) := by
  rw [simplex_stratum_le_iff, range_simplexEnum, Finset.coe_subset]

/-- The face of the standard simplex at `V` is homeomorphic to the standard simplex of dimension
`V.card - 1`, by reading the weights along the increasing enumeration of `V`. -/
private def simplexFaceHomeomorph (V : (simplex.{u} n).Idx) :
    (simplex.{u} n).face V ≃ₜ simplex.{u} (V.val.card - 1) :=
  ((Homeomorph.refl (simplex.{u} n)).subtype fun _ => simplex_stratum_le_iff_subset_range).trans
    (Convexity.StdSimplex.mapHomeomorphOfInjective (simplexEnum V).injective).symm

private theorem simplexFaceHomeomorph_apply (V : (simplex.{u} n).Idx) (x : (simplex.{u} n).face V) :
    simplexFaceHomeomorph V x =
      (Convexity.StdSimplex.mapHomeomorphOfInjective (simplexEnum V).injective).symm
        ⟨x.val, simplex_stratum_le_iff_subset_range.mp x.property⟩ :=
  (rfl)

private theorem coe_simplexFaceHomeomorph_symm_apply (V : (simplex.{u} n).Idx)
    (y : simplex.{u} (V.val.card - 1)) :
    ((simplexFaceHomeomorph V).symm y).val =
      Convexity.StdSimplex.map (simplexEnum V) y := by
  set e := Convexity.StdSimplex.mapHomeomorphOfInjective (R := ℝ)
    (simplexEnum V).injective
  -- Apply `e` to `simplexFaceHomeomorph V ((simplexFaceHomeomorph V).symm y) = y`.
  have h : (e (simplexFaceHomeomorph V ((simplexFaceHomeomorph V).symm y)) :
      Convexity.StdSimplex ℝ (ULift.{u} (Fin (n + 1)))) = e y := by
    rw [Homeomorph.apply_symm_apply]
  rwa [simplexFaceHomeomorph_apply, Homeomorph.apply_symm_apply,
    Convexity.StdSimplex.coe_mapHomeomorphOfInjective_apply] at h

/-- The map of indices of `simplexFaceIso`, read backwards: a nonempty set of vertices of the
standard simplex of dimension `V.card - 1` goes to its image under the enumeration of `V`. -/
private def simplexFaceIdxIso (V : (simplex.{u} n).Idx) :
    (simplex.{u} (V.val.card - 1)).Idx ≃o ((simplex.{u} n).face V).Idx where
  toFun U := ⟨⟨U.val.map (simplexEnum V).toEmbedding,
      U.property.map⟩, fun _ hj => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
        exact simplexEnum_mem V i⟩
  invFun W := ⟨W.val.val.preimage _ (simplexEnum V).injective.injOn, by
      obtain ⟨j, hj⟩ := W.val.property
      obtain ⟨i, rfl⟩ := mem_range_simplexEnum (W.property hj)
      exact ⟨i, Finset.mem_preimage.mpr hj⟩⟩
  left_inv U := Subtype.ext (Finset.preimage_map _ _)
  right_inv W := Subtype.ext (Subtype.ext (Finset.map_preimage_of_subset_range fun _ hj =>
    mem_range_simplexEnum (W.property hj)))
  map_rel_iff' := Finset.map_subset_map

private theorem coe_coe_simplexFaceIdxIso_apply (V : (simplex.{u} n).Idx)
    (U : (simplex.{u} (V.val.card - 1)).Idx) :
    (simplexFaceIdxIso V U).val.val =
      U.val.map (simplexEnum V).toEmbedding :=
  (rfl)

/-- **The face of the standard simplex at a nonempty set `V` of vertices is the standard simplex
of dimension `V.card - 1`.** A point whose weights are supported in `V` goes to the point with
the same weights, listed in the increasing order of `V` (`Finset.orderEmbOfFin`); a nonempty set
`W ⊆ V` of vertices goes to its preimage under this enumeration. -/
def simplexFaceIso (n : ℕ) (V : (simplex.{u} n).Idx) :
    Iso ((simplex.{u} n).face V) (simplex.{u} (V.val.card - 1)) where
  toPLHomeomorph :=
    { toHomeomorph := simplexFaceHomeomorph V
      isPLMap := by
        refine OrderedTriangulation.IsPLMap.symm (f := (simplexFaceHomeomorph V).symm) ?_
        -- The inverse pushes the weights forward along the enumeration of `V`.
        refine OrderedTriangulation.isPLMap_of_mapDomain
          (fun i => ⟨simplexEnum V i,
            PreAbstractSimplicialComplex.mem_vertices.mpr
              (PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.singleton_nonempty _,
                Finset.singleton_subset_iff.mpr (simplexEnum_mem V i)⟩)⟩)
          fun y => ?_
        apply Finsupp.mapDomain_injective ((simplex.{u} n).faceVertexEmb V).injective
        refine (face_e_symm_val _).trans ?_
        refine (OrderedTriangulation.coe_stdSimplex_e_symm_apply _).trans ?_
        rw [coe_simplexFaceHomeomorph_symm_apply]
        refine (Convexity.StdSimplex.weights_map _ _).trans ?_
        refine Eq.trans ?_ Finsupp.mapDomain_comp
        -- The barycentric coordinates of `y` are the weights of its image in the simplex.
        have hy := OrderedTriangulation.coe_stdSimplex_e_symm_apply
          ((OrderedTriangulation.stdSimplex (ULift.{u} (Fin (V.val.card - 1 + 1)))).e y)
        rw [Homeomorph.symm_apply_apply] at hy
        convert (congrArg (Finsupp.mapDomain (simplexEnum V)) hy).symm
          using 2
        -- The triangulation of `simplex n` is `OrderedTriangulation.stdSimplex` by definition
        -- (`simplex_triangulation`).
        · rfl
        · exact faceVertexEmb_apply _ }
  idxIso := (simplexFaceIdxIso V).symm
  stratum_apply' x := by
    rw [OrderIso.eq_symm_apply]
    refine Subtype.ext (Subtype.ext ?_)
    -- Pushed forward along the enumeration of `V`, the image of `x` is `x` again; pushing
    -- forward along an embedding maps the support of the weights.
    have hx : Convexity.StdSimplex.map (simplexEnum V)
        (simplexFaceHomeomorph V x) = x.val := by
      rw [← coe_simplexFaceHomeomorph_symm_apply, Homeomorph.symm_apply_apply]
    rw [coe_coe_simplexFaceIdxIso_apply, face_stratum, simplex_stratum, simplex_stratum,
      ← Finsupp.support_mapDomain_embedding, ← Convexity.StdSimplex.weights_map (R := ℝ)]
    exact congrArg (fun z => (Convexity.StdSimplex.weights z).support) hx

private theorem coe_simplexFaceIso (V : (simplex.{u} n).Idx) :
    ⇑(simplexFaceIso n V) = simplexFaceHomeomorph V :=
  (rfl)

/-- The isomorphism from the face of the standard simplex at `V` to a standard simplex keeps the
weights of a point, listed in the order of `V`. -/
@[simp]
theorem weights_simplexFaceIso_apply (V : (simplex.{u} n).Idx) (x : (simplex.{u} n).face V)
    (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    Convexity.StdSimplex.weights (simplexFaceIso n V x) i =
      Convexity.StdSimplex.weights x.val (simplexEnum V i) := by
  rw [coe_simplexFaceIso, simplexFaceHomeomorph_apply,
    Convexity.StdSimplex.weights_mapHomeomorphOfInjective_symm_apply]

/-- The inverse of the isomorphism from the face of the standard simplex at `V` to a standard
simplex pushes the weights forward along the increasing enumeration of `V`. -/
@[simp]
theorem coe_simplexFaceIso_symm_apply (V : (simplex.{u} n).Idx) (y : simplex.{u} (V.val.card - 1)) :
    ((simplexFaceIso n V).symm y).val =
      Convexity.StdSimplex.map (simplexEnum V) y := by
  obtain ⟨x, rfl⟩ := EquivLike.surjective (simplexFaceIso n V) y
  rw [Iso.symm_apply_apply, coe_simplexFaceIso, ← coe_simplexFaceHomeomorph_symm_apply,
    Homeomorph.symm_apply_apply]

/-- The isomorphism from the face of the standard simplex at `V` to a standard simplex sends a
nonempty set `W ⊆ V` of vertices to its preimage under the increasing enumeration of `V`. -/
@[simp]
theorem coe_simplexFaceIso_idxIso_apply (V : (simplex.{u} n).Idx)
    (W : ((simplex.{u} n).face V).Idx) :
    ((simplexFaceIso n V).idxIso W).val =
      W.val.val.preimage (simplexEnum V)
        (simplexEnum V).injective.injOn :=
  (rfl)

/-- The inverse of the map of indices of `simplexFaceIso n V` sends a nonempty set of vertices
to its image under the increasing enumeration of `V`. -/
@[simp]
theorem coe_coe_simplexFaceIso_idxIso_symm_apply (V : (simplex.{u} n).Idx)
    (U : (simplex.{u} (V.val.card - 1)).Idx) :
    ((simplexFaceIso n V).idxIso.symm U).val.val =
      U.val.map (simplexEnum V).toEmbedding :=
  (rfl)

/-- The map of indices of `simplexFaceIso n V` keeps the number of vertices. -/
theorem card_coe_simplexFaceIso_idxIso_apply (V : (simplex.{u} n).Idx)
    (W : ((simplex.{u} n).face V).Idx) :
    ((simplexFaceIso n V).idxIso W).val.card = W.val.val.card := by
  rw [← (simplexFaceIso n V).idxIso.symm_apply_apply W, OrderIso.apply_symm_apply,
    coe_coe_simplexFaceIso_idxIso_symm_apply, Finset.card_map]

/-- At the top stratum, the isomorphism from the face of the standard simplex to a standard
simplex, followed by the isomorphism `eqToHom` between standard simplices of dimensions
`univ.card - 1` and `n`, is the isomorphism `faceTopIso` from the face at the top stratum to the
cell. -/
theorem simplexFaceIso_top_comp_eqToHom (n : ℕ) :
    simplexFaceIso n ⊤ ≫ eqToHom (congrArg simplex (simplex_dim_top (n := n))) =
      (simplex.{u} n).faceTopIso := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  -- `hom_def` reads the isomorphisms of cells that are not yet morphisms as morphisms.
  rw [comp_apply, weights_eqToHom_simplex_apply simplex_dim_top,
    hom_def (simplexFaceIso n ⊤), weights_simplexFaceIso_apply, hom_def (simplex.{u} n).faceTopIso,
    coe_faceTopIso]
  -- The increasing enumeration of all vertices is the identity, up to the cast.
  have hc : (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))).card - 1 + 1 = n + 1 := by
    rw [Finset.card_univ, Fintype.card_ulift, Fintype.card_fin, Nat.add_sub_cancel]
  have h := simplexEnum_unique (⊤ : (simplex.{u} n).Idx)
    (f := fun j => ⟨Fin.cast hc j.down⟩) (fun _ => Finset.mem_univ _)
    fun _ _ hij => Fin.cast_strictMono hc hij
  rw [← h]
  exact congrArg _ (ULift.ext (Fin.ext rfl))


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
  -- `hom_def` reads the isomorphisms of cells that are not yet morphisms as morphisms.
  rw [comp_apply, comp_apply,
    weights_eqToHom_simplex_apply (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V W)),
    hom_def (simplexFaceIso _ _), weights_simplexFaceIso_apply, Iso.face_apply_coe,
    hom_def (simplexFaceIso n V), weights_simplexFaceIso_apply, comp_apply,
    hom_def (simplexFaceIso n W.val), weights_simplexFaceIso_apply,
    hom_def ((simplex.{u} n).faceFaceIso V W), faceFaceIso_apply_coe]
  -- The enumeration of the image of `W`, read through the enumeration of `V`, is increasing with
  -- values in `W`, so it is the enumeration of `W`, up to the cast.
  have hc : W.val.val.card - 1 + 1 = ((simplexFaceIso n V).idxIso W).val.card - 1 + 1 := by
    rw [card_coe_simplexFaceIso_idxIso_apply]
  have h := simplexEnum_unique W.val
    (f := fun j =>
      simplexEnum V (simplexEnum ((simplexFaceIso n V).idxIso W) ⟨Fin.cast hc j.down⟩))
    (fun j => by
      have hj := simplexEnum_mem ((simplexFaceIso n V).idxIso W) ⟨Fin.cast hc j.down⟩
      exact Finset.mem_preimage.mp
        ((congrArg (_ ∈ ·) (coe_simplexFaceIso_idxIso_apply V W)).mp hj))
    ((simplexEnum V).strictMono.comp ((simplexEnum _).strictMono.comp
      fun _ _ hij => Fin.cast_strictMono hc hij))
  rw [← h]

end PLCell

end SymplecticGeometry

end
