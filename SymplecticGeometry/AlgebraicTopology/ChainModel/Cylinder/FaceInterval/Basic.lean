/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Iso
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
import SymplecticGeometry.Topology.PL.Triangulation.Restrict.Prod

/-!
# The face of the cylinder at `s × Δ¹`

The face of the cylinder `X.cylinder` of a cell `X` at the stratum `CylinderIdx.interval s` is the
closed stratum of the points `(x, t)` with `x` in the closed stratum of `s`. It is isomorphic, as
a cell, to the cylinder `(X.face s).cylinder` of the face of `X` at `s`
(`SymplecticGeometry.PLCell.cylinderFaceIntervalIso`): the map of points sends `(x, t)` to
`(x, t)`, with `x` read in `X.face s`, and the map of indices sends `interval t`, `atZero t` and
`atOne σ` to the indices of the same kind of `(X.face s).cylinder`, with `σ` read on the vertices
of the subcomplex of `s` (its preimage under `SymplecticGeometry.PLCell.faceVertexEmb`).

The map of points is the realization of the map of vertices
`SymplecticGeometry.PLCell.cylinderFaceIntervalVertexEmb`, which sends a vertex `(a, i)` of the
face to the vertex `(a, i)` of `(X.face s).cylinder`: it is piecewise linear, and its barycentric
coordinates are those of the point pushed forward along that map
(`SymplecticGeometry.PLCell.cylinder_e_symm_cylinderFaceIntervalIso_val`). As for the faces of
products of cells (`SymplecticGeometry.PLCell.faceProdIso`,
`SymplecticGeometry.PLCell.prod_e_symm_faceProdIso_val`), both facts are the case of
`SymplecticGeometry.OrderedTriangulation.isPLMap_and_e_symm_val_of_restrictProd` for the
restriction of the product triangulation `X × Δ¹` to the staircase product of the subcomplex of `s`
with the full complex on `Fin 2`, with the triangulation of `Δ¹` taken whole as the second factor.

## Main definitions

* `SymplecticGeometry.PLCell.cylinderFaceIntervalVertexEmb`: the vertices of the face of
  `X.cylinder` at `interval s`, as vertices of `(X.face s).cylinder`.
* `SymplecticGeometry.PLCell.cylinderFaceIntervalIso`: the isomorphism of cells from the face of
  `X.cylinder` at `interval s` to `(X.face s).cylinder`.

## Main results

* `SymplecticGeometry.PLCell.faceFaceIso_comp_cylinderFaceIntervalIso`: for `t ≤ s`, the
  isomorphisms `cylinderFaceIntervalIso` at `s` and at `t` agree on the face of the face at
  `interval s` at `interval t`, through `faceFaceIso` of `X.cylinder` on one side and the
  cylinder `cylinderFaceFaceIso` of `faceFaceIso` of `X` on the other.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

universe u

open CategoryTheory TauCeti.SetLike Set

namespace SymplecticGeometry

namespace PLCell

open CylinderIdx

variable {X : PLCell.{u}}

/-! ### The map of indices -/

section Idx

variable (s : X.Idx)

/-- The map of indices of `cylinderFaceIntervalIso`. -/
private noncomputable def cylinderFaceIntervalIdx :
    Iic (interval s : X.CylinderIdx) → (X.face s).CylinderIdx
  | ⟨interval t, h⟩ => interval (⟨t, interval_le_interval_iff.mp h⟩ : (X.face s).Idx)
  | ⟨atZero t, h⟩ => atZero (⟨t, atZero_le_interval_iff.mp h⟩ : (X.face s).Idx)
  | ⟨atOne σ, h⟩ => atOne (facePreimage σ.val (atOne_le_interval_iff.mp h))

/-- The inverse of the map of indices of `cylinderFaceIntervalIso`. -/
private noncomputable def cylinderFaceIntervalIdxInv :
    (X.face s).CylinderIdx → Iic (interval s : X.CylinderIdx)
  | interval t => ⟨interval t.val, interval_le_interval_iff.mpr t.property⟩
  | atZero t => ⟨atZero t.val, atZero_le_interval_iff.mpr t.property⟩
  | atOne τ =>
    ⟨atOne (X.faceSubcomplexOrderIso s τ).val,
      atOne_le_interval_iff.mpr (X.faceSubcomplexOrderIso s τ).property⟩

private theorem cylinderFaceIntervalIdx_interval {t : X.Idx}
    (h : (interval t : X.CylinderIdx) ≤ interval s) :
    cylinderFaceIntervalIdx s ⟨interval t, h⟩ =
      interval (⟨t, interval_le_interval_iff.mp h⟩ : (X.face s).Idx) :=
  (rfl)

private theorem cylinderFaceIntervalIdx_atZero {t : X.Idx}
    (h : (atZero t : X.CylinderIdx) ≤ interval s) :
    cylinderFaceIntervalIdx s ⟨atZero t, h⟩ =
      atZero (⟨t, atZero_le_interval_iff.mp h⟩ : (X.face s).Idx) :=
  (rfl)

private theorem cylinderFaceIntervalIdx_atOne {σ : Face X.triangulation.K}
    (h : (atOne σ : X.CylinderIdx) ≤ interval s) :
    cylinderFaceIntervalIdx s ⟨atOne σ, h⟩ =
      atOne (facePreimage σ.val (atOne_le_interval_iff.mp h)) :=
  (rfl)

private theorem cylinderFaceIntervalIdx_le_iff {a b : Iic (interval s : X.CylinderIdx)} :
    cylinderFaceIntervalIdx s a ≤ cylinderFaceIntervalIdx s b ↔ a ≤ b := by
  obtain ⟨a | a | σ, ha⟩ := a <;> obtain ⟨b | b | τ, hb⟩ := b <;>
    simp only [cylinderFaceIntervalIdx_interval, cylinderFaceIntervalIdx_atZero,
      cylinderFaceIntervalIdx_atOne]
  · exact interval_le_interval_iff.trans (Subtype.mk_le_mk.trans interval_le_interval_iff).symm
  · exact iff_of_false not_interval_le_atZero (not_interval_le_atZero <| Subtype.mk_le_mk.mp ·)
  · exact iff_of_false not_interval_le_atOne (not_interval_le_atOne <| Subtype.mk_le_mk.mp ·)
  · exact atZero_le_interval_iff.trans (Subtype.mk_le_mk.trans atZero_le_interval_iff).symm
  · exact atZero_le_atZero_iff.trans (Subtype.mk_le_mk.trans atZero_le_atZero_iff).symm
  · exact iff_of_false not_atZero_le_atOne (not_atZero_le_atOne <| Subtype.mk_le_mk.mp ·)
  · refine atOne_le_interval_iff.trans ((mem_face_subcomplex_iff _ _).trans ?_)
    rw [map_coe_facePreimage]
    exact (Subtype.mk_le_mk.trans atOne_le_interval_iff).symm
  · exact iff_of_false not_atOne_le_atZero (not_atOne_le_atZero <| Subtype.mk_le_mk.mp ·)
  · rw [atOne_le_atOne_iff, ← faceSubcomplexOrderIso_symm_apply ⟨σ, atOne_le_interval_iff.mp ha⟩,
      ← faceSubcomplexOrderIso_symm_apply ⟨τ, atOne_le_interval_iff.mp hb⟩, OrderIso.le_iff_le]
    exact (Subtype.mk_le_mk.trans atOne_le_atOne_iff).symm

/-- The order isomorphism of the indices of `cylinderFaceIntervalIso`. -/
private noncomputable def cylinderFaceIntervalIdxIso :
    Iic (interval s : X.CylinderIdx) ≃o (X.face s).CylinderIdx where
  toFun := cylinderFaceIntervalIdx s
  invFun := cylinderFaceIntervalIdxInv s
  left_inv := by
    rintro ⟨a | a | σ, ha⟩
    · rfl
    · rfl
    · rw [cylinderFaceIntervalIdx_atOne,
        ← faceSubcomplexOrderIso_symm_apply ⟨σ, atOne_le_interval_iff.mp ha⟩,
        cylinderFaceIntervalIdxInv]
      simp only [OrderIso.apply_symm_apply]
  right_inv := by
    rintro (a | a | τ)
    · rfl
    · rfl
    · rw [cylinderFaceIntervalIdxInv, cylinderFaceIntervalIdx_atOne,
        ← faceSubcomplexOrderIso_symm_apply]
      exact congrArg atOne ((X.faceSubcomplexOrderIso s).symm_apply_apply τ)
  map_rel_iff' := cylinderFaceIntervalIdx_le_iff s

end Idx

/-! ### The map of vertices -/

section Vertex

variable (X) (s : X.Idx)

/-- The vertices of the face of `X.cylinder` at `interval s`, which are pairs `(a, i)` of a vertex
`a` of the subcomplex of `s` and a vertex `i` of `Δ¹`, as the vertices `(a, i)` of
`(X.face s).cylinder`; `cylinderFaceIntervalIso` is its realization. It is
`OrderedTriangulation.restrictProdVertexEmb` for the restriction of the triangulation of `X` to
the subcomplex of `s` and the whole triangulation of `Δ¹`. -/
noncomputable def cylinderFaceIntervalVertexEmb :
    (X.cylinder.face (interval s : X.CylinderIdx)).triangulation.ι ↪
      (X.face s).cylinder.triangulation.ι :=
  OrderedTriangulation.restrictProdVertexEmb X.triangulation
    (OrderedTriangulation.stdSimplex (Fin 2)) (P := X.subcomplex s) (Q := ⊤) (X.faceVertexEmb s)
    (Function.Embedding.refl _) id Subtype.val (fun _ ↦ faceVertexEmb_apply _) fun _ ↦ rfl

variable {X s}

/-- The map of vertices of `cylinderFaceIntervalIso` keeps the first coordinate of a vertex, as a
vertex of `X`. -/
@[simp]
theorem cylinderFaceIntervalVertexEmb_apply_fst_coe
    (v : (X.cylinder.face (interval s : X.CylinderIdx)).triangulation.ι) :
    (ofLex (cylinderFaceIntervalVertexEmb X s v)).1.val = (ofLex v.val).1 :=
  (faceVertexEmb_apply _).symm.trans (OrderedTriangulation.restrictProdVertexEmb_apply_fst _ _
    (X.faceVertexEmb s) (Function.Embedding.refl _) id Subtype.val _ _ v)

/-- The map of vertices of `cylinderFaceIntervalIso` keeps the second coordinate of a vertex. -/
@[simp]
theorem cylinderFaceIntervalVertexEmb_apply_snd
    (v : (X.cylinder.face (interval s : X.CylinderIdx)).triangulation.ι) :
    (ofLex (cylinderFaceIntervalVertexEmb X s v)).2 = (ofLex v.val).2 :=
  (Function.Embedding.refl_apply _ _).symm.trans
    (OrderedTriangulation.restrictProdVertexEmb_apply_snd _ _ (X.faceVertexEmb s)
      (Function.Embedding.refl _) id Subtype.val _ _ v)

variable (X s)

/-- The map of vertices of `cylinderFaceIntervalIso`, followed by the inclusion of the vertices of
`X.face s` on the first coordinate, is the inclusion of the vertices of the face of `X.cylinder`
at `interval s`. -/
theorem cylinderFaceIntervalVertexEmb_trans_faceVertexEmb :
    (cylinderFaceIntervalVertexEmb X s).trans
        (((X.faceVertexEmb s).prodMap (Function.Embedding.refl (Fin 2))).congr toLex toLex) =
      X.cylinder.faceVertexEmb (interval s : X.CylinderIdx) :=
  Function.Embedding.ext fun v ↦
    (DFunLike.congr_fun (OrderedTriangulation.restrictProdVertexEmb_trans_congr_prodMap _ _ _ _ _ _
      _ _) v).trans (faceVertexEmb_apply v).symm

/-- The map of vertices of `cylinderFaceIntervalIso` is strictly increasing: both orders are
lexicographic, and the vertices of `X.face s` carry the order of the vertices of `X`. -/
theorem strictMono_cylinderFaceIntervalVertexEmb : StrictMono (cylinderFaceIntervalVertexEmb X s) :=
  OrderedTriangulation.strictMono_restrictProdVertexEmb _ _ _ _ _ _
    strictMono_faceVertexEmb strictMono_id

end Vertex

/-! ### The isomorphism -/

section Iso

variable (X) (s : X.Idx)

/-- The map of points of `cylinderFaceIntervalIso`, which sends `(x, t)` to `(x, t)`, is piecewise
linear, and in barycentric coordinates it pushes the weights forward along
`cylinderFaceIntervalVertexEmb`: the case of
`OrderedTriangulation.isPLMap_and_e_symm_val_of_restrictProd` for the restriction of the
triangulation of `X` to the subcomplex of `s` and the whole triangulation of `Δ¹`, stated once for
the definition of `cylinderFaceIntervalIso` and for `cylinder_e_symm_cylinderFaceIntervalIso_val`.
-/
private theorem isPLMap_and_e_symm_val_cylinderFaceInterval :
    (X.cylinder.face (interval s : X.CylinderIdx)).triangulation.IsPLMap
        (X.face s).cylinder.triangulation
        (fun p ↦ ((⟨p.val.1, cylinderStratum_le_interval_iff.mp p.property⟩, p.val.2) :
          (X.face s).cylinder)) ∧
      ∀ x : X.cylinder.face (interval s : X.CylinderIdx),
        ((X.face s).cylinder.triangulation.e.symm
            ((⟨x.val.1, cylinderStratum_le_interval_iff.mp x.property⟩, x.val.2) :
              (X.face s).cylinder)).val =
          Finsupp.mapDomain (cylinderFaceIntervalVertexEmb X s)
            ((X.cylinder.face (interval s : X.CylinderIdx)).triangulation.e.symm x).val :=
  OrderedTriangulation.isPLMap_and_e_symm_val_of_restrictProd X.triangulation
    (OrderedTriangulation.stdSimplex (Fin 2)) (P := X.subcomplex s) (Q := ⊤)
    (f := X.faceVertexEmb s) (g := Function.Embedding.refl _)
    (X.cylinder.subcomplex_le (interval s : X.CylinderIdx))
    (X.cylinder.preimage_Iic (interval s : X.CylinderIdx))
    id Subtype.val (fun _ ↦ faceVertexEmb_apply _) (fun _ ↦ rfl) strictMono_faceVertexEmb
    strictMono_id (fun σ ↦ (mem_face_triangulation_K_iff σ).mpr)
    (fun σ h ↦ by
      simpa [OrderedTriangulation.stdSimplex_K, TauCeti.AbstractSimplicialComplex.mem_top_iff]
        using h)
    (fun _ ↦ face_e_symm_val _)
    (fun _ ↦ (congrArg (Finsupp.mapDomain · _) (Function.Embedding.coe_refl _)).trans
      Finsupp.mapDomain_id)

/-- The face of the cylinder of `X` at `s × Δ¹` is isomorphic to the cylinder of the face of `X`
at `s`: the map of points sends `(x, t)` to `(x, t)`, with `x` read in `X.face s`, and the map of
indices sends `interval t`, `atZero t` and `atOne σ` to `interval t`, `atZero t` and `atOne σ`
of `(X.face s).cylinder`, with `σ` read on the vertices of the subcomplex of `s`. -/
noncomputable def cylinderFaceIntervalIso :
    X.cylinder.face (interval s : X.CylinderIdx) ⟶ (X.face s).cylinder where
  toPLHomeomorph :=
    { toHomeomorph :=
        { toFun p := (⟨p.val.1, cylinderStratum_le_interval_iff.mp p.property⟩, p.val.2)
          invFun q := ⟨(q.1.val, q.2), cylinderStratum_le_interval_iff.mpr q.1.property⟩
          left_inv _ := rfl
          right_inv _ := rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      isPLMap := (isPLMap_and_e_symm_val_cylinderFaceInterval X s).1 }
  idxIso := cylinderFaceIntervalIdxIso s
  stratum_apply' := by
    rintro ⟨⟨x, t⟩, hp⟩
    have key : ∀ (c : X.CylinderIdx) (hc : c ≤ interval s), X.cylinderStratum (x, t) = c →
        (X.face s).cylinderStratum
            (⟨x, cylinderStratum_le_interval_iff.mp hp⟩, t) =
          cylinderFaceIntervalIdx s ⟨c, hc⟩ := by
      rintro (c | c | σ) hc h
      · obtain ⟨h0, h1, hx⟩ := cylinderStratum_eq_interval_iff.mp h
        exact cylinderStratum_eq_interval_iff.mpr ⟨h0, h1, Subtype.ext hx⟩
      · obtain ⟨h1, hx⟩ := cylinderStratum_eq_atZero_iff.mp h
        exact cylinderStratum_eq_atZero_iff.mpr ⟨h1, Subtype.ext hx⟩
      · obtain ⟨h0, hx⟩ := cylinderStratum_eq_atOne_iff.mp h
        refine cylinderStratum_eq_atOne_iff.mpr ⟨h0, Finset.map_injective (X.faceVertexEmb s) ?_⟩
        rw [map_coe_facePreimage, ← hx]
        rw [faceVertexEmb_def]
        exact X.triangulation.map_support_restrict_e_symm (X.subcomplex_le s) (X.preimage_Iic s)
          _
    exact key _ hp rfl

variable {X s}

/-- The isomorphism from the face of `X.cylinder` at `interval s` to `(X.face s).cylinder` keeps
the first coordinate of a point, read in `X`. -/
@[simp]
theorem cylinderFaceIntervalIso_apply_fst_coe
    (p : X.cylinder.face (interval s : X.CylinderIdx)) :
    (cylinderFaceIntervalIso X s p).1.val = p.val.1 :=
  (rfl)

/-- The isomorphism from the face of `X.cylinder` at `interval s` to `(X.face s).cylinder` keeps
the second coordinate of a point. -/
@[simp]
theorem cylinderFaceIntervalIso_apply_snd (p : X.cylinder.face (interval s : X.CylinderIdx)) :
    (cylinderFaceIntervalIso X s p).2 = p.val.2 :=
  (rfl)

/-- The barycentric coordinates of the image of a point under `cylinderFaceIntervalIso X s` are
those of the point, pushed forward along the map of vertices `cylinderFaceIntervalVertexEmb`. -/
theorem cylinder_e_symm_cylinderFaceIntervalIso_val
    (x : X.cylinder.face (interval s : X.CylinderIdx)) :
    ((X.face s).cylinder.triangulation.e.symm (cylinderFaceIntervalIso X s x)).val =
      Finsupp.mapDomain (cylinderFaceIntervalVertexEmb X s)
        ((X.cylinder.face (interval s : X.CylinderIdx)).triangulation.e.symm x).val :=
  -- `cylinderFaceIntervalIso` is unfolded to its map of points by the elaborator.
  (isPLMap_and_e_symm_val_cylinderFaceInterval X s).2 x

/-- The inverse of the isomorphism from the face of `X.cylinder` at `interval s` to
`(X.face s).cylinder` sends `(x, t)` to `(x, t)`, with `x` read in `X`. -/
@[simp]
theorem inv_cylinderFaceIntervalIso_apply_coe (q : (X.face s).cylinder) :
    (inv (cylinderFaceIntervalIso X s) q).val = (q.1.val, q.2) :=
  Prod.ext ((cylinderFaceIntervalIso_apply_fst_coe _).symm.trans
      (congrArg (fun r : (X.face s).cylinder => r.1.val)
        (IsIso.inv_hom_id_apply (cylinderFaceIntervalIso X s) q)))
    ((cylinderFaceIntervalIso_apply_snd _).symm.trans
      (congrArg (fun r : (X.face s).cylinder => r.2)
        (IsIso.inv_hom_id_apply (cylinderFaceIntervalIso X s) q)))

example (q : (X.face s).cylinder) :
    (inv (cylinderFaceIntervalIso X s) q).val = (q.1.val, q.2) := by
  simp

/-- The isomorphism from the face of `X.cylinder` at `interval s` to `(X.face s).cylinder` maps
the stratum `t × Δ¹` to `t × Δ¹`. -/
@[simp]
theorem cylinderFaceIntervalIso_idxIso_apply_interval {t : X.Idx}
    (h : (interval t : X.CylinderIdx) ≤ interval s) :
    (cylinderFaceIntervalIso X s).idxIso ⟨interval t, h⟩ =
      (interval ⟨t, interval_le_interval_iff.mp h⟩ : (X.face s).CylinderIdx) :=
  (rfl)

/-- The isomorphism from the face of `X.cylinder` at `interval s` to `(X.face s).cylinder` maps
the greatest stratum to `⊤ × Δ¹`. -/
theorem cylinderFaceIntervalIso_idxIso_top :
    (cylinderFaceIntervalIso X s).idxIso ⊤ = (interval ⊤ : (X.face s).CylinderIdx) :=
  cylinderFaceIntervalIso_idxIso_apply_interval le_rfl

/-- The isomorphism from the face of `X.cylinder` at `interval s` to `(X.face s).cylinder` maps
the stratum `t × {0}` to `t × {0}`. -/
@[simp]
theorem cylinderFaceIntervalIso_idxIso_apply_atZero {t : X.Idx}
    (h : (atZero t : X.CylinderIdx) ≤ interval s) :
    (cylinderFaceIntervalIso X s).idxIso ⟨atZero t, h⟩ =
      (atZero ⟨t, atZero_le_interval_iff.mp h⟩ : (X.face s).CylinderIdx) :=
  (rfl)

/-- The isomorphism from the face of `X.cylinder` at `interval s` to `(X.face s).cylinder` maps
the stratum `σ × {1}` to `τ × {1}`, for `τ` the face `σ` read on the vertices of the face of `X`
at `s`. -/
@[simp]
theorem cylinderFaceIntervalIso_idxIso_apply_atOne {σ : Face X.triangulation.K}
    (h : (atOne σ : X.CylinderIdx) ≤ interval s) :
    (cylinderFaceIntervalIso X s).idxIso ⟨atOne σ, h⟩ =
      (atOne (facePreimage σ.val (atOne_le_interval_iff.mp h)) : (X.face s).CylinderIdx) :=
  (rfl)

/-- The inverse of the map of indices of `cylinderFaceIntervalIso X s` maps `t × Δ¹` to
`t × Δ¹`. -/
@[simp]
theorem cylinderFaceIntervalIso_idxIso_symm_apply_interval (t : (X.face s).Idx) :
    ((cylinderFaceIntervalIso X s).idxIso.symm (interval t)).val =
      (interval t.val : X.CylinderIdx) :=
  (rfl)

/-- The inverse of the map of indices of `cylinderFaceIntervalIso X s` maps `t × {0}` to
`t × {0}`. -/
@[simp]
theorem cylinderFaceIntervalIso_idxIso_symm_apply_atZero (t : (X.face s).Idx) :
    ((cylinderFaceIntervalIso X s).idxIso.symm (atZero t)).val =
      (atZero t.val : X.CylinderIdx) :=
  (rfl)

/-- The inverse of the map of indices of `cylinderFaceIntervalIso X s` maps `τ × {1}` to
`σ × {1}`, for `σ` the face `τ` read on the vertices of `X`. -/
@[simp]
theorem cylinderFaceIntervalIso_idxIso_symm_apply_atOne (τ : Face (X.face s).triangulation.K) :
    ((cylinderFaceIntervalIso X s).idxIso.symm (atOne τ)).val =
      (atOne ⟨τ.val.map (X.faceVertexEmb s),
        X.subcomplex_le s ((mem_face_triangulation_K_iff τ.val).mp τ.property)⟩ :
          X.CylinderIdx) :=
  congrArg atOne (Subtype.ext (coe_coe_faceSubcomplexOrderIso_apply τ))

end Iso

/-! ### Faces of faces -/

section FaceFace

variable (X) {s t : X.Idx} (ht : t ≤ s)

/-- Faces of faces at intervals: for `t ≤ s`, the isomorphism `faceFaceIso` of `X.cylinder` from
the face at `interval t` of the face at `interval s` to the face at `interval t`, followed by
`cylinderFaceIntervalIso X t`, is the face of `cylinderFaceIntervalIso X s` at `interval t`,
followed by `cylinderFaceIntervalIso` of `X.face s` at `t` and by the cylinder
`cylinderFaceFaceIso X s t` of `faceFaceIso X s t` (after the isomorphism `eqToHom` between the
faces of `(X.face s).cylinder` at the image of `interval t` under the map of indices of
`cylinderFaceIntervalIso X s` and at `interval t`). -/
@[reassoc]
theorem faceFaceIso_comp_cylinderFaceIntervalIso :
    X.cylinder.faceFaceIso (interval s : X.CylinderIdx)
        ⟨interval t, interval_le_interval_iff.mpr ht⟩ ≫ cylinderFaceIntervalIso X t =
      (cylinderFaceIntervalIso X s).face ⟨interval t, interval_le_interval_iff.mpr ht⟩ ≫
        eqToHom (congrArg (X.face s).cylinder.face
          (cylinderFaceIntervalIso_idxIso_apply_interval (interval_le_interval_iff.mpr ht))) ≫
        cylinderFaceIntervalIso (X.face s) ⟨t, ht⟩ ≫ X.cylinderFaceFaceIso s ⟨t, ht⟩ := by
  -- `simp` does not find the indices of the faces in these lemmas by unification, so they are
  -- given.
  refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext (Subtype.ext ?_) ?_ <;>
    simp [faceFaceIso_apply_coe X.cylinder (interval s) ⟨interval t, _⟩ p,
      fst_cylinderFaceFaceIso_apply_coe X s ⟨t, ht⟩, snd_cylinderFaceFaceIso_apply X s ⟨t, ht⟩,
      cylinderFaceIntervalIso_apply_fst_coe (X := X.face s) (s := ⟨t, ht⟩),
      cylinderFaceIntervalIso_apply_snd (X := X.face s) (s := ⟨t, ht⟩),
      eqToHom_face_apply_coe (X := (X.face s).cylinder)
        (cylinderFaceIntervalIso_idxIso_apply_interval (interval_le_interval_iff.mpr ht)),
      Iso.face_apply_coe (cylinderFaceIntervalIso X s)
        ⟨interval t, interval_le_interval_iff.mpr ht⟩ p]

end FaceFace

end PLCell

end SymplecticGeometry

end
