/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.ToPLCell

/-!
# Restricting a PL triangulation of a cell to a face

A PL triangulation `T` of a cell `X` (`SymplecticGeometry.PLCell.PLTriangulation`) restricts to a
PL triangulation `T.face s` of each face `X.face s`
(`SymplecticGeometry.PLCell.PLTriangulation.face`). Its triangulation is the restriction of that
of `T` to the subcomplex of `s` (`SymplecticGeometry.OrderedTriangulation.restrict`), whose
polyhedron is the closed stratum of `s`, the underlying space of the face. The subcomplex of a
stratum `t ≤ s` is the subcomplex of `t` in `T`, on the vertices of the subcomplex of `s`. These
are the triangulation and subcomplexes of the face at `s` (`SymplecticGeometry.PLCell.face`) of
the cell `T.toPLCell` triangulated by `T`, and the definition takes them from there, so that the
lemmas about faces of cells give those about `T.face s`.

The identity of the face is piecewise linear from the triangulation of the face to that of
`T.face s`, as the restriction of the piecewise-linear homeomorphism `T.toPLHomeomorph`
(`SymplecticGeometry.OrderedTriangulation.PLHomeomorph.restrict`); this is
`SymplecticGeometry.PLCell.PLTriangulation.face_toPLHomeomorph`.

The restriction of the triangulation of the cell is the triangulation of the face
(`SymplecticGeometry.PLCell.PLTriangulation.refl_face`). At the greatest stratum, the face is the
whole cell, and the inclusion of its underlying space is the isomorphism of cells
`T.toPLCell.faceTopIso`, a piecewise-linear homeomorphism from the triangulation of `T.face ⊤` to
that of `T`; `SymplecticGeometry.PLCell.PLTriangulation.faceTopIso_trans_toPLHomeomorph` relates
it to `X.faceTopIso`.

The stratum of a vertex of `T.face s` is its stratum in `T`
(`SymplecticGeometry.PLCell.PLTriangulation.coe_vertexStratum_face`), so the restriction of a
chain-stratified PL triangulation to a face is chain-stratified
(`SymplecticGeometry.PLCell.PLTriangulation.IsChainStratified.face`).

A PL triangulation `A` of the face at `s` and a PL triangulation `B` of the face at a stratum
`t ≤ s` are compatible on that face
(`SymplecticGeometry.PLCell.PLTriangulation.CompatibleOnFace`) when some equivalence from the
vertices of `A.face t` to those of `B` realizes `PLCell.faceFaceIso` in barycentric coordinates
(`SymplecticGeometry.OrderedTriangulation.Realizes`). This is
the hypothesis on the face triangulations in Pardon's construction of a triangulation of the
boundary of a cell.

## Main definitions

* `SymplecticGeometry.PLCell.PLTriangulation.face`: the restriction of a PL triangulation of a
  cell to a face.
* `SymplecticGeometry.PLCell.PLTriangulation.toPLCellFaceIso`: the isomorphism, whose map is the
  identity, from the face at `s` of the cell triangulated by `T` to the face of `X` at `s`, the
  inverse of `(T.face s).isoToPLCell`.
* `SymplecticGeometry.PLCell.PLTriangulation.CompatibleOnFace`: the existence of an equivalence
  of vertices from `A.face t` to `B` that realizes `PLCell.faceFaceIso`.

## Main results

* `SymplecticGeometry.PLCell.PLTriangulation.face_triangulation`,
  `SymplecticGeometry.PLCell.PLTriangulation.face_subcomplex`,
  `SymplecticGeometry.PLCell.PLTriangulation.mem_face_subcomplex_iff`: the triangulation and the
  stratum subcomplexes of the restriction.
* `SymplecticGeometry.PLCell.PLTriangulation.face_toPLHomeomorph`: the identity of the face, from
  its triangulation to the restriction, is the restriction of the identity of the cell.
* `SymplecticGeometry.PLCell.PLTriangulation.refl_face`: the restriction of the triangulation of
  a cell to a face is the triangulation of the face.
* `SymplecticGeometry.PLCell.PLTriangulation.isPLMap_face_val`,
  `SymplecticGeometry.PLCell.PLTriangulation.isPLMap_face_iff`: the inclusion of a face is
  piecewise linear from the restriction of `T` to `T`, and a map into the face is piecewise
  linear into the restriction exactly when its composite with the inclusion is piecewise linear
  into `T`.
* `SymplecticGeometry.PLCell.PLTriangulation.faceTopIso_trans_toPLHomeomorph`: at the greatest
  stratum, `X.faceTopIso` followed by `T.toPLHomeomorph` is the identity of the face followed by
  `T.toPLCell.faceTopIso`.
* `SymplecticGeometry.PLCell.PLTriangulation.coe_vertexStratum_face`,
  `SymplecticGeometry.PLCell.PLTriangulation.IsChainStratified.face`: the stratum of a vertex of
  the restriction is its stratum in `T`, and the restriction of a chain-stratified PL
  triangulation is chain-stratified.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open Set

namespace SymplecticGeometry

namespace PLCell

namespace PLTriangulation

universe u

variable {X : PLCell.{u}} (T : X.PLTriangulation) (s : X.Idx)

/-- The **restriction of a PL triangulation** `T` of a cell `X` to the face of `X` at `s`: the
restriction of the triangulation of `T` to the subcomplex of `s`, whose polyhedron is the closed
stratum of `s`, with, for each stratum `t ≤ s`, the subcomplex of `t` in `T` on the vertices of the
subcomplex of `s`. These are the triangulation and the subcomplexes of the face at `s` of the cell
`T.toPLCell`. The body is exposed so that its triangulation and subcomplexes are these by
definition. -/
@[expose]
def face : (X.face s).PLTriangulation where
  triangulation := (T.toPLCell.face s).triangulation
  isPLMap_id := (T.toPLCell.isPLMap_face_iff (s := s)).mpr
    (T.isPLMap_id.comp (X.isPLMap_face_val (s := s)))
  subcomplex := (T.toPLCell.face s).subcomplex
  subcomplex_le := (T.toPLCell.face s).subcomplex_le
  stratum_le_iff := (T.toPLCell.face s).stratum_le_iff

/-- The triangulation of the restriction of `T` to the face at `s` is the restriction of the
triangulation of `T` to the subcomplex of `s`. -/
theorem face_triangulation :
    (T.face s).triangulation = T.triangulation.restrict (T.subcomplex s) (T.subcomplex_le s)
      (X.stratum ⁻¹' Iic s) (T.preimage_Iic s) :=
  (rfl)

/-- The subcomplex of the stratum `t` in the restriction of `T` to the face at `s` is the
subcomplex of `t` in `T`, on the vertices of the subcomplex of `s`. -/
theorem face_subcomplex (t : (X.face s).Idx) :
    (T.face s).subcomplex t = (T.subcomplex t.val).restrict (T.subcomplex s).vertices :=
  (rfl)

/-- A set of vertices of the restriction of `T` to the face at `s` lies in the subcomplex of the
stratum `t` exactly when, as a set of vertices of `T`, it lies in the subcomplex of `t` in `T`. -/
@[simp]
theorem mem_face_subcomplex_iff (t : (X.face s).Idx) (σ : Finset (T.subcomplex s).vertices) :
    σ ∈ (T.face s).subcomplex t ↔
      σ.map (Function.Embedding.subtype _) ∈ T.subcomplex t.val :=
  T.toPLCell.faceVertexEmb_def (s := s) ▸ T.toPLCell.mem_face_subcomplex_iff t σ

/-- A set of vertices of the restriction of `T` to the face at `s` is a face of its triangulating
complex exactly when, as a set of vertices of `T`, it lies in the subcomplex of `s`. -/
theorem mem_face_triangulation_K_iff (σ : Finset (T.subcomplex s).vertices) :
    σ ∈ (T.face s).triangulation.K ↔
      σ.map (Function.Embedding.subtype _) ∈ T.subcomplex s :=
  T.toPLCell.faceVertexEmb_def (s := s) ▸ T.toPLCell.mem_face_triangulation_K_iff σ

/-- The identity of the face at `s`, as a piecewise-linear homeomorphism from the triangulation
of the face to the restriction of `T`, is the restriction of the identity of the cell, from the
triangulation of `X` to that of `T`. -/
theorem face_toPLHomeomorph :
    (T.face s).toPLHomeomorph = T.toPLHomeomorph.restrict (X.subcomplex_le s) (X.preimage_Iic s)
      (T.subcomplex_le s) (T.preimage_Iic s) (fun x => by simp) :=
  DFunLike.coe_injective <| (T.face s).coe_toPLHomeomorph.trans <|
    funext fun x => Subtype.ext <|
      ((OrderedTriangulation.PLHomeomorph.coe_restrict_apply (x := x) ..).trans
        (congrFun T.coe_toPLHomeomorph x.val)).symm

/-- The inclusion of the face at `s` into `X` is piecewise linear from the restriction of `T` to
`T`. -/
theorem isPLMap_face_val :
    (T.face s).triangulation.IsPLMap T.triangulation (Subtype.val : X.face s → X) :=
  T.toPLCell.isPLMap_face_val (s := s)

/-- A map into the face at `s` is piecewise linear into the restriction of `T` exactly when its
composite with the inclusion of the face into `X` is piecewise linear into `T`. -/
theorem isPLMap_face_iff {N : Type*} [TopologicalSpace N] {r : OrderedTriangulation N}
    {f : N → X.face s} :
    r.IsPLMap (T.face s).triangulation f ↔ r.IsPLMap T.triangulation (Subtype.val ∘ f) :=
  T.toPLCell.isPLMap_face_iff (s := s)

variable (X) in
/-- The restriction of the triangulation of a cell to the face at `s` is the triangulation of
the face. -/
@[simp]
theorem refl_face : (refl X).face s = refl (X.face s) :=
  OrderedTriangulation.StratifiedPLTriangulation.ext <|
    ((refl X).face_triangulation s).trans (X.face_triangulation (s := s)).symm

/-- The identity of `X`, as a piecewise-linear homeomorphism from the triangulation of `X` to
that of `T`, read through the inclusion of the face at the greatest stratum: the isomorphism
`X.faceTopIso`, followed by it, is the identity of the face at `⊤` from its triangulation to the
restriction of `T`, followed by the isomorphism `T.toPLCell.faceTopIso`, the inclusion of the face
into `X` from the restriction of `T` to `T`. -/
theorem faceTopIso_trans_toPLHomeomorph :
    X.faceTopIso.toPLHomeomorph.trans T.toPLHomeomorph =
      (T.face ⊤).toPLHomeomorph.trans T.toPLCell.faceTopIso.toPLHomeomorph :=
  DFunLike.coe_injective <| funext fun x => by
    refine (OrderedTriangulation.PLHomeomorph.trans_apply _ _ x).trans
      (Eq.trans ?_ (OrderedTriangulation.PLHomeomorph.trans_apply _ _ x).symm)
    simp only [Iso.coe_toPLHomeomorph, coe_faceTopIso,
      OrderedTriangulation.StratifiedPLTriangulation.coe_toPLHomeomorph, id]
    -- `simp` does not rewrite the last map, whose domain is `T.toPLCell.face ⊤` rather than
    -- `T.face ⊤`; the two are equal by the definition of `face`.
    exact ((congrFun (Iso.coe_toPLHomeomorph T.toPLCell.faceTopIso) x).trans
      (congrFun T.toPLCell.coe_faceTopIso x)).symm

/-- The isomorphism from the face at `s` of the cell triangulated by a PL triangulation `T` of `X`
to the face of `X` at `s`: the inverse of `(T.face s).isoToPLCell`, whose domain
`(T.face s).toPLCell` is `T.toPLCell.face s` by the definition of `face`. Its map of points is the
identity (`toPLCellFaceIso_apply_coe`), and so is its map of strata
(`toPLCellFaceIso_idxIso_apply_coe`). -/
def toPLCellFaceIso : T.toPLCell.face s ⟶ X.face s :=
  (CategoryTheory.inv (T.face s).isoToPLCell : (T.face s).toPLCell ⟶ X.face s)

theorem toPLCellFaceIso_def :
    T.toPLCellFaceIso s =
      (CategoryTheory.inv (T.face s).isoToPLCell : (T.face s).toPLCell ⟶ X.face s) :=
  (rfl)

/-- The isomorphism from the face at `s` of the cell triangulated by a PL triangulation of `X` to
the face of `X` at `s` maps a point to itself. -/
@[simp]
theorem toPLCellFaceIso_apply_coe (x : T.toPLCell.face s) :
    (T.toPLCellFaceIso s x).val = x.val := by
  rw [toPLCellFaceIso_def]
  exact congrArg Subtype.val (inv_isoToPLCell_apply (T.face s) x)

/-- The isomorphism from the face at `s` of the cell triangulated by a PL triangulation of `X` to
the face of `X` at `s` maps each stratum of the face to the stratum of `X.face s` of the same
index. -/
@[simp]
theorem toPLCellFaceIso_idxIso_apply_coe (t : (T.toPLCell.face s).Idx) :
    (Iso.idxIso (T.toPLCellFaceIso s) t).val = t.val := by
  rw [toPLCellFaceIso_def, inv_idxIso, isoToPLCell_idxIso, OrderIso.symm_refl]
  -- `rw [OrderIso.refl_apply]` fails: `t` has the type `(T.toPLCell.face s).Idx`, which is
  -- `(X.face s).Idx` only by unfolding the definitions of `face` and `toPLCell`.
  exact congrArg Subtype.val (OrderIso.refl_apply (α := (X.face s).Idx) t)

/-! ### Chain-stratified triangulations -/

open OrderedTriangulation.StratifiedPLTriangulation

/-- The stratum of a vertex `v` of the restriction of `T` to the face at `s` is the stratum of `v`
in `T`. -/
@[simp]
theorem coe_vertexStratum_face (v : (T.subcomplex s).vertices) :
    ((T.face s).vertexStratum v).val = T.vertexStratum v.val := by
  have hx := T.triangulation.map_support_restrict_e_symm (T.subcomplex_le s) (T.preimage_Iic s)
    ((T.face s).triangulation.e (AbstractSimplicialComplex.vertex (T.face s).triangulation.K v))
  have hy : (T.triangulation.restrict (T.subcomplex s) (T.subcomplex_le s) (X.stratum ⁻¹' Iic s)
      (T.preimage_Iic s)).e.symm ((T.face s).triangulation.e
        (AbstractSimplicialComplex.vertex (T.face s).triangulation.K v)) =
      AbstractSimplicialComplex.vertex (T.face s).triangulation.K v :=
    (T.face s).triangulation.e.symm_apply_apply _
  rw [hy] at hx
  rw [(T.face s).vertexStratum_def v, face_stratum]
  refine (T.vertexStratum_eq_of_support_eq (hx.symm.trans ?_)).symm
  -- `support_vertex` is stated for the realization of `(T.face s).triangulation.K`, and the
  -- goal reads it as that of the restricted complex; the two are the same by `face_triangulation`.
  exact (congrArg (Finset.map _) (AbstractSimplicialComplex.support_vertex _ v)).trans
    (Finset.map_singleton _ _)

/-- The restriction of a chain-stratified PL triangulation of a cell to a face is
chain-stratified. -/
theorem IsChainStratified.face {T : X.PLTriangulation} (hT : T.IsChainStratified) :
    (T.face s).IsChainStratified := by
  rw [isChainStratified_iff_exists_mem_subcomplex] at hT ⊢
  intro σ hσ
  obtain ⟨w, hw, hσw⟩ :=
    hT _ (T.subcomplex_le s ((T.mem_face_triangulation_K_iff s σ).mp hσ))
  obtain ⟨w, hw', rfl⟩ := Finset.mem_map.mp hw
  refine ⟨w, hw', (T.mem_face_subcomplex_iff s _ σ).mpr ?_⟩
  rw [T.coe_vertexStratum_face s w]
  exact hσw

/-! ### Compatibility on a face of a face -/

variable {s}

/-- A PL triangulation `A` of the face of `X` at `s` is **compatible on the face** at `t` with a
PL triangulation `B` of the face of `X` at `t` when some equivalence from the vertices of
`A.face t` to those of `B` realizes the identification `X.faceFaceIso s t` in barycentric
coordinates (`OrderedTriangulation.Realizes`). -/
def CompatibleOnFace (A : (X.face s).PLTriangulation) (t : (X.face s).Idx)
    (B : (X.face t.val).PLTriangulation) : Prop :=
  ∃ ψ : (A.face t).triangulation.ι ≃ B.triangulation.ι,
    (A.face t).triangulation.Realizes B.triangulation ψ (X.faceFaceIso s t)

/-- `A` is compatible on the face at `t` with `B` when some equivalence of vertices from
`A.face t` to `B` realizes `X.faceFaceIso s t`. -/
theorem compatibleOnFace_iff {A : (X.face s).PLTriangulation} {t : (X.face s).Idx}
    {B : (X.face t.val).PLTriangulation} :
    A.CompatibleOnFace t B ↔
      ∃ ψ : (A.face t).triangulation.ι ≃ B.triangulation.ι,
        (A.face t).triangulation.Realizes B.triangulation ψ (X.faceFaceIso s t) :=
  Iff.rfl

end PLTriangulation

end PLCell

end SymplecticGeometry

end
