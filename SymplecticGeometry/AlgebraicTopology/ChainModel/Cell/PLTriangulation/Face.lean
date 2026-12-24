/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Basic

/-!
# Restricting a PL triangulation of a cell to a face

A PL triangulation `T` of a cell `X` (`SymplecticGeometry.PLCell.PLTriangulation`) restricts to a
PL triangulation `T.face s` of each face `X.face s`
(`SymplecticGeometry.PLCell.PLTriangulation.face`). Its triangulation is the restriction of that
of `T` to the subcomplex of `s` (`SymplecticGeometry.OrderedTriangulation.restrict`), whose
polyhedron is the closed stratum of `s`, the underlying space of the face. The subcomplex of a
stratum `t ≤ s` is the subcomplex of `t` in `T`, on the vertices of the subcomplex of `s`; this is
how the face of a cell is built from the cell (`SymplecticGeometry.PLCell.face`), with `T` in
place of the triangulation of `X`.

The identity of the face is piecewise linear from the triangulation of the face to that of
`T.face s`, as the restriction of the piecewise-linear homeomorphism `T.toPLHomeomorph`
(`SymplecticGeometry.OrderedTriangulation.PLHomeomorph.restrict`); this is
`SymplecticGeometry.PLCell.PLTriangulation.toPLHomeomorph_face`.

The restriction of the triangulation of the cell is the triangulation of the face
(`SymplecticGeometry.PLCell.PLTriangulation.refl_face`). At the greatest stratum, the face is the
whole cell, and the inclusion of its underlying space is a piecewise-linear homeomorphism from
the triangulation of `T.face ⊤` to that of `T`
(`SymplecticGeometry.PLCell.PLTriangulation.faceTopPLHomeomorph`), which maps points as the
isomorphism of cells `SymplecticGeometry.PLCell.faceTopIso` does and carries the subcomplex of
each stratum of the face onto that of the same stratum in `T`
(`SymplecticGeometry.PLCell.PLTriangulation.mem_face_subcomplex_iff`).

## Main definitions

* `SymplecticGeometry.PLCell.PLTriangulation.face`: the restriction of a PL triangulation of a
  cell to a face.
* `SymplecticGeometry.PLCell.PLTriangulation.faceTopPLHomeomorph`: the inclusion of the face at
  the greatest stratum, as a piecewise-linear homeomorphism from the restriction of a PL
  triangulation to it to the PL triangulation.

## Main results

* `SymplecticGeometry.PLCell.PLTriangulation.face_triangulation`,
  `SymplecticGeometry.PLCell.PLTriangulation.face_subcomplex`,
  `SymplecticGeometry.PLCell.PLTriangulation.mem_face_subcomplex_iff`: the triangulation and the
  stratum subcomplexes of the restriction.
* `SymplecticGeometry.PLCell.PLTriangulation.toPLHomeomorph_face`: the identity of the face, from
  its triangulation to the restriction, is the restriction of the identity of the cell.
* `SymplecticGeometry.PLCell.PLTriangulation.refl_face`: the restriction of the triangulation of
  a cell to a face is the triangulation of the face.
* `SymplecticGeometry.PLCell.PLTriangulation.isPLMap_face_val`,
  `SymplecticGeometry.PLCell.PLTriangulation.isPLMap_face_iff`: the inclusion of a face is
  piecewise linear from the restriction of `T` to `T`, and a map into the face is piecewise
  linear into the restriction exactly when its composite with the inclusion is piecewise linear
  into `T`.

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
subcomplex of `s`. The body is exposed so that its triangulation and subcomplexes are these by
definition. -/
@[expose]
def face : (X.face s).PLTriangulation where
  triangulation := T.triangulation.restrict (T.subcomplex s) (T.subcomplex_le s)
    (X.stratum ⁻¹' Iic s) (T.preimage_Iic s)
  isPLMap_id := by
    -- The restriction of `T.toPLHomeomorph` maps each point to itself.
    have h := (T.toPLHomeomorph.restrict (X.subcomplex_le s) (X.preimage_Iic s)
      (T.subcomplex_le s) (T.preimage_Iic s) fun x => by simp).isPLMap_coe
    have hid : ⇑(T.toPLHomeomorph.restrict (X.subcomplex_le s) (X.preimage_Iic s)
        (T.subcomplex_le s) (T.preimage_Iic s) fun x => by simp) = id :=
      funext fun x => Subtype.ext (by simp)
    rwa [hid] at h
  subcomplex t := (T.subcomplex t.val).restrict (T.subcomplex s).vertices
  subcomplex_le t σ hσ :=
    (OrderedTriangulation.mem_restrict_K_iff _ _ _ σ).mpr <| T.subcomplex_mono t.property <|
      (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).mp hσ
  stratum_le_iff x t := by
    refine Subtype.coe_le_coe.symm.trans <|
      (T.stratum_le_iff_support_mem (Subtype.val x) t.val).trans ?_
    refine Iff.trans ?_ AbstractSimplicialComplex.mem_realizationPolyhedron.symm
    rw [← T.triangulation.map_support_restrict_e_symm (T.subcomplex_le s)
        (A := X.stratum ⁻¹' Iic s) (T.preimage_Iic s) x]
    exact (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ _).symm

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
  PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ _

/-- A set of vertices of the restriction of `T` to the face at `s` is a face of its triangulating
complex exactly when, as a set of vertices of `T`, it lies in the subcomplex of `s`. -/
theorem mem_face_triangulation_K_iff (σ : Finset (T.subcomplex s).vertices) :
    σ ∈ (T.face s).triangulation.K ↔
      σ.map (Function.Embedding.subtype _) ∈ T.subcomplex s :=
  OrderedTriangulation.mem_restrict_K_iff _ (T.subcomplex_le s) (T.preimage_Iic s) σ

/-- The identity of the face at `s`, as a piecewise-linear homeomorphism from the triangulation
of the face to the restriction of `T`, is the restriction of the identity of the cell, from the
triangulation of `X` to that of `T`. -/
theorem toPLHomeomorph_face :
    (T.face s).toPLHomeomorph = T.toPLHomeomorph.restrict (X.subcomplex_le s) (X.preimage_Iic s)
      (T.subcomplex_le s) (T.preimage_Iic s) (fun x => by simp) :=
  DFunLike.coe_injective <| (coe_toPLHomeomorph _).trans <|
    funext fun x => Subtype.ext <|
      ((OrderedTriangulation.PLHomeomorph.coe_restrict_apply (x := x) ..).trans
        (congrFun T.coe_toPLHomeomorph x.val)).symm

/-- The inclusion of the face at `s` into `X` is piecewise linear from the restriction of `T` to
`T`. -/
theorem isPLMap_face_val :
    (T.face s).triangulation.IsPLMap T.triangulation (Subtype.val : X.face s → X) :=
  T.face_triangulation s ▸
    T.triangulation.isPLMap_restrict_val (T.subcomplex_le s) (T.preimage_Iic s)

/-- A map into the face at `s` is piecewise linear into the restriction of `T` exactly when its
composite with the inclusion of the face into `X` is piecewise linear into `T`. -/
theorem isPLMap_face_iff {N : Type*} [TopologicalSpace N] {r : OrderedTriangulation N}
    {f : N → X.face s} :
    r.IsPLMap (T.face s).triangulation f ↔ r.IsPLMap T.triangulation (Subtype.val ∘ f) :=
  T.face_triangulation s ▸
    T.triangulation.isPLMap_restrict_right_iff (T.subcomplex_le s) (T.preimage_Iic s)

variable (X) in
/-- The restriction of the triangulation of a cell to the face at `s` is the triangulation of
the face. -/
@[simp]
theorem refl_face : (refl X).face s = refl (X.face s) :=
  ext <| ((refl X).face_triangulation s).trans (X.face_triangulation (s := s)).symm

/-- The inclusion of the face of `X` at its greatest stratum, which is all of `X`, as a
piecewise-linear homeomorphism from the restriction of `T` to that face to `T`. It maps points as
`X.faceTopIso` does (`SymplecticGeometry.PLCell.PLTriangulation.coe_faceTopPLHomeomorph`). -/
def faceTopPLHomeomorph :
    OrderedTriangulation.PLHomeomorph (T.face ⊤).triangulation T.triangulation where
  toHomeomorph := (Homeomorph.setCongr (by rw [Iic_top, preimage_univ])).trans
    (Homeomorph.Set.univ X)
  isPLMap := T.isPLMap_face_val ⊤

@[simp]
theorem coe_faceTopPLHomeomorph : ⇑T.faceTopPLHomeomorph = Subtype.val :=
  (rfl)

/-- The identity of `X`, as a piecewise-linear homeomorphism from the triangulation of `X` to
that of `T`, read through the inclusion of the face at the greatest stratum: the isomorphism
`X.faceTopIso`, followed by it, is the identity of the face at `⊤` from its triangulation to the
restriction of `T`, followed by `T.faceTopPLHomeomorph`. -/
theorem faceTopIso_trans_toPLHomeomorph :
    X.faceTopIso.toPLHomeomorph.trans T.toPLHomeomorph =
      (T.face ⊤).toPLHomeomorph.trans T.faceTopPLHomeomorph :=
  DFunLike.coe_injective <| funext fun x => by
    simp [Iso.coe_toPLHomeomorph]

end PLTriangulation

end PLCell

end SymplecticGeometry

end
