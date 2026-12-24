/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Basic
import SymplecticGeometry.Geometry.Convex.ConvexSpace.Topology

/-!
# The face of the cylinder at the end `s × {0}`

The face of the cylinder `X.cylinder` of a cell at the stratum `CylinderIdx.atZero s` is the end
`X_s × {0}` of the cylinder over the face `X_s` of `X` at `s`, so it is isomorphic to `X.face s`
(`SymplecticGeometry.PLCell.cylinderFaceAtZeroIso`). The map of points sends `(x, 0)` to `x`, and
its inverse is the end at `0` of the cylinder (`SymplecticGeometry.PLCell.cylinderAtZero`). The
map of indices sends `atZero t` to `t`, since the strata of the cylinder below `s × {0}` are the
strata `t × {0}` with `t ≤ s`. The isomorphism is piecewise linear because, followed by the
inclusion of the face of `X`, it is the first projection restricted to the face of the cylinder.
In barycentric coordinates it is the realization of the map of vertices `(a, 0) ↦ a`
(`SymplecticGeometry.PLCell.cylinderFaceAtZeroVertexEmb`), as the isomorphism
`SymplecticGeometry.PLCell.faceProdIso` of the face of a product with the product of faces is the
realization of the splitting of vertices into their coordinates.

These isomorphisms are compatible with faces of faces
(`SymplecticGeometry.PLCell.cylinderFaceAtZeroIso_face`): for `t ≤ s`, the face at `atZero t` of
the face of the cylinder at `atZero s` is identified with `X.face t` in the same way through the
face of the cylinder at `atZero t` and through the face of `X` at `s`. This is one of the faces of
`X × [0, 1]` in Pardon's description of the faces of a cylinder [Pardon2016, §8.7.1, in the
proof of Lemma 8.7.7].

## Main definitions

* `SymplecticGeometry.PLCell.cylinderFaceAtZeroVertexEmb`: the map of vertices `(a, 0) ↦ a` from
  the face of the cylinder at `atZero s` to the face of `X` at `s`.
* `SymplecticGeometry.PLCell.cylinderFaceAtZeroIso`: the face of the cylinder at `atZero s` is
  isomorphic to the face of `X` at `s`.

## Main results

* `SymplecticGeometry.PLCell.face_e_symm_cylinderFaceAtZeroIso_val`: in barycentric coordinates,
  the isomorphism is the realization of `cylinderFaceAtZeroVertexEmb`, which is strictly
  increasing (`SymplecticGeometry.PLCell.strictMono_cylinderFaceAtZeroVertexEmb`).
* `SymplecticGeometry.PLCell.cylinderFaceAtZeroIso_face`: the compatibility of these
  isomorphisms with `SymplecticGeometry.PLCell.faceFaceIso`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
  and the proof of Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

universe u

open CategoryTheory Set

namespace SymplecticGeometry

namespace PLCell

open CylinderIdx PreAbstractSimplicialComplex

variable {X : PLCell.{u}}

variable (X)

/-- The map of vertices `(a, 0) ↦ a` from the face of the cylinder of `X` at `atZero s` to the
face of `X` at `s`: the subcomplex of `s × {0}` is the copy `a ↦ (a, 0)` of the subcomplex of
`s`. -/
def cylinderFaceAtZeroVertexEmb (s : X.Idx) :
    (X.cylinder.face (atZero s : X.CylinderIdx)).triangulation.ι ↪
      (X.face s).triangulation.ι where
  toFun v := ⟨(ofLex v.val).1,
    mem_vertices.mpr
      (singleton_mem_cylinder_subcomplex_atZero_iff.mp (mem_vertices.mp v.property)).1⟩
  -- The second coordinate of a vertex of the subcomplex of `s × {0}` is `0`.
  inj' v w h := Subtype.ext (ofLex.injective (Prod.ext (congrArg Subtype.val h)
    ((singleton_mem_cylinder_subcomplex_atZero_iff.mp (mem_vertices.mp v.property)).2.trans
      (singleton_mem_cylinder_subcomplex_atZero_iff.mp (mem_vertices.mp w.property)).2.symm)))

variable {X}

/-- The map of vertices from the face of the cylinder at `atZero s` to the face of `X` at `s`
sends a vertex `(a, 0)` to `a`. -/
@[simp]
theorem cylinderFaceAtZeroVertexEmb_apply_coe {s : X.Idx}
    (v : (X.cylinder.face (atZero s : X.CylinderIdx)).triangulation.ι) :
    (X.cylinderFaceAtZeroVertexEmb s v).val = (ofLex v.val).1 :=
  (rfl)

/-- The map of vertices `(a, 0) ↦ a` from the face of the cylinder at `atZero s` to the face of
`X` at `s` is strictly increasing: the vertices of the face of the cylinder are ordered
lexicographically, and their second coordinates are all `0`. -/
theorem strictMono_cylinderFaceAtZeroVertexEmb (s : X.Idx) :
    StrictMono (X.cylinderFaceAtZeroVertexEmb s) := by
  intro v w h
  have hvw : v.val < w.val := Subtype.coe_lt_coe.mpr h
  rw [Prod.Lex.lt_iff,
    (singleton_mem_cylinder_subcomplex_atZero_iff.mp (mem_vertices.mp v.property)).2,
    (singleton_mem_cylinder_subcomplex_atZero_iff.mp (mem_vertices.mp w.property)).2] at hvw
  refine Subtype.coe_lt_coe.mp ?_
  rw [cylinderFaceAtZeroVertexEmb_apply_coe, cylinderFaceAtZeroVertexEmb_apply_coe]
  exact hvw.resolve_right fun h' ↦ lt_irrefl _ h'.2

/-- The map of vertices from the face of the cylinder at `atZero s` to the face of `X` at `s`,
followed by the inclusion of the vertices of the face of `X`, is the inclusion of the vertices of
the face of the cylinder followed by the first coordinate. -/
theorem faceVertexEmb_comp_cylinderFaceAtZeroVertexEmb (s : X.Idx) :
    X.faceVertexEmb s ∘ X.cylinderFaceAtZeroVertexEmb s =
      (fun q => (ofLex q).1) ∘ X.cylinder.faceVertexEmb (atZero s : X.CylinderIdx) :=
  funext fun v => (faceVertexEmb_apply _).trans
    ((cylinderFaceAtZeroVertexEmb_apply_coe v).trans
      (congrArg (fun q => (ofLex q).1) (faceVertexEmb_apply v).symm))

/-- A point of the face of the cylinder at `atZero s` is of the form `(x, 0)`: its second
coordinate is the vertex `0` of `Δ¹`. -/
theorem snd_val_eq_of_mem_cylinder_face_atZero {s : X.Idx}
    (p : X.cylinder.face (atZero s : X.CylinderIdx)) :
    p.val.2 = Convexity.StdSimplex.single 0 :=
  Convexity.StdSimplex.support_weights_eq_singleton.mp
    (p.val.2.support_weights_eq_singleton_zero_iff.mpr
      (cylinderStratum_le_atZero_iff.mp p.property).1)

/-- The first coordinate of a point of the face of the cylinder at `atZero s` lies in the closed
stratum of `s`. -/
theorem stratum_fst_val_le_of_mem_cylinder_face_atZero {s : X.Idx}
    (p : X.cylinder.face (atZero s : X.CylinderIdx)) : X.stratum p.val.1 ≤ s :=
  (cylinderStratum_le_atZero_iff.mp p.property).2

variable (X)

/-- The face of the cylinder of `X` at `atZero s`, the end `X_s × {0}`, is isomorphic to the face
of `X` at `s`: the map of points sends `(x, 0)` to `x`, and the map of indices sends `atZero t`
to `t`. -/
def cylinderFaceAtZeroIso (s : X.Idx) :
    X.cylinder.face (atZero s : X.CylinderIdx) ⟶ X.face s where
  toPLHomeomorph :=
    { toHomeomorph :=
        { toFun p := ⟨p.val.1, stratum_fst_val_le_of_mem_cylinder_face_atZero p⟩
          invFun x := ⟨X.cylinderAtZero x.val, by simpa using x.property⟩
          left_inv p := Subtype.ext (Prod.ext (fst_cylinderAtZero _)
            ((snd_cylinderAtZero _).trans (snd_val_eq_of_mem_cylinder_face_atZero p).symm))
          right_inv x := Subtype.ext (fst_cylinderAtZero x.val)
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      isPLMap := isPLMap_face_iff.mpr <|
        (OrderedTriangulation.isPLMap_fst _ _).comp isPLMap_face_val }
  idxIso :=
    { toFun
        | ⟨atZero t, h⟩ => ⟨t, atZero_le_atZero_iff.mp h⟩
        | ⟨interval _, h⟩ => absurd h not_interval_le_atZero
        | ⟨atOne _, h⟩ => absurd h not_atOne_le_atZero
      invFun t := ⟨atZero t.val, atZero_le_atZero_iff.mpr t.property⟩
      left_inv
        | ⟨atZero _, _⟩ => rfl
        | ⟨interval _, h⟩ => absurd h not_interval_le_atZero
        | ⟨atOne _, h⟩ => absurd h not_atOne_le_atZero
      right_inv _ := rfl
      map_rel_iff' {a b} := by
        obtain ⟨a | a | a, ha⟩ := a <;> obtain ⟨b | b | b, hb⟩ := b <;>
          first
          | exact absurd ha not_interval_le_atZero
          | exact absurd ha not_atOne_le_atZero
          | exact absurd hb not_interval_le_atZero
          | exact absurd hb not_atOne_le_atZero
          | exact Subtype.coe_le_coe.symm.trans atZero_le_atZero_iff.symm }
  stratum_apply' p := by
    obtain ⟨⟨x, w⟩, hp⟩ := p
    obtain rfl : w = Convexity.StdSimplex.single 0 :=
      snd_val_eq_of_mem_cylinder_face_atZero ⟨_, hp⟩
    -- The stratum of `(x, 0)` in the face of the cylinder is `atZero` of the stratum of `x`.
    have h : (X.cylinder.face (atZero s : X.CylinderIdx)).stratum ⟨_, hp⟩ =
        ⟨atZero (X.stratum x), atZero_le_atZero_iff.mpr
          (stratum_fst_val_le_of_mem_cylinder_face_atZero ⟨_, hp⟩)⟩ :=
      Subtype.ext ((face_stratum _).trans
        ((congrArg X.cylinderStratum (cylinderAtZero_def x).symm).trans
          (cylinderStratum_cylinderAtZero x)))
    rw [h]
    rfl

variable {X}

/-- The isomorphism from the face of the cylinder at `atZero s` to the face of `X` at `s` sends a
point `(x, 0)` to `x`. -/
@[simp]
theorem cylinderFaceAtZeroIso_apply_coe {s : X.Idx}
    (p : X.cylinder.face (atZero s : X.CylinderIdx)) :
    (X.cylinderFaceAtZeroIso s p).val = p.val.1 :=
  (rfl)

/-- The inverse of the isomorphism from the face of the cylinder at `atZero s` to the face of `X`
at `s` sends a point `x` to `(x, 0)`. -/
@[simp]
theorem inv_cylinderFaceAtZeroIso_apply_coe {s : X.Idx} (x : X.face s) :
    (inv (X.cylinderFaceAtZeroIso s) x).val = X.cylinderAtZero x.val := by
  have h := congrArg Subtype.val (IsIso.inv_hom_id_apply (X.cylinderFaceAtZeroIso s) x)
  rw [cylinderFaceAtZeroIso_apply_coe] at h
  exact Prod.ext (h.trans (fst_cylinderAtZero _).symm)
    ((snd_val_eq_of_mem_cylinder_face_atZero _).trans (snd_cylinderAtZero _).symm)

example {s : X.Idx} (p : X.cylinder.face (atZero s : X.CylinderIdx)) :
    (X.cylinderFaceAtZeroIso s p).val = p.val.1 := by
  simp

example {s : X.Idx} (x : X.face s) :
    (inv (X.cylinderFaceAtZeroIso s) x).val = X.cylinderAtZero x.val := by
  simp

/-- In barycentric coordinates, the isomorphism from the face of the cylinder at `atZero s` to the
face of `X` at `s` is the realization of the map of vertices `cylinderFaceAtZeroVertexEmb`: the
coordinates of the image of a point are those of the point, pushed forward along it. -/
theorem face_e_symm_cylinderFaceAtZeroIso_val {s : X.Idx}
    (p : X.cylinder.face (atZero s : X.CylinderIdx)) :
    ((X.face s).triangulation.e.symm (X.cylinderFaceAtZeroIso s p)).val =
      Finsupp.mapDomain (X.cylinderFaceAtZeroVertexEmb s)
        ((X.cylinder.face (atZero s : X.CylinderIdx)).triangulation.e.symm p).val := by
  apply Finsupp.mapDomain_injective (X.faceVertexEmb s).injective
  rw [face_e_symm_val, cylinderFaceAtZeroIso_apply_coe,
    cylinder_e_symm_fst_val, ← face_e_symm_val (X := X.cylinder),
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp,
    faceVertexEmb_comp_cylinderFaceAtZeroVertexEmb]

/-- The isomorphism from the face of the cylinder at `atZero s` to the face of `X` at `s` sends
the stratum `atZero t` to `t`. -/
@[simp]
theorem cylinderFaceAtZeroIso_idxIso_apply_mk_coe {s t : X.Idx}
    (h : (atZero t : X.CylinderIdx) ≤ atZero s) :
    ((X.cylinderFaceAtZeroIso s).idxIso
      (⟨atZero t, h⟩ : (X.cylinder.face (atZero s : X.CylinderIdx)).Idx)).val = t :=
  (rfl)

example {s t : X.Idx} (h : (atZero t : X.CylinderIdx) ≤ atZero s) :
    ((X.cylinderFaceAtZeroIso s).idxIso ⟨atZero t, h⟩).val = t := by
  simp

/-- The isomorphism from the face of the cylinder at `atZero s` to the face of `X` at `s` sends
the greatest stratum `atZero s` of the first to the greatest stratum `s` of the second. -/
theorem cylinderFaceAtZeroIso_idxIso_apply_self (s : X.Idx) :
    (X.cylinderFaceAtZeroIso s).idxIso ⟨atZero s, Set.mem_Iic.mpr le_rfl⟩ =
      ⟨s, Set.mem_Iic.mpr le_rfl⟩ :=
  Subtype.ext (cylinderFaceAtZeroIso_idxIso_apply_mk_coe _)

/-- The isomorphism from the face of the cylinder at `atZero s` to the face of `X` at `s` sends a
stratum `u` to the stratum `t` with `u = atZero t`. -/
theorem atZero_cylinderFaceAtZeroIso_idxIso_apply_coe {s : X.Idx}
    (u : (X.cylinder.face (atZero s : X.CylinderIdx)).Idx) :
    (atZero ((X.cylinderFaceAtZeroIso s).idxIso u).val : X.CylinderIdx) = u.val := by
  obtain ⟨u | u | u, h⟩ := u
  · exact absurd h not_interval_le_atZero
  · exact congrArg atZero (cylinderFaceAtZeroIso_idxIso_apply_mk_coe h)
  · exact absurd h not_atOne_le_atZero

/-- The inverse of the map of indices of the isomorphism from the face of the cylinder at
`atZero s` to the face of `X` at `s` sends `t` to `atZero t`. -/
@[simp]
theorem cylinderFaceAtZeroIso_idxIso_symm_apply_coe {s : X.Idx} (t : (X.face s).Idx) :
    ((X.cylinderFaceAtZeroIso s).idxIso.symm t).val = (atZero t.val : X.CylinderIdx) :=
  (rfl)

/-- The isomorphisms of the faces of the cylinder at `atZero s` with the faces of `X` are
compatible with faces of faces: for a stratum `t` of `X.face s`, the face at `atZero t` of the face
of the cylinder at `atZero s`, read through `faceFaceIso` of the cylinder and the isomorphism at
`t`, agrees with the face at `atZero t` of the isomorphism at `s` (`Iso.face`) followed by
`faceFaceIso` of `X`. The isomorphisms `eqToHom` identify the faces at indices that agree only
propositionally. -/
theorem cylinderFaceAtZeroIso_face (s : X.Idx) (t : (X.face s).Idx) :
    X.cylinder.faceFaceIso (atZero s : X.CylinderIdx) ((X.cylinderFaceAtZeroIso s).idxIso.symm t) ≫
        eqToHom (congrArg X.cylinder.face (cylinderFaceAtZeroIso_idxIso_symm_apply_coe t)) ≫
        X.cylinderFaceAtZeroIso t.val =
      Iso.face (X.cylinderFaceAtZeroIso s) ((X.cylinderFaceAtZeroIso s).idxIso.symm t) ≫
        eqToHom (congrArg (X.face s).face ((X.cylinderFaceAtZeroIso s).idxIso.apply_symm_apply t)) ≫
        X.faceFaceIso s t := by
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  simp

end PLCell

end SymplecticGeometry

end
