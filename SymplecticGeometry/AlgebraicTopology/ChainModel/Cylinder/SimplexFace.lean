/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtZero
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceInterval.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Simplex
import SymplecticGeometry.Data.Finset.Sort

/-!
# The faces of the cylinder on a standard simplex, and their faces

Every face of the cylinder `(PLCell.simplex n).cylinder` is identified with a standard simplex or
with the cylinder on a standard simplex:

* the face at `V × {0}` with `PLCell.simplex (V.card - 1)`, through
  `SymplecticGeometry.PLCell.cylinderFaceAtZeroSimplexIso V`, which is
  `SymplecticGeometry.PLCell.cylinderFaceAtZeroIso V` followed by
  `SymplecticGeometry.PLCell.simplexFaceIso n V`;
* the face at `σ × {1}` with `PLCell.simplex (σ.card - 1)`, through
  `SymplecticGeometry.PLCell.cylinderFaceAtOneSimplexIso σ`;
* the face at `V × Δ¹` with `(PLCell.simplex (V.card - 1)).cylinder`, through
  `SymplecticGeometry.PLCell.cylinderFaceIntervalSimplexIso V`, which is
  `SymplecticGeometry.PLCell.cylinderFaceIntervalIso` followed by the cylinder
  `SymplecticGeometry.PLCell.cylinderSimplexFaceIso n V` of `simplexFaceIso n V`.

This file shows that these identifications are compatible with faces of faces, in the form of
the axiom `SymplecticGeometry.MFSet.faceIso_faceIso` of an MF-set: for a stratum `s` of the
cylinder and a stratum `t` of its face at `s`, the face at `t` of the identification at `s`,
followed by the identification, one dimension down, at the image of `t`, is
`SymplecticGeometry.PLCell.faceFaceIso` followed by the identification at `t`, up to the
isomorphisms `CategoryTheory.eqToHom` along equalities of strata and of dimensions. The case
`s = σ × {1}` is `SymplecticGeometry.PLCell.cylinderFaceAtOneSimplexIso_face_comp_simplexFaceIso`;
the others are proved here, on points: the weights of the image of a point are read through
increasing enumerations of sets of vertices, and two such enumerations agree
(`SymplecticGeometry.PLCell.simplexEnum_simplexEnum_of_simplexFaceIso_idxIso_eq`). The file also
gives the maps of indices of these identifications, from which the dimension of the image of a
stratum is read off.

In Pardon's proof that the singular chains of an MF-set do not depend on choices, the cylinders
on the standard simplices, with these faces, form an MF-set whose two ends are the standard
simplices [Pardon2016, §8.7, proof of Lemma 8.7.7]; the lemmas here are its axioms on faces of
faces.

## Main definitions

* `SymplecticGeometry.PLCell.cylinderFaceAtZeroSimplexIso`: the face of the cylinder on the
  standard `n`-simplex at `V × {0}` is the standard simplex of dimension `V.card - 1`.
* `SymplecticGeometry.PLCell.cylinderFaceIntervalSimplexIso`: the face of the cylinder on the
  standard `n`-simplex at `V × Δ¹` is the cylinder on the standard simplex of dimension
  `V.card - 1`.

## Main results

* `SymplecticGeometry.PLCell.cylinderFaceAtZeroSimplexIso_face_comp_simplexFaceIso`: the faces of
  the face at `V × {0}`.
* `SymplecticGeometry.PLCell.cylinderFaceIntervalSimplexIso_face_comp_interval`,
  `SymplecticGeometry.PLCell.cylinderFaceIntervalSimplexIso_face_comp_atZero`,
  `SymplecticGeometry.PLCell.cylinderFaceIntervalSimplexIso_face_comp_atOne`: the faces of the
  face at `V × Δ¹`, at the strata `W × Δ¹`, `W × {0}` and `τ × {1}`.
* `SymplecticGeometry.PLCell.cylinderFaceIntervalSimplexIso_top_comp_eqToHom`: at the greatest
  stratum `⊤ × Δ¹`, the identification is `faceTopIso`.
* `SymplecticGeometry.PLCell.card_coe_cylinderFaceAtZeroSimplexIso_idxIso_apply`,
  `SymplecticGeometry.PLCell.cylinderFaceIntervalSimplexIso_idxIso_interval`,
  `SymplecticGeometry.PLCell.cylinderFaceIntervalSimplexIso_idxIso_atZero`,
  `SymplecticGeometry.PLCell.card_of_cylinderFaceIntervalSimplexIso_idxIso_eq_atOne`: the maps of
  indices.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti.SetLike

namespace SymplecticGeometry

namespace PLCell

open CylinderIdx

variable {n : ℕ}

/-! ### The faces at the end `0` -/

/-- **The face of the cylinder on the standard `n`-simplex at `V × {0}` is the standard simplex of
dimension `V.card - 1`**: `cylinderFaceAtZeroIso V`, onto the face of the standard simplex at
`V`, followed by `simplexFaceIso n V`. The point `(x, 0)` goes to the point whose weights are
those of `x` on the vertices of `V`, in increasing order. -/
def cylinderFaceAtZeroSimplexIso (V : (simplex.{u} n).Idx) :
    (simplex.{u} n).cylinder.face (atZero V : (simplex.{u} n).CylinderIdx) ⟶
      simplex.{u} (V.val.card - 1) :=
  (simplex.{u} n).cylinderFaceAtZeroIso V ≫ simplexFaceIso n V

/-- `cylinderFaceAtZeroSimplexIso V` is `cylinderFaceAtZeroIso V` followed by
`simplexFaceIso n V`. -/
theorem cylinderFaceAtZeroSimplexIso_def (V : (simplex.{u} n).Idx) :
    cylinderFaceAtZeroSimplexIso V =
      (simplex.{u} n).cylinderFaceAtZeroIso V ≫ simplexFaceIso n V :=
  (rfl)

/-- The isomorphism from the face of the cylinder on the standard simplex at `V × {0}` to a
standard simplex sends `(x, 0)` to the point whose weight at the `i`-th vertex is the weight of
`x` at the `i`-th vertex of `V`. -/
@[simp]
theorem weights_cylinderFaceAtZeroSimplexIso_apply (V : (simplex.{u} n).Idx)
    (x : (simplex.{u} n).cylinder.face (atZero V : (simplex.{u} n).CylinderIdx))
    (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    Convexity.StdSimplex.weights (cylinderFaceAtZeroSimplexIso V x) i =
      Convexity.StdSimplex.weights x.val.1 (simplexEnum V i) := by
  rw [cylinderFaceAtZeroSimplexIso_def, comp_apply, weights_simplexFaceIso_apply,
    cylinderFaceAtZeroIso_apply_coe]

variable {V : (simplex.{u} n).Idx}

/-- The map of indices of `cylinderFaceAtZeroSimplexIso V` sends a stratum `t = W × {0}` of the
face at `V × {0}`, for a stratum `W` of the face of the standard simplex at `V`, to the image of
`W` under the map of indices of `simplexFaceIso n V`. -/
theorem cylinderFaceAtZeroSimplexIso_idxIso_apply
    {t : ((simplex.{u} n).cylinder.face (atZero V : (simplex.{u} n).CylinderIdx)).Idx}
    {W : ((simplex.{u} n).face V).Idx} (ht : t.val = atZero W.val) :
    (cylinderFaceAtZeroSimplexIso V).idxIso t = (simplexFaceIso n V).idxIso W := by
  rw [cylinderFaceAtZeroSimplexIso_def, comp_idxIso, OrderIso.trans_apply]
  refine congrArg _ (Subtype.ext ?_)
  have h := (atZero_cylinderFaceAtZeroIso_idxIso_apply_coe t).trans ht
  rwa [atZero.injEq] at h

/-- The map of indices of `cylinderFaceAtZeroSimplexIso V` sends a stratum `t = W × {0}` to a set
with as many vertices as `W`. -/
theorem card_coe_cylinderFaceAtZeroSimplexIso_idxIso_apply
    {t : ((simplex.{u} n).cylinder.face (atZero V : (simplex.{u} n).CylinderIdx)).Idx}
    {W : ((simplex.{u} n).face V).Idx} (ht : t.val = atZero W.val) :
    ((cylinderFaceAtZeroSimplexIso V).idxIso t).val.card = W.val.val.card := by
  rw [cylinderFaceAtZeroSimplexIso_idxIso_apply ht, card_coe_simplexFaceIso_idxIso_apply]

/-- The identifications of the faces of the cylinder on the standard simplex at its end `0` with
standard simplices are compatible with faces: for a stratum `t = W × {0}` of the face at
`V × {0}`, the face at `t` of `cylinderFaceAtZeroSimplexIso V`, followed by `simplexFaceIso` at
the image of `t` (and the isomorphism `eqToHom` between standard simplices of equal dimensions),
is the isomorphism `faceFaceIso` of a face of a face with a face, followed by the isomorphism
`eqToHom` between the faces of the cylinder at `t` and at `W × {0}` and by
`cylinderFaceAtZeroSimplexIso W`. -/
theorem cylinderFaceAtZeroSimplexIso_face_comp_simplexFaceIso
    (t : ((simplex.{u} n).cylinder.face (atZero V : (simplex.{u} n).CylinderIdx)).Idx)
    {W : ((simplex.{u} n).face V).Idx} (ht : t.val = atZero W.val) :
    (cylinderFaceAtZeroSimplexIso V).face t ≫
        simplexFaceIso _ ((cylinderFaceAtZeroSimplexIso V).idxIso t) ≫
        eqToHom (congrArg simplex
          (congrArg (· - 1) (card_coe_cylinderFaceAtZeroSimplexIso_idxIso_apply ht))) =
      (simplex.{u} n).cylinder.faceFaceIso (atZero V : (simplex.{u} n).CylinderIdx) t ≫
        eqToHom (congrArg (simplex.{u} n).cylinder.face ht) ≫
        cylinderFaceAtZeroSimplexIso W.val := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [comp_apply, comp_apply, weights_eqToHom_simplex_apply
      (congrArg (· - 1) (card_coe_cylinderFaceAtZeroSimplexIso_idxIso_apply ht)),
    weights_simplexFaceIso_apply,
    Iso.face_apply_coe, weights_cylinderFaceAtZeroSimplexIso_apply, comp_apply, comp_apply,
    weights_cylinderFaceAtZeroSimplexIso_apply, eqToHom_face_apply_coe ht, faceFaceIso_apply_coe]
  exact congrArg _ (simplexEnum_simplexEnum_of_simplexFaceIso_idxIso_eq V W
    (cylinderFaceAtZeroSimplexIso_idxIso_apply ht).symm i)

/-! ### The faces along the interval -/

variable (V) in
/-- **The face of the cylinder on the standard `n`-simplex at `V × Δ¹` is the cylinder on the
standard simplex of dimension `V.card - 1`**: `cylinderFaceIntervalIso`, onto the cylinder on the
face of the standard simplex at `V`, followed by the cylinder `cylinderSimplexFaceIso n V` of
`simplexFaceIso n V`. The point `(x, t)` goes to `(simplexFaceIso n V x, t)`. -/
def cylinderFaceIntervalSimplexIso :
    (simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx) ⟶
      (simplex.{u} (V.val.card - 1)).cylinder :=
  cylinderFaceIntervalIso (simplex.{u} n) V ≫ cylinderSimplexFaceIso n V

variable (V) in
/-- `cylinderFaceIntervalSimplexIso V` is `cylinderFaceIntervalIso` followed by
`cylinderSimplexFaceIso n V`. -/
theorem cylinderFaceIntervalSimplexIso_def :
    cylinderFaceIntervalSimplexIso V =
      cylinderFaceIntervalIso (simplex.{u} n) V ≫ cylinderSimplexFaceIso n V :=
  (rfl)

/-- The isomorphism from the face of the cylinder on the standard simplex at `V × Δ¹` to the
cylinder on a standard simplex sends `(x, t)` to a point whose first coordinate has, at the
`i`-th vertex, the weight of `x` at the `i`-th vertex of `V`. -/
@[simp]
theorem weights_fst_cylinderFaceIntervalSimplexIso_apply
    (p : (simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx))
    (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    Convexity.StdSimplex.weights (cylinderFaceIntervalSimplexIso V p).1 i =
      Convexity.StdSimplex.weights p.val.1 (simplexEnum V i) := by
  rw [cylinderFaceIntervalSimplexIso_def, comp_apply, fst_cylinderSimplexFaceIso_apply,
    weights_simplexFaceIso_apply, cylinderFaceIntervalIso_apply_fst_coe]

/-- The isomorphism from the face of the cylinder on the standard simplex at `V × Δ¹` to the
cylinder on a standard simplex keeps the second coordinate. -/
@[simp]
theorem snd_cylinderFaceIntervalSimplexIso_apply
    (p : (simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx)) :
    (cylinderFaceIntervalSimplexIso V p).2 = p.val.2 := by
  rw [cylinderFaceIntervalSimplexIso_def, comp_apply, snd_cylinderSimplexFaceIso_apply,
    cylinderFaceIntervalIso_apply_snd]

/-- The map of indices of `cylinderFaceIntervalSimplexIso V` sends a stratum `t = W × Δ¹` of the
face at `V × Δ¹`, for a stratum `W` of the face of the standard simplex at `V`, to `U × Δ¹`, for
`U` the image of `W` under the map of indices of `simplexFaceIso n V`. -/
theorem cylinderFaceIntervalSimplexIso_idxIso_interval
    {t : ((simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx)).Idx}
    {W : ((simplex.{u} n).face V).Idx} (ht : t.val = interval W.val) :
    (cylinderFaceIntervalSimplexIso V).idxIso t = interval ((simplexFaceIso n V).idxIso W) := by
  have h : (cylinderFaceIntervalIso (simplex.{u} n) V).idxIso t = interval W := by
    rw [← (cylinderFaceIntervalIso (simplex.{u} n) V).idxIso.apply_symm_apply (interval W)]
    exact congrArg _ (Subtype.ext (ht.trans
      (cylinderFaceIntervalIso_idxIso_symm_apply_interval W).symm))
  rw [cylinderFaceIntervalSimplexIso_def, comp_idxIso, OrderIso.trans_apply, h,
    cylinderSimplexFaceIso_idxIso_interval]

/-- The map of indices of `cylinderFaceIntervalSimplexIso V` sends a stratum `t = W × {0}` of the
face at `V × Δ¹`, for a stratum `W` of the face of the standard simplex at `V`, to `U × {0}`, for
`U` the image of `W` under the map of indices of `simplexFaceIso n V`. -/
theorem cylinderFaceIntervalSimplexIso_idxIso_atZero
    {t : ((simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx)).Idx}
    {W : ((simplex.{u} n).face V).Idx} (ht : t.val = atZero W.val) :
    (cylinderFaceIntervalSimplexIso V).idxIso t = atZero ((simplexFaceIso n V).idxIso W) := by
  have h : (cylinderFaceIntervalIso (simplex.{u} n) V).idxIso t = atZero W := by
    rw [← (cylinderFaceIntervalIso (simplex.{u} n) V).idxIso.apply_symm_apply (atZero W)]
    exact congrArg _ (Subtype.ext (ht.trans
      (cylinderFaceIntervalIso_idxIso_symm_apply_atZero W).symm))
  rw [cylinderFaceIntervalSimplexIso_def, comp_idxIso, OrderIso.trans_apply, h,
    cylinderSimplexFaceIso_idxIso_atZero]

/-- The map of indices of `cylinderFaceIntervalSimplexIso V` sends a stratum `t = τ × {1}` of the
face at `V × Δ¹` to `ρ × {1}`, for `ρ` the image under `Iso.faceOrderIso` of the face of the
face of the standard simplex at `V` that `τ` is a copy of (`facePreimage`). -/
theorem cylinderFaceIntervalSimplexIso_idxIso_atOne
    {t : ((simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx)).Idx}
    {τ : Face (simplex.{u} n).triangulation.K} (ht : t.val = atOne τ) :
    (cylinderFaceIntervalSimplexIso V).idxIso t =
      atOne (Iso.faceOrderIso (simplexFaceIso n V) (simplexFaceVertexIso V).toEquiv
        (simplex_e_symm_simplexFaceIso_val V)
          (facePreimage τ.val (atOne_le_interval_iff.mp (ht ▸ t.property)))) := by
  have hτ := atOne_le_interval_iff.mp (ht ▸ t.property)
  have h : (cylinderFaceIntervalIso (simplex.{u} n) V).idxIso t =
      atOne (facePreimage τ.val hτ) := by
    rw [← (cylinderFaceIntervalIso (simplex.{u} n) V).idxIso.apply_symm_apply
      (atOne (facePreimage τ.val hτ))]
    refine congrArg _ (Subtype.ext (ht.trans ?_))
    rw [cylinderFaceIntervalIso_idxIso_symm_apply_atOne]
    exact congrArg atOne (Subtype.ext (map_coe_facePreimage τ.val hτ).symm)
  rw [cylinderFaceIntervalSimplexIso_def, comp_idxIso, OrderIso.trans_apply, h,
    cylinderSimplexFaceIso_def, Iso.cylinder_idxIso_atOne]

/-- If the map of indices of `cylinderFaceIntervalSimplexIso V` sends a stratum `t = τ × {1}` to
`ρ × {1}`, then the increasing enumeration of `V` maps the vertices of `ρ` onto those of `τ`. -/
theorem map_simplexEnum_of_cylinderFaceIntervalSimplexIso_idxIso_eq_atOne
    {t : ((simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx)).Idx}
    {τ : Face (simplex.{u} n).triangulation.K}
    {ρ : Face (simplex.{u} (V.val.card - 1)).triangulation.K} (ht : t.val = atOne τ)
    (hρ : (cylinderFaceIntervalSimplexIso V).idxIso t = atOne ρ) :
    ρ.val.map (simplexEnum V).toEmbedding = τ.val := by
  rw [cylinderFaceIntervalSimplexIso_idxIso_atOne ht, atOne.injEq] at hρ
  rw [← hρ, map_simplexEnum_faceOrderIso_simplexFaceIso, map_coe_facePreimage]

/-- If the map of indices of `cylinderFaceIntervalSimplexIso V` sends a stratum `t = τ × {1}` to
`ρ × {1}`, then `ρ` has as many vertices as `τ`. -/
theorem card_of_cylinderFaceIntervalSimplexIso_idxIso_eq_atOne
    {t : ((simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx)).Idx}
    {τ : Face (simplex.{u} n).triangulation.K}
    {ρ : Face (simplex.{u} (V.val.card - 1)).triangulation.K} (ht : t.val = atOne τ)
    (hρ : (cylinderFaceIntervalSimplexIso V).idxIso t = atOne ρ) :
    ρ.val.card = τ.val.card := by
  rw [← map_simplexEnum_of_cylinderFaceIntervalSimplexIso_idxIso_eq_atOne ht hρ,
    Finset.card_map]

variable (n) in
/-- At the greatest stratum `⊤ × Δ¹`, the identification of the face of the cylinder on the
standard `n`-simplex with the cylinder on the standard simplex of dimension `⊤.card - 1`, followed
by the isomorphism `eqToHom` along `⊤.card - 1 = n`, is the isomorphism `faceTopIso` from the face
at the greatest stratum to the cylinder. -/
theorem cylinderFaceIntervalSimplexIso_top_comp_eqToHom :
    cylinderFaceIntervalSimplexIso (⊤ : (simplex.{u} n).Idx) ≫
        eqToHom (congrArg (fun j => (simplex.{u} j).cylinder) (simplex_dim_top (n := n))) =
      (simplex.{u} n).cylinder.faceTopIso := by
  -- `faceTopIso` is the inclusion of the face at `⊤ × Δ¹`, read as the face at `⊤`, which is
  -- the same stratum only up to unfolding `cylinder_top`; `erw` sees through it.
  refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_
  · refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
    rw [comp_apply, weights_fst_eqToHom_cylinder_simplex_apply simplex_dim_top,
      weights_fst_cylinderFaceIntervalSimplexIso_apply]
    erw [coe_faceTopIso]
    rw [simplexEnum_top_apply]
    exact congrArg _ (ULift.ext (Fin.ext rfl))
  · rw [comp_apply, snd_eqToHom_cylinder_apply (congrArg simplex.{u} simplex_dim_top),
      snd_cylinderFaceIntervalSimplexIso_apply]
    erw [coe_faceTopIso]

/-- The identifications of the faces of the cylinder on the standard simplex along the interval
with cylinders on standard simplices are compatible with faces at the strata `W × Δ¹`: for a
stratum `t = W × Δ¹` of the face at `V × Δ¹`, the face at `t` of
`cylinderFaceIntervalSimplexIso V`, followed by `cylinderFaceIntervalSimplexIso` at the image `U`
of `W` under the map of indices of `simplexFaceIso n V` (after the isomorphism `eqToHom` between
the faces at the image of `t` and at `U × Δ¹`, and before the isomorphism `eqToHom` between
cylinders on standard simplices of equal dimensions), is the isomorphism `faceFaceIso` of a face
of a face with a face, followed by the isomorphism `eqToHom` between the faces of the cylinder at
`t` and at `W × Δ¹` and by `cylinderFaceIntervalSimplexIso W`. -/
theorem cylinderFaceIntervalSimplexIso_face_comp_interval
    (t : ((simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx)).Idx)
    {W : ((simplex.{u} n).face V).Idx} (ht : t.val = interval W.val) :
    (cylinderFaceIntervalSimplexIso V).face t ≫
        eqToHom (congrArg (simplex.{u} (V.val.card - 1)).cylinder.face
          (cylinderFaceIntervalSimplexIso_idxIso_interval ht)) ≫
        cylinderFaceIntervalSimplexIso ((simplexFaceIso n V).idxIso W) ≫
        eqToHom (congrArg (fun j => (simplex.{u} j).cylinder)
          (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V W))) =
      (simplex.{u} n).cylinder.faceFaceIso (interval V : (simplex.{u} n).CylinderIdx) t ≫
        eqToHom (congrArg (simplex.{u} n).cylinder.face ht) ≫
        cylinderFaceIntervalSimplexIso W.val := by
  refine ConcreteCategory.hom_ext _ _ fun x => Prod.ext ?_ ?_
  · refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
    rw [comp_apply, comp_apply, comp_apply, weights_fst_eqToHom_cylinder_simplex_apply
        (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V W)),
      weights_fst_cylinderFaceIntervalSimplexIso_apply, eqToHom_face_apply_coe
        (cylinderFaceIntervalSimplexIso_idxIso_interval ht),
      Iso.face_apply_coe, weights_fst_cylinderFaceIntervalSimplexIso_apply, comp_apply,
      comp_apply, weights_fst_cylinderFaceIntervalSimplexIso_apply, eqToHom_face_apply_coe ht,
      faceFaceIso_apply_coe]
    exact congrArg _ (simplexEnum_simplexEnum_of_simplexFaceIso_idxIso_eq V W rfl i)
  · rw [comp_apply, comp_apply, comp_apply, snd_eqToHom_cylinder_apply
        (congrArg simplex.{u} (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V W))),
      snd_cylinderFaceIntervalSimplexIso_apply,
      eqToHom_face_apply_coe (cylinderFaceIntervalSimplexIso_idxIso_interval ht),
      Iso.face_apply_coe,
      snd_cylinderFaceIntervalSimplexIso_apply, comp_apply, comp_apply,
      snd_cylinderFaceIntervalSimplexIso_apply, eqToHom_face_apply_coe ht,
      faceFaceIso_apply_coe]

/-- The identifications of the faces of the cylinder on the standard simplex along the interval
with cylinders on standard simplices are compatible with faces at the strata `W × {0}`: for a
stratum `t = W × {0}` of the face at `V × Δ¹`, the face at `t` of
`cylinderFaceIntervalSimplexIso V`, followed by `cylinderFaceAtZeroSimplexIso` at the image `U`
of `W` under the map of indices of `simplexFaceIso n V` (after the isomorphism `eqToHom` between
the faces at the image of `t` and at `U × {0}`, and before the isomorphism `eqToHom` between
standard simplices of equal dimensions), is the isomorphism `faceFaceIso` of a face of a face
with a face, followed by the isomorphism `eqToHom` between the faces of the cylinder at `t` and
at `W × {0}` and by `cylinderFaceAtZeroSimplexIso W`. -/
theorem cylinderFaceIntervalSimplexIso_face_comp_atZero
    (t : ((simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx)).Idx)
    {W : ((simplex.{u} n).face V).Idx} (ht : t.val = atZero W.val) :
    (cylinderFaceIntervalSimplexIso V).face t ≫
        eqToHom (congrArg (simplex.{u} (V.val.card - 1)).cylinder.face
          (cylinderFaceIntervalSimplexIso_idxIso_atZero ht)) ≫
        cylinderFaceAtZeroSimplexIso ((simplexFaceIso n V).idxIso W) ≫
        eqToHom (congrArg simplex
          (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V W))) =
      (simplex.{u} n).cylinder.faceFaceIso (interval V : (simplex.{u} n).CylinderIdx) t ≫
        eqToHom (congrArg (simplex.{u} n).cylinder.face ht) ≫
        cylinderFaceAtZeroSimplexIso W.val := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [comp_apply, comp_apply, comp_apply, weights_eqToHom_simplex_apply
    (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V W)),
    weights_cylinderFaceAtZeroSimplexIso_apply,
    eqToHom_face_apply_coe (cylinderFaceIntervalSimplexIso_idxIso_atZero ht), Iso.face_apply_coe,
    weights_fst_cylinderFaceIntervalSimplexIso_apply, comp_apply, comp_apply,
    weights_cylinderFaceAtZeroSimplexIso_apply, eqToHom_face_apply_coe ht, faceFaceIso_apply_coe]
  exact congrArg _ (simplexEnum_simplexEnum_of_simplexFaceIso_idxIso_eq V W rfl i)

/-- The identifications of the faces of the cylinder on the standard simplex along the interval
with cylinders on standard simplices are compatible with faces at the strata `τ × {1}`: if the
map of indices of `cylinderFaceIntervalSimplexIso V` sends a stratum `t = τ × {1}` of the face at
`V × Δ¹` to `ρ × {1}`, the face at `t` of `cylinderFaceIntervalSimplexIso V`, followed by
`cylinderFaceAtOneSimplexIso ρ` (after the isomorphism `eqToHom` between the faces at the image
of `t` and at `ρ × {1}`, and before the isomorphism `eqToHom` between standard simplices of equal
dimensions), is the isomorphism `faceFaceIso` of a face of a face with a face, followed by the
isomorphism `eqToHom` between the faces of the cylinder at `t` and at `τ × {1}` and by
`cylinderFaceAtOneSimplexIso τ`. -/
theorem cylinderFaceIntervalSimplexIso_face_comp_atOne
    (t : ((simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx)).Idx)
    {τ : Face (simplex.{u} n).triangulation.K}
    {ρ : Face (simplex.{u} (V.val.card - 1)).triangulation.K} (ht : t.val = atOne τ)
    (hρ : (cylinderFaceIntervalSimplexIso V).idxIso t = atOne ρ) :
    (cylinderFaceIntervalSimplexIso V).face t ≫
        eqToHom (congrArg (simplex.{u} (V.val.card - 1)).cylinder.face hρ) ≫
        cylinderFaceAtOneSimplexIso ρ ≫
        eqToHom (congrArg simplex
          (congrArg (· - 1) (card_of_cylinderFaceIntervalSimplexIso_idxIso_eq_atOne ht hρ))) =
      (simplex.{u} n).cylinder.faceFaceIso (interval V : (simplex.{u} n).CylinderIdx) t ≫
        eqToHom (congrArg (simplex.{u} n).cylinder.face ht) ≫
        cylinderFaceAtOneSimplexIso τ := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [comp_apply, comp_apply, comp_apply, weights_eqToHom_simplex_apply
    (congrArg (· - 1) (card_of_cylinderFaceIntervalSimplexIso_idxIso_eq_atOne ht hρ)),
    weights_cylinderFaceAtOneSimplexIso_apply, eqToHom_face_apply_coe hρ, Iso.face_apply_coe,
    comp_apply, comp_apply, weights_cylinderFaceAtOneSimplexIso_apply, eqToHom_face_apply_coe ht,
    faceFaceIso_apply_coe]
  rw [coe_simplex_triangulation_e_symm_apply, coe_simplex_triangulation_e_symm_apply,
    weights_fst_cylinderFaceIntervalSimplexIso_apply]
  obtain ⟨τ, hτ⟩ := τ
  have hm : ρ.val.map (simplexEnum V).toEmbedding = τ :=
    map_simplexEnum_of_cylinderFaceIntervalSimplexIso_idxIso_eq_atOne ht hρ
  subst hm
  rw [Finset.orderEmbOfFin_map_of_strictMonoOn fun _ _ _ _ h => (simplexEnum V).strictMono h,
    RelEmbedding.coe_toEmbedding]
  -- The two sides apply the increasing enumeration of one set at two proofs of its cardinality,
  -- to positions with the same value, so they agree by `Finset.orderEmbOfFin_eq_orderEmbOfFin_iff`.
  exact congrArg (fun v => x.val.val.1.weights (simplexEnum V v))
    (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp))

/-! `simp` computes the weights of the images of points under `cylinderFaceAtZeroSimplexIso V` and
`cylinderFaceIntervalSimplexIso V`, and the second coordinate of the latter. -/

example (x : (simplex.{u} n).cylinder.face (atZero V : (simplex.{u} n).CylinderIdx))
    (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    Convexity.StdSimplex.weights (cylinderFaceAtZeroSimplexIso V x) i =
      Convexity.StdSimplex.weights x.val.1 (simplexEnum V i) := by
  simp

example (p : (simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx))
    (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    Convexity.StdSimplex.weights (cylinderFaceIntervalSimplexIso V p).1 i =
      Convexity.StdSimplex.weights p.val.1 (simplexEnum V i) := by
  simp

example (p : (simplex.{u} n).cylinder.face (interval V : (simplex.{u} n).CylinderIdx)) :
    (cylinderFaceIntervalSimplexIso V p).2 = p.val.2 := by
  simp

end PLCell

end SymplecticGeometry

end
