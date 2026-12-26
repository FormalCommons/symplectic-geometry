/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtZero
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Orientation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Incidence
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Orientation
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.StaircaseProd

/-!
# The incidence map of the cylinder from `s × Δ¹` to `s × {0}`

Let `X` be a cell and `s` a stratum of `X`. In the cylinder `X.cylinder`, the stratum
`atZero s`, the end `s × {0}`, has codimension one in the stratum `interval s`, which is
`s × Δ¹`. This file computes the incidence map `PLCell.incidence` of the cylinder between them.

The orientation module of `interval s` is identified with that of `s` by
`SymplecticGeometry.PLCell.orientationCylinderInterval`, which sends `z` to the shuffle product
`f ⊠ [0, 1]` of the function `f` of `z` with the edge of `Fin 2`. The orientation module of
`atZero s` is identified with that of `s` through the faces
(`SymplecticGeometry.PLCell.orientationCylinderAtZero`): `atZero s` is the greatest stratum of
the face of the cylinder at `atZero s` (`SymplecticGeometry.PLCell.faceOrientationEquiv`), this
face is isomorphic to the face `X.face s` (`SymplecticGeometry.PLCell.cylinderFaceAtZeroIso`,
through `SymplecticGeometry.PLCell.Iso.orientationEquiv`), whose greatest stratum is `s`. On
functions on finite sets of vertices, this identification pushes forward along `a ↦ (a, 0)`
(`SymplecticGeometry.PLCell.toFinsetFinsupp_orientationCylinderAtZero`).

Through these identifications the incidence map is multiplication by `(-1) ^ (X.dim s + 1)`
(`SymplecticGeometry.PLCell.incidence_orientationCylinderInterval_atZero`). The boundary of
`f ⊠ [0, 1]` is `∂f ⊠ [0, 1] + (-1) ^ X.dim s • (f ⊠ ([1] - [0]))`
(`SymplecticGeometry.flagFaceSum_staircaseProd`); restricted to the faces of `atZero s`, only
the term `-(-1) ^ X.dim s • (f ⊠ [0])` remains, and `f ⊠ [0]` is `f` pushed forward along
`a ↦ (a, 0)` (`SymplecticGeometry.staircaseProd_single_singleton_right`). The sign is that of
the convention of `PLCell.incidence`, the Koszul convention for the boundary of a product with
the interval factor second; [Pardon2016], §8.7.1, uses the product with `[0, 1]` without fixing a
sign.

## Main definitions

* `SymplecticGeometry.PLCell.orientationCylinderAtZero`: the orientation module of `s` as that of
  `atZero s` in the cylinder, through the face of the cylinder at `atZero s`.

## Main results

* `SymplecticGeometry.PLCell.toFinsetFinsupp_orientationCylinderAtZero`: on functions on finite
  sets of vertices, `orientationCylinderAtZero` pushes forward along `a ↦ (a, 0)`.
* `SymplecticGeometry.PLCell.incidence_orientationCylinderInterval_atZero`: the incidence map of
  the cylinder from `interval s` to `atZero s` sends `orientationCylinderInterval s z` to
  `(-1) ^ (X.dim s + 1) • orientationCylinderAtZero s z`.
* `SymplecticGeometry.PLCell.orientationEquiv_cylinderFaceAtZeroIso_incidence_atZero`: the same,
  with the orientation of `atZero s` read in the face `X.face s`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1 and the
  proof of Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open TauCeti AbstractSimplicialComplex

namespace SymplecticGeometry

namespace PLCell

open CylinderIdx PreAbstractSimplicialComplex OrderedSimplicialChain

universe u

variable {X : PLCell.{u}}

variable (X) in
/-- The **orientation module of `s × {0}`**: for a stratum `s` of a cell `X`, the `ℤ`-linear
isomorphism from the orientation module of `s` to that of the stratum `atZero s` of the cylinder
`X.cylinder`, through the faces: `s` is the greatest stratum of the face `X.face s`
(`PLCell.faceOrientationEquiv`), which is isomorphic to the face of the cylinder at `atZero s`
(`PLCell.cylinderFaceAtZeroIso`, `PLCell.Iso.orientationEquiv`), whose greatest stratum is
`atZero s`. On functions on finite sets of vertices it pushes forward along `a ↦ (a, 0)`
(`PLCell.toFinsetFinsupp_orientationCylinderAtZero`). -/
def orientationCylinderAtZero (s : X.Idx) :
    X.orientation s ≃ₗ[ℤ] X.cylinder.orientation (atZero s : X.CylinderIdx) :=
  (X.faceOrientationEquiv s ⊤).symm ≪≫ₗ
    ((X.cylinderFaceAtZeroIso s).orientationEquiv (Iso.idxIso _).map_top).symm ≪≫ₗ
    X.cylinder.faceOrientationEquiv (atZero s : X.CylinderIdx) ⊤

/-- The definition of `PLCell.orientationCylinderAtZero`. -/
theorem orientationCylinderAtZero_def (s : X.Idx) :
    X.orientationCylinderAtZero s =
      (X.faceOrientationEquiv s ⊤).symm ≪≫ₗ
        ((X.cylinderFaceAtZeroIso s).orientationEquiv (Iso.idxIso _).map_top).symm ≪≫ₗ
        X.cylinder.faceOrientationEquiv (atZero s : X.CylinderIdx) ⊤ :=
  (rfl)

/-- `PLCell.orientationCylinderAtZero` applied to an orientation `z` of `s`: the three
isomorphisms of its definition applied in turn. -/
theorem orientationCylinderAtZero_apply (s : X.Idx) (z : X.orientation s) :
    X.orientationCylinderAtZero s z =
      X.cylinder.faceOrientationEquiv (atZero s : X.CylinderIdx) ⊤
        (((X.cylinderFaceAtZeroIso s).orientationEquiv (Iso.idxIso _).map_top).symm
          ((X.faceOrientationEquiv s ⊤).symm z)) :=
  (rfl)

/-- **The orientation of `s × {0}`, on vertices.** As a function on finite sets of vertices, the
image of an orientation `z` of `s` under `PLCell.orientationCylinderAtZero` is the function of `z`
pushed forward along `a ↦ (a, 0)`. -/
theorem toFinsetFinsupp_orientationCylinderAtZero (s : X.Idx) (z : X.orientation s) :
    toFinsetFinsupp ℤ (X.cylinder.dim (atZero s : X.CylinderIdx))
        (X.orientationCylinderAtZero s z).val =
      Finsupp.mapDomain
        (Finset.map ((Function.Embedding.sectL X.triangulation.ι (0 : Fin 2)).trans
          toLex.toEmbedding))
        (toFinsetFinsupp ℤ (X.dim s) z.val) := by
  set e := (X.cylinderFaceAtZeroIso s).orientationEquiv (Iso.idxIso _).map_top
  set y := e.symm ((X.faceOrientationEquiv s ⊤).symm z)
  have hz : z = X.faceOrientationEquiv s ⊤ (e y) := by
    rw [LinearEquiv.apply_symm_apply]
    -- The stratum `↑(⊤ : (X.face s).Idx)` is `s` only by unfolding the order of the face, so
    -- `LinearEquiv.apply_symm_apply` does not rewrite here, but its instance closes the goal.
    exact (LinearEquiv.apply_symm_apply (X.faceOrientationEquiv s ⊤) z).symm
  rw [orientationCylinderAtZero_apply]
  -- The three isomorphisms on functions on finite sets of vertices. The strata of the faces are
  -- given as subtypes, which a rewrite does not match, so the lemmas are stated for `y` first.
  have h₁ := toFinsetFinsupp_faceOrientationEquiv (X := X.cylinder) y
  have h₂ := toFinsetFinsupp_faceOrientationEquiv (X := X) (e y)
  have h₃ := Iso.toFinsetFinsupp_orientationEquiv_apply (X.cylinderFaceAtZeroIso s)
    (OrderedTriangulation.realizes_iff.mpr face_e_symm_cylinderFaceAtZeroIso_val)
    (fun _ _ ↦ (strictMono_cylinderFaceAtZeroVertexEmb s).strictMonoOn _)
    (Iso.idxIso _).map_top y
  rw [← hz] at h₂
  refine h₁.trans (Eq.trans ?_ (congrArg (Finsupp.mapDomain _) (h₂.trans (congrArg _ h₃)).symm))
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext σ
  simp only [Function.comp_apply, Finset.map_map]
  congr 1
  -- A vertex of the face of the cylinder at `atZero s` is `(a, 0)` for its first coordinate `a`.
  ext v
  simp only [Function.Embedding.trans_apply, cylinderFaceAtZeroVertexEmb_apply_coe,
    faceVertexEmb_apply, Function.Embedding.sectL_apply, Equiv.coe_toEmbedding]
  rw [← (singleton_mem_cylinder_subcomplex_atZero_iff.mp (mem_vertices.mp v.property)).2]
  exact (toLex_ofLex _).symm

/-- **The incidence map of the cylinder at `s × {0}`.** For a stratum `s` of a cell `X`, the
incidence map of the cylinder `X.cylinder` from `interval s` (that is, `s × Δ¹`) to its face
`atZero s` (that is, `s × {0}`), read through the identifications
`PLCell.orientationCylinderInterval` and `PLCell.orientationCylinderAtZero` of both orientation
modules with that of `s`, is multiplication by `(-1) ^ (X.dim s + 1)`. -/
theorem incidence_orientationCylinderInterval_atZero (s : X.Idx) (z : X.orientation s) :
    X.cylinder.incidence (s := (interval s : X.CylinderIdx)) (t := (atZero s : X.CylinderIdx))
        (atZero_lt_interval_iff.mpr le_rfl)
        (by rw [cylinder_dim_interval, cylinder_dim_atZero])
        (X.orientationCylinderInterval s z) =
      (-1 : ℤ) ^ (X.dim s + 1) • X.orientationCylinderAtZero s z := by
  classical
  refine Subtype.ext (toFinsetFinsupp_injective ?_)
  rw [toFinsetFinsupp_incidence, toFinsetFinsupp_orientationCylinderInterval, Submodule.coe_smul,
    map_zsmul, toFinsetFinsupp_orientationCylinderAtZero]
  -- The subcomplex of `atZero s` is the staircase product of that of `s` with the simplex on
  -- `{0}` by definition (`PLCell.cylinderSubcomplex` is exposed), but not syntactically; and the
  -- order of the vertex type `Fin 2` of the cylinder is that of `Fin 2` only up to unfolding.
  erw [filter_flagFaceSum_staircaseProd fun σ hσ ↦
      (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z hσ).2,
    IntervalDiagram.filter_mem_simplex_zero_flagFaceSum_single_univ_fin_two,
    PreAbstractSimplicialComplex.filter_single_mem_simplex_of_not_subset
      (by decide : ¬ (Finset.univ : Finset (Fin 2)) ⊆ {0})]
  rw [filter_toFinsetFinsupp_orientation, map_zero, zero_add, map_neg,
    staircaseProd_single_singleton_right, smul_neg, pow_succ, mul_neg_one, neg_smul]
  exact fun σ hσ ↦ Finset.card_pos.mp (by
    rw [(mem_and_card_of_mem_support_toFinsetFinsupp_orientation z hσ).2]; omega)

/-- **The incidence map of the cylinder at `s × {0}`, in the face.** For a stratum `s` of a cell
`X` and an orientation `z` of `s`, the incidence map of `X.cylinder` from `interval s` to
`atZero s` sends `z ⊠ [0, 1]` (`PLCell.orientationCylinderInterval`) to an orientation of
`atZero s` which, read in the face of the cylinder at `atZero s` (`PLCell.faceOrientationEquiv`)
and transported along its identification `PLCell.cylinderFaceAtZeroIso` with the face `X.face s`,
is `(-1) ^ (X.dim s + 1)` times `z` read in that face. -/
theorem orientationEquiv_cylinderFaceAtZeroIso_incidence_atZero {s : X.Idx}
    (hlt : (atZero s : X.cylinder.Idx) < (interval s : X.CylinderIdx))
    (hdim : X.cylinder.dim (interval s : X.CylinderIdx) =
      X.cylinder.dim (atZero s : X.CylinderIdx) + 1)
    (z : X.orientation s) :
    (X.cylinderFaceAtZeroIso s).orientationEquiv (OrderIso.map_top _)
        ((X.cylinder.faceOrientationEquiv (atZero s : X.CylinderIdx) ⊤).symm
          (X.cylinder.incidence hlt hdim (X.orientationCylinderInterval s z))) =
      (-1 : ℤ) ^ (X.dim s + 1) • (X.faceOrientationEquiv s ⊤).symm z := by
  rw [incidence_orientationCylinderInterval_atZero]
  refine (congrArg _ (map_zsmul _ _ _)).trans ((map_zsmul _ _ _).trans (congrArg _ ?_))
  rw [orientationCylinderAtZero_def]
  -- `LinearEquiv.trans_apply` holds by `rfl`; the goal is not type-correct at the transparency of
  -- `rw`, since the greatest stratum of the face is read in the stratum of the cylinder.
  exact (congrArg _ (LinearEquiv.symm_apply_apply _ _)).trans (LinearEquiv.apply_symm_apply _ _)

end PLCell

end SymplecticGeometry

end
