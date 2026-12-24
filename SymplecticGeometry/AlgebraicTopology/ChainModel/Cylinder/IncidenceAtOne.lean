/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtOne
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Orientation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Incidence
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Orientation

/-!
# The incidence maps of the cylinder at the end `σ × {1}`

Let `X` be a cell and `σ` a top simplex of its triangulation. The stratum `atOne σ` of the
cylinder `X.cylinder`, the simplex `σ × {1}`, has codimension one in the top stratum
`interval ⊤`. This file computes the incidence map of `X.cylinder` from `interval ⊤` to
`atOne σ`, on the orientation `z ⊠ [0, 1]` of `interval ⊤` that an orientation `z` of `X` gives
(`SymplecticGeometry.PLCell.orientationCylinderInterval`).

By the boundary formula of the shuffle product,
`∂(f ⊠ [0, 1]) = ∂f ⊠ [0, 1] + (-1) ^ X.dim ⊤ • (f ⊠ ([1] - [0]))`
(`SymplecticGeometry.flagFaceSum_staircaseProd`). The subcomplex of `atOne σ` is the staircase
product of the simplex `σ` with the simplex on `{1}`, so restricting to it restricts the factors
(`PreAbstractSimplicialComplex.filter_mem_orderedProdLex_staircaseProd`): the first term has no
face there, and of the second only `f σ • σ ⊠ [1]` remains, which is the copy `σ × {1}` of `σ`
with coefficient `f σ` (`SymplecticGeometry.staircaseProdFinset_singleton_right`). So the
incidence map sends `z ⊠ [0, 1]` to `(-1) ^ X.dim ⊤ * f σ` times the cell `σ × {1}`
(`SymplecticGeometry.PLCell.toFinsetFinsupp_incidence_orientationCylinderInterval_atOne`), where
`f σ` is the coefficient of `z` on `σ`.

Read through the face of the cylinder at `atOne σ`
(`SymplecticGeometry.PLCell.faceOrientationEquiv`)
and its identification with the standard simplex on `σ`
(`SymplecticGeometry.PLCell.cylinderFaceAtOneIso`), whose vertex map `(a, 1) ↦ a` is increasing,
this is `(-1) ^ X.dim ⊤ * f σ` times the standard generator
`SymplecticGeometry.PLCell.stdSimplexOrientation ⊤`
(`SymplecticGeometry.PLCell.orientationEquiv_cylinderFaceAtOneIso_incidence_atOne`). The sign is
that of the Koszul convention for the boundary of `X × Δ¹`, the interval factor second, in which
the end `X × {1}` enters `∂[0, 1] = [1] - [0]` with the sign `+1` and the end `X × {0}` with
the sign `-1`.

## Main results

* `SymplecticGeometry.PLCell.toFinsetFinsupp_incidence_orientationCylinderInterval_atOne`: the
  incidence map from `interval ⊤` to `atOne σ`, on functions on finite sets of vertices.
* `SymplecticGeometry.PLCell.orientationEquiv_cylinderFaceAtOneIso_incidence_atOne`: the same
  map, read in the orientation module of the standard simplex on `σ`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1 and the
  proof of Lemma 8.7.7
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
-/

public section

noncomputable section

open Finset TauCeti TauCeti.OrderedSimplicialChain PreAbstractSimplicialComplex
  AbstractSimplicialComplex TauCeti.SetLike

namespace SymplecticGeometry

namespace PLCell

open CylinderIdx

universe u

variable {X : PLCell.{u}}

/-- The number of vertices of a stratum `atOne σ` of codimension one in the top stratum of the
cylinder: `σ` is a top simplex of the triangulation of `X`. -/
private theorem card_eq_of_cylinder_dim_interval_top_eq {σ : Face X.triangulation.K}
    (hdim : X.cylinder.dim (interval ⊤ : X.CylinderIdx) =
      X.cylinder.dim (atOne σ : X.CylinderIdx) + 1) :
    #σ.val = X.dim ⊤ + 1 := by
  rw [cylinder_dim_interval, cylinder_dim_atOne] at hdim
  have := (X.triangulation.K.isRelLowerSet_faces.prop_of_mem σ.property).card_pos
  omega

open Classical in
/-- **The incidence map of the cylinder at `σ × {1}`, on vertices.** For a top simplex `σ` of the
triangulation of `X` and an orientation `z` of `X`, the incidence map of `X.cylinder` from
`interval ⊤` to `atOne σ` sends the orientation `z ⊠ [0, 1]`
(`PLCell.orientationCylinderInterval`) to the function on finite sets of vertices that is
`(-1) ^ X.dim ⊤` times the coefficient of `z` on `σ` at the copy `σ × {1}` of `σ`, and `0`
elsewhere. -/
theorem toFinsetFinsupp_incidence_orientationCylinderInterval_atOne
    {σ : Face X.triangulation.K}
    (hlt : (atOne σ : X.cylinder.Idx) < (interval ⊤ : X.CylinderIdx))
    (hdim : X.cylinder.dim (interval ⊤ : X.CylinderIdx) =
      X.cylinder.dim (atOne σ : X.CylinderIdx) + 1)
    (z : X.orientation ⊤) :
    toFinsetFinsupp ℤ (X.cylinder.dim (atOne σ : X.CylinderIdx))
        (X.cylinder.incidence hlt hdim (X.orientationCylinderInterval ⊤ z)).val =
      Finsupp.single (σ.val.image fun a => toLex (a, (1 : Fin 2)))
        ((-1 : ℤ) ^ X.dim ⊤ * toFinsetFinsupp ℤ (X.dim ⊤) z.val σ.val) := by
  have hσ := card_eq_of_cylinder_dim_interval_top_eq hdim
  set f := toFinsetFinsupp ℤ (X.dim ⊤) z.val
  -- The part of `f` on the simplex `σ` is its coefficient there.
  have hf : f.filter (· ∈ PreAbstractSimplicialComplex.simplex σ.val) =
      Finsupp.single σ.val (f σ.val) := by
    ext ρ
    rw [Finsupp.filter_apply]
    split_ifs with hρ
    · by_cases hρσ : ρ = σ.val
      · rw [hρσ, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hρσ]
        refine Finsupp.notMem_support_iff.mp fun h => hρσ ?_
        exact eq_of_subset_of_card_le (mem_simplex.mp hρ).2
          (by rw [hσ, (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z h).2])
    · have hσK : σ.val ∈ PreAbstractSimplicialComplex.simplex σ.val :=
        self_mem_simplex.mpr (X.triangulation.K.isRelLowerSet_faces.prop_of_mem σ.property)
      rw [Finsupp.single_eq_of_ne fun h => hρ (by rw [h]; exact hσK)]
  -- The interval `[0, 1]` has no face on `{1}`.
  have hg : (Finsupp.single (univ : Finset (Fin 2)) (1 : ℤ)).filter
      (· ∈ PreAbstractSimplicialComplex.simplex {1}) = 0 := by
    refine (Finsupp.filter_eq_zero_iff _ _).mpr fun ρ hρ => ?_
    rw [Finsupp.single_eq_of_ne]
    rintro rfl
    exact absurd ((mem_simplex.mp hρ).2 (mem_univ 0)) (by simp)
  -- The part of `∂[0, 1] = [1] - [0]` on `{1}` is `[1]`.
  have hdg : (IntervalDiagram.flagFaceSum (Finsupp.single (univ : Finset (Fin 2)) (1 : ℤ))).filter
      (· ∈ PreAbstractSimplicialComplex.simplex {1}) = Finsupp.single {1} 1 := by
    ext ρ
    rw [Finsupp.filter_apply]
    split_ifs with hρ
    · obtain rfl : ρ = {1} := (subset_singleton_iff.mp (mem_simplex.mp hρ).2).resolve_left
        (mem_simplex.mp hρ).1.ne_empty
      have h := IntervalDiagram.flagFaceSum_single_apply_erase (s := (univ : Finset (Fin 2)))
        (by simp) (mem_univ 0) 1
      rw [show (univ : Finset (Fin 2)).erase 0 = {1} by decide] at h
      rw [h, Finsupp.single_eq_same]
      simp
    · rw [Finsupp.single_eq_of_ne fun h => hρ (by
        rw [h]
        exact self_mem_simplex.mpr (singleton_nonempty 1))]
  rw [toFinsetFinsupp_incidence, toFinsetFinsupp_orientationCylinderInterval,
    flagFaceSum_staircaseProd fun ρ hρ =>
      (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z hρ).2,
    Finsupp.filter_add, Finsupp.filter_smul]
  -- The subcomplex of `atOne σ` is the staircase product of `σ` with `{1}` by definition, and the
  -- vertex type of the cylinder is `X.triangulation.ι ×ₗ Fin 2` by definition, but not
  -- syntactically; the decidability instances of the restrictions are matched up to defeq too.
  erw [filter_mem_orderedProdLex_staircaseProd, filter_mem_orderedProdLex_staircaseProd, hg, hf,
    hdg]
  rw [map_zero, zero_add, staircaseProd_single_single, mul_one,
    staircaseProdFinset_singleton_right (X.triangulation.K.isRelLowerSet_faces.prop_of_mem
      σ.property), smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The incidence map of the cylinder at `σ × {1}`.** For a top simplex `σ` of the
triangulation of `X` and an orientation `z` of `X`, the incidence map of `X.cylinder` from
`interval ⊤` to `atOne σ` sends the orientation `z ⊠ [0, 1]`
(`PLCell.orientationCylinderInterval`) to an orientation of `atOne σ` which, read in the face of
the cylinder at `atOne σ` (`PLCell.faceOrientationEquiv`) and transported along its
identification `PLCell.cylinderFaceAtOneIso` with the standard simplex on `σ`, is
`(-1) ^ X.dim ⊤` times the coefficient of `z` on `σ`, times the standard generator
`PLCell.stdSimplexOrientation ⊤`. -/
theorem orientationEquiv_cylinderFaceAtOneIso_incidence_atOne {σ : Face X.triangulation.K}
    (hlt : (atOne σ : X.cylinder.Idx) < (interval ⊤ : X.CylinderIdx))
    (hdim : X.cylinder.dim (interval ⊤ : X.CylinderIdx) =
      X.cylinder.dim (atOne σ : X.CylinderIdx) + 1)
    (z : X.orientation ⊤) :
    (cylinderFaceAtOneIso σ).orientationEquiv (OrderIso.map_top _)
        ((X.cylinder.faceOrientationEquiv (atOne σ : X.CylinderIdx) ⊤).symm
          (X.cylinder.incidence hlt hdim (X.orientationCylinderInterval ⊤ z))) =
      ((-1 : ℤ) ^ X.dim ⊤ * toFinsetFinsupp ℤ (X.dim ⊤) z.val σ.val) •
        stdSimplexOrientation (⊤ : (stdSimplex σ.val).Idx) := by
  classical
  -- The vertices of the face are finite, since those of a triangulation are.
  let := Fintype.ofFinite (X.cylinder.face (atOne σ : X.CylinderIdx)).triangulation.ι
  set c := (-1 : ℤ) ^ X.dim ⊤ * toFinsetFinsupp ℤ (X.dim ⊤) z.val σ.val
  set y := (X.cylinder.faceOrientationEquiv (atOne σ : X.CylinderIdx) ⊤).symm
    (X.cylinder.incidence hlt hdim (X.orientationCylinderInterval ⊤ z))
  -- As a function on finite sets of vertices of the face, `y` is `c` on the set of all vertices.
  have hy : toFinsetFinsupp ℤ _ y.val = Finsupp.single univ c := by
    refine Finsupp.mapDomain_injective
      (Finset.map_injective (X.cylinder.faceVertexEmb (atOne σ : X.CylinderIdx))) ?_
    refine (toFinsetFinsupp_faceOrientationEquiv y).symm.trans ?_
    refine (congrArg (fun w => toFinsetFinsupp ℤ _ (Subtype.val w))
      (LinearEquiv.apply_symm_apply _ _)).trans ?_
    refine (toFinsetFinsupp_incidence_orientationCylinderInterval_atOne hlt hdim z).trans ?_
    rw [Finsupp.mapDomain_single]
    congr 1
    ext v
    rw [mem_image, mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(cylinderFaceAtOneVertexEquiv σ).symm ⟨a, ha⟩, mem_univ _,
        (faceVertexEmb_apply _).trans (coe_cylinderFaceAtOneVertexEquiv_symm_apply σ _)⟩
    · rintro ⟨w, -, rfl⟩
      refine ⟨(cylinderFaceAtOneVertexEquiv σ w).val, (cylinderFaceAtOneVertexEquiv σ w).property,
        ?_⟩
      rw [faceVertexEmb_apply, ← coe_cylinderFaceAtOneVertexEquiv_symm_apply,
        Equiv.symm_apply_apply]
  refine Subtype.ext (toFinsetFinsupp_injective ?_)
  rw [Submodule.coe_smul, map_zsmul, toFinsetFinsupp_stdSimplexOrientation, coe_top_stdSimplex]
  refine (Iso.toFinsetFinsupp_orientationEquiv_apply _
    (φ := (cylinderFaceAtOneVertexEquiv σ).toEmbedding)
    (stdSimplex_e_symm_cylinderFaceAtOneIso_val σ)
    (fun _ _ => (strictMono_cylinderFaceAtOneVertexEquiv σ).strictMonoOn _) _ y).trans ?_
  rw [hy, Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  -- The bijection of vertices maps the set of all vertices of the face onto `σ`.
  congr 1
  ext a
  simp only [mem_map, mem_univ, true_and, iff_true]
  exact ⟨(cylinderFaceAtOneVertexEquiv σ).symm a,
    (cylinderFaceAtOneVertexEquiv σ).apply_symm_apply a⟩

end PLCell

end SymplecticGeometry

end
