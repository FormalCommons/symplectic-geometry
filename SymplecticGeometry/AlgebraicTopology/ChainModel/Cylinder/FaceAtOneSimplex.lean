/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Enum
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.IsoFace

/-!
# The end `1` of the cylinder of a cell, read as standard simplices

For a cell `X` and a face `σ` of its triangulating complex, the face of `X.cylinder` at
`σ × {1}` is the standard simplex on the vertices of `σ`
(`SymplecticGeometry.PLCell.cylinderFaceAtOneIso`), and the increasing identification
`SymplecticGeometry.PLCell.stdSimplexIsoSimplex` reads that as the standard simplex
`PLCell.simplex n`, for `σ` with `n + 1` vertices. This file shows that the composite
`cylinderFaceAtOneIso σ ≫ stdSimplexIsoSimplex h` is compatible with the faces around it, as
`SymplecticGeometry.PLCell.cylinderFaceAtOneSimplexIso` is for the standard simplex:

* its map of strata sends `τ × {1}` to a set of as many vertices as `τ`;
* at a stratum `τ × {1}` of the face, its face followed by `PLCell.simplexFaceIso` is
  `faceFaceIso` of `X.cylinder` followed by the composite for `τ`;
* at the end `σ × {1}` of the face of `X.cylinder` at `s × Δ¹`, the composite for `σ` agrees with
  the composite for the face `SymplecticGeometry.PLCell.facePreimage σ` of `X.face s`, through
  `SymplecticGeometry.PLCell.cylinderFaceIntervalIso`;
* for an isomorphism of cells `f` realized by `e`, strictly increasing on `σ`, the face at
  `σ × {1}` of the cylinder of `f` carries the composite for `faceOrderIso f e he σ` to the
  composite for `σ`.

Each follows from the corresponding statement for `cylinderFaceAtOneIso`
(`SymplecticGeometry.PLCell.cylinderFaceAtOneIso_face_comp_stdSimplexFaceIso`,
`SymplecticGeometry.PLCell.faceFaceIso_comp_cylinderFaceAtOneIso`,
`SymplecticGeometry.PLCell.Iso.cylinder_face_atOne_comp_cylinderFaceAtOneIso`) and the
uniqueness of increasing enumerations (`SymplecticGeometry.PLCell.stdSimplexEnum_unique`,
`SymplecticGeometry.PLCell.stdSimplexCongr_comp_stdSimplexIsoSimplex`). They are what the end
`X × {1}` of the cylinder needs to be glued from standard simplices, as in Pardon's description of
the faces of `X × [0, 1]` [Pardon2016, §8.7].

## Main results

* `PLCell.card_coe_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex_idxIso_apply`:
  the map of strata keeps the number of vertices.
* `PLCell.cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex_face_comp_simplexFaceIso`:
  the faces of the composite.
* `PLCell.faceFaceIso_comp_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex`:
  the end `1` of the face at `s × Δ¹`.
* `PLCell.Iso.cylinder_face_atOne_comp_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex`:
  the face at `σ × {1}` of the cylinder of an isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

universe u

open CategoryTheory TauCeti.SetLike

namespace SymplecticGeometry

namespace PLCell

open CylinderIdx

variable {X : PLCell.{u}} {σ : Face X.triangulation.K} {n : ℕ}

/-- The map of strata of `cylinderFaceAtOneIso σ ≫ stdSimplexIsoSimplex h` sends a stratum
`τ × {1}` of the face of the cylinder at `σ × {1}` to a set with as many vertices as `τ`. -/
theorem card_coe_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex_idxIso_apply
    (h : Fintype.card σ.val = n + 1) {t : (X.cylinder.face (atOne σ : X.CylinderIdx)).Idx}
    {τ : Face X.triangulation.K} (ht : t.val = atOne τ) :
    ((cylinderFaceAtOneIso σ ≫ stdSimplexIsoSimplex h).idxIso t).val.card = τ.val.card := by
  rw [comp_idxIso, OrderIso.trans_apply, card_coe_stdSimplexIsoSimplex_idxIso_apply,
    card_coe_cylinderFaceAtOneIso_idxIso_apply ht]

/-- The faces of `cylinderFaceAtOneIso σ ≫ stdSimplexIsoSimplex h`: for a stratum `t = τ × {1}`
of the face of the cylinder at `σ × {1}`, the face of the composite at `t`, followed by
`simplexFaceIso` at the image of `t` (and the isomorphism `eqToHom` between standard simplices of
equal dimensions), is the isomorphism `faceFaceIso` of a face of a face with a face, followed by
the isomorphism `eqToHom` between the faces of the cylinder at `t` and at `τ × {1}` and by the
composite `cylinderFaceAtOneIso τ ≫ stdSimplexIsoSimplex h'` for `τ`. -/
@[reassoc]
theorem cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex_face_comp_simplexFaceIso
    (h : Fintype.card σ.val = n + 1) (t : (X.cylinder.face (atOne σ : X.CylinderIdx)).Idx)
    {τ : Face X.triangulation.K} (ht : t.val = atOne τ) {m : ℕ}
    (h' : Fintype.card τ.val = m + 1) :
    (cylinderFaceAtOneIso σ ≫ stdSimplexIsoSimplex h).face t ≫
        simplexFaceIso n ((cylinderFaceAtOneIso σ ≫ stdSimplexIsoSimplex h).idxIso t) ≫
        eqToHom (congrArg simplex (by
          rw [card_coe_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex_idxIso_apply h ht,
            ← Fintype.card_coe, h', Nat.add_sub_cancel])) =
      X.cylinder.faceFaceIso (atOne σ : X.CylinderIdx) t ≫
        eqToHom (congrArg X.cylinder.face ht) ≫ cylinderFaceAtOneIso τ ≫
        stdSimplexIsoSimplex h' := by
  set U := (cylinderFaceAtOneIso σ ≫ stdSimplexIsoSimplex h).idxIso t with hU
  have hc : U.val.card - 1 + 1 = m + 1 := by
    rw [card_coe_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex_idxIso_apply h ht,
      ← Fintype.card_coe, h', Nat.add_sub_cancel]
  -- The vertices of `U`, read in `X`, lie in `τ`.
  have hmem (v : ULift.{u} (Fin (n + 1))) (hv : v ∈ U.val) :
      (stdSimplexEnum h v).val ∈ τ.val := by
    rw [hU, comp_idxIso, OrderIso.trans_apply, coe_stdSimplexIsoSimplex_idxIso_apply] at hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
    simpa using (mem_coe_cylinderFaceAtOneIso_idxIso_apply_iff ht).mp ha
  -- So `j ↦ stdSimplexEnum h (simplexEnum U j)`, read in `τ`, is the increasing enumeration
  -- of `τ`.
  have he := stdSimplexEnum_unique h'
    (f := fun j => ⟨(stdSimplexEnum h (simplexEnum U ⟨Fin.cast hc.symm j.down⟩)).val,
      hmem _ (simplexEnum_mem U _)⟩)
    fun _ _ hij => Subtype.coe_lt_coe.mp ((stdSimplexEnum h).strictMono ((simplexEnum U).strictMono
      (ULift.up_lt.mpr (Fin.cast_strictMono hc.symm hij))))
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [comp_apply, comp_apply, weights_eqToHom_simplex_apply (Nat.succ_injective hc),
    weights_simplexFaceIso_apply, Iso.face_apply_coe, comp_apply,
    weights_stdSimplexIsoSimplex_apply, weights_cylinderFaceAtOneIso_apply, comp_apply,
    comp_apply, comp_apply, weights_stdSimplexIsoSimplex_apply, weights_cylinderFaceAtOneIso_apply,
    eqToHom_face_apply_coe ht, faceFaceIso_apply_coe, ← he]

/-- The end `1` of the face of the cylinder at `s × Δ¹`, read as standard simplices: for a face
`σ` of the subcomplex of `s`, `faceFaceIso` of `X.cylinder` at `σ × {1}`, followed by
`cylinderFaceAtOneIso σ ≫ stdSimplexIsoSimplex h`, is the face of `cylinderFaceIntervalIso X s`
at `σ × {1}`, followed by the isomorphism `eqToHom` between faces of `(X.face s).cylinder` and
the composite `cylinderFaceAtOneIso τ ≫ stdSimplexIsoSimplex h'` for the face
`τ = facePreimage σ` of `X.face s` that `σ` is a copy of. -/
@[reassoc]
theorem faceFaceIso_comp_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex {s : X.Idx}
    (hσ : (atOne σ : X.CylinderIdx) ≤ interval s) (h : Fintype.card σ.val = n + 1)
    (h' : Fintype.card (facePreimage σ.val (atOne_le_interval_iff.mp hσ)).val = n + 1) :
    X.cylinder.faceFaceIso (interval s : X.CylinderIdx) ⟨atOne σ, hσ⟩ ≫
        cylinderFaceAtOneIso σ ≫ stdSimplexIsoSimplex h =
      (cylinderFaceIntervalIso X s).face ⟨atOne σ, hσ⟩ ≫
        eqToHom (congrArg (X.face s).cylinder.face
          (cylinderFaceIntervalIso_idxIso_apply_atOne hσ)) ≫
        cylinderFaceAtOneIso (facePreimage σ.val (atOne_le_interval_iff.mp hσ)) ≫
        stdSimplexIsoSimplex h' := by
  rw [faceFaceIso_comp_cylinderFaceAtOneIso_assoc,
    stdSimplexCongr_comp_stdSimplexIsoSimplex _ ?_ h' h]
  -- The bijection of the vertices of `facePreimage σ` with those of `σ` is `faceVertexEmb`.
  intro a b hab
  rw [← Subtype.coe_lt_coe]
  simpa using X.strictMono_faceVertexEmb hab

namespace Iso

variable {Y : PLCell.{u}} (f : X ⟶ Y) (e : X.triangulation.ι ≃ Y.triangulation.ι)
  (he : X.triangulation.Realizes Y.triangulation e f)

/-- The face of the cylinder of `f` at `σ × {1}`, read as standard simplices: for `e` strictly
increasing on `σ`, the face of the cylinder of `f` at `σ × {1}`, followed by the isomorphism
`eqToHom` along `cylinder_idxIso_atOne` and the composite
`cylinderFaceAtOneIso τ ≫ stdSimplexIsoSimplex h'` for `τ = faceOrderIso f e he σ`, is the
composite `cylinderFaceAtOneIso σ ≫ stdSimplexIsoSimplex h` for `σ`. -/
@[reassoc]
theorem cylinder_face_atOne_comp_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex
    (hσ : StrictMonoOn e (σ.val : Set X.triangulation.ι)) (h : Fintype.card σ.val = n + 1)
    (h' : Fintype.card (faceOrderIso f e he σ).val = n + 1) :
    (cylinder f e he).face (atOne σ : X.CylinderIdx) ≫
        eqToHom (congrArg Y.cylinder.face (cylinder_idxIso_atOne f e he σ)) ≫
        cylinderFaceAtOneIso (faceOrderIso f e he σ) ≫ stdSimplexIsoSimplex h' =
      cylinderFaceAtOneIso σ ≫ stdSimplexIsoSimplex h := by
  rw [cylinder_face_atOne_comp_cylinderFaceAtOneIso_assoc,
    stdSimplexCongr_comp_stdSimplexIsoSimplex _ ?_ h]
  -- The bijection of the vertices of `σ` with those of its image is `e`, increasing on `σ`.
  intro a b hab
  rw [← Subtype.coe_lt_coe]
  simpa using hσ a.property b.property hab

end Iso

end PLCell

end SymplecticGeometry

end
