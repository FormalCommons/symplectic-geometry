/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.FaceCoeff.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.TriangulationCylinder
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.StdSimplexFace

/-!
# Face coefficients along an assignment of simplices

Let `τ` be a triangulation of an MF-set `Y` and `a : τ.SimplexAssignment S` an assignment of its
simplices to an MF-set `S`. Each simplex `σ` of the triangulation of `τ.cell i` gives an
orientation of the greatest stratum of `S.cell (a.idx i σ)`: the standard generator of the
standard simplex on the vertices of `σ`, transported along `a.iso i σ`. This file computes the
face coefficients of `S` on these orientations
(`MFSet.Triangulation.SimplexAssignment.orientationEquiv_faceCoeff_stdSimplexOrientation`).
At the stratum of `S.cell (a.idx i σ)` that `a` makes of the face `ρ` of `σ` opposite to a vertex
`v`, the face coefficient sends the orientation of `σ` to `(-1) ^ #{w ∈ σ | w < v}` times the
orientation of `ρ`, once the cells of `S` at the face index and at `a.idx i ρ` are identified
along `a.faceIdx_idx`. These are the signs of the simplicial boundary, which is what a map of
chains along `a` needs to commute with the differentials.

The proof reads the face coefficient on the standard simplex on the vertices of `σ`
(`SymplecticGeometry.MFSet.faceCoeff_orientationEquiv_stdSimplexOrientation`, from the incidence
of the standard simplex, `SymplecticGeometry.PLCell.stdSimplex_incidence`), and then matches the
face of the standard simplex with the standard simplex on the vertices of `ρ` through the
compatibility `a.faceIso_iso` of `a` with faces and through
`SymplecticGeometry.PLCell.cylinderFaceAtOneIso_face_comp_stdSimplexFaceIso`, along which the
standard generators correspond
(`SymplecticGeometry.PLCell.Iso.orientationEquiv_stdSimplexFaceIso_stdSimplexOrientation`,
`SymplecticGeometry.PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation`). The
same steps, for the assignment by dimension and in the cylinder MF-set, are those of
`SymplecticGeometry.MFSet.Triangulation.faceCoeff_cylinderGenerator_atOne`.

## Main results

* `MFSet.Triangulation.SimplexAssignment.orientationEquiv_faceCoeff_stdSimplexOrientation`: the
  face coefficient of the transported standard orientation of a simplex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti.SetLike Finset

namespace SymplecticGeometry

universe u

namespace MFSet

open PLCell PLCell.CylinderIdx

variable {Y S : MFSet.{u}} {τ : Y.Triangulation}

namespace Triangulation.SimplexAssignment

/-- **The face coefficients along an assignment of simplices.** Let `σ` be a simplex of the
triangulation of `τ.cell i`, `v` a vertex of the triangulation, and `ρ` the face of `σ` with the
vertices of `σ` other than `v`, given by the stratum `t` of the face of the cylinder of `τ.cell i`
at `σ × {1}` with `t.val = ρ × {1}`, whose image in `S.cell (a.idx i σ)` has codimension one (so
`v` is a vertex of `σ`, since otherwise `ρ = σ`). The coefficient of the face of
`S.cell (a.idx i σ)` at the image of `t`, read in `S.cell (a.idx i ρ)` along `a.faceIdx_idx`, sends
the transport along `a.iso i σ` of the standard generator of the standard simplex on the vertices
of `σ` to `(-1) ^ #{w ∈ σ | w < v}` times the transport along `a.iso i ρ` of the standard generator
for `ρ`. -/
theorem orientationEquiv_faceCoeff_stdSimplexOrientation (a : τ.SimplexAssignment S) (i : Y.ι)
    (σ : Face (τ.cell i).triangulation.K)
    (t : ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (ht : t.val = atOne ρ) {v : (τ.cell i).triangulation.ι}
    (hρ : ρ.val = σ.val.erase v)
    (hs : (S.cell (a.idx i σ)).dim ⊤ =
      (S.cell (a.idx i σ)).dim ((cylinderFaceAtOneIso σ ≫ a.iso i σ).idxIso t) + 1) :
    PLCell.Iso.orientationEquiv (eqToHom (congrArg S.cell (a.faceIdx_idx i σ t ht)))
        (OrderIso.map_top _)
        (S.faceCoeff (a.idx i σ) ((cylinderFaceAtOneIso σ ≫ a.iso i σ).idxIso t) hs
          ((a.iso i σ).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤))) =
      (-1 : ℤ) ^ #{w ∈ σ.val | w < v} •
        (a.iso i ρ).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤) := by
  -- If `v` were not a vertex of `σ`, then `ρ = σ` and `t` would be the greatest stratum, which is
  -- not of codimension one.
  have hv : v ∈ σ.val := by
    by_contra hv
    obtain rfl : ρ = σ := Subtype.ext (hρ.trans (erase_eq_of_notMem hv))
    have htop : t = ⊤ :=
      Subtype.ext (ht.trans (PLCell.coe_top_face (X := (τ.cell i).cylinder)).symm)
    rw [htop, OrderIso.map_top] at hs
    omega
  set V := (cylinderFaceAtOneIso σ).idxIso t
  have hvV : (⟨v, hv⟩ : σ.val) ∉ V.val := by
    rw [mem_coe_cylinderFaceAtOneIso_idxIso_apply_iff ht, hρ]
    exact notMem_erase v σ.val
  have hV : (⊤ : (PLCell.stdSimplex σ.val).Idx).val = insert ⟨v, hv⟩ V.val := by
    ext w
    rw [coe_top_stdSimplex, mem_insert, mem_coe_cylinderFaceAtOneIso_idxIso_apply_iff ht, hρ,
      mem_erase]
    simp only [mem_univ, true_iff]
    exact (eq_or_ne w ⟨v, hv⟩).imp_right fun h => ⟨fun h' => h (Subtype.ext h'), w.property⟩
  have hcard :
      #{w ∈ (⊤ : (PLCell.stdSimplex σ.val).Idx).val | w < ⟨v, hv⟩} = #{w ∈ σ.val | w < v} := by
    rw [coe_top_stdSimplex, ← card_map (Function.Embedding.subtype _)]
    congr 1
    ext w
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨w', hw', h⟩ => h ▸ ⟨w'.property, hw'⟩, fun ⟨hw, hw'⟩ => ⟨⟨w, hw⟩, hw', rfl⟩⟩
  -- The vertices of `V` are those of `ρ`, through the inclusion of `σ`, in the same order.
  let E : V.val ≃o ρ.val :=
    { toEquiv := (Equiv.subtypeEquivRight (q := fun j : σ.val => j.val ∈ ρ.val)
          fun _ => mem_coe_cylinderFaceAtOneIso_idxIso_apply_iff ht).trans
        (Equiv.subtypeSubtypeEquivSubtype fun hj =>
          face_le_iff.mp (atOne_le_atOne_iff.mp (ht ▸ t.property)) hj)
      map_rel_iff' := Iff.rfl }
  have H : ((a.iso i σ).face V ≫ S.faceIso (a.idx i σ) ((a.iso i σ).idxIso V)) ≫
      eqToHom (congrArg S.cell (a.faceIdx_idx i σ t ht)) =
      stdSimplexFaceIso V ≫ stdSimplexCongr E.toEquiv ≫ a.iso i ρ := by
    refine (cancel_epi ((cylinderFaceAtOneIso σ).face t)).mp ?_
    have h := a.faceIso_iso i σ t ht
    rw [Iso.face_comp] at h
    -- The faces of `S.cell (a.idx i σ)` that `Iso.face_comp` relates by `eqToHom` are at the same
    -- stratum by definition (`PLCell.comp_idxIso`), so the `eqToHom` is an identity, which only
    -- `erw` sees.
    simp only [Category.assoc] at h ⊢
    erw [eqToHom_refl, Category.id_comp] at h
    refine h.trans ?_
    rw [← reassoc_of% (cylinderFaceAtOneIso_face_comp_stdSimplexFaceIso t ht)]
  refine (congrArg _ (faceCoeff_orientationEquiv_stdSimplexOrientation (a.idx i σ) (a.iso i σ)
    hvV hV hs)).trans ?_
  refine (map_zsmul _ _ _).trans ?_
  rw [hcard]
  refine congrArg (_ • ·) ?_
  -- The goal is not type-correct at the transparency of `rw`, since the stratum `⊤` of the face of
  -- the standard simplex at `V` is a stratum below `V` only by unfolding; so the steps are terms.
  refine (PLCell.Iso.orientationEquiv_comp_apply _ _ _ _ _).trans ?_
  refine (LinearEquiv.congr_fun
    (PLCell.Iso.orientationEquiv_congr H _ (OrderIso.map_top _)) _).trans ?_
  refine (PLCell.Iso.orientationEquiv_comp_apply _ _ (OrderIso.map_top _) (OrderIso.map_top _)
    _).symm.trans ?_
  refine (congrArg _ (PLCell.Iso.orientationEquiv_stdSimplexFaceIso_stdSimplexOrientation V)).trans
    ?_
  refine (PLCell.Iso.orientationEquiv_comp_apply _ _ (OrderIso.map_top _) (OrderIso.map_top _)
    _).symm.trans ?_
  exact congrArg _ (PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation E _)

end Triangulation.SimplexAssignment

end MFSet

end SymplecticGeometry

end
