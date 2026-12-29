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
`SymplecticGeometry.PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation`). In the
cylinder MF-set of `a`, the face of the cylinder on `τ.cell i` at `σ × {1}` is read on the same
transported standard orientation of `σ`
(`SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_atOne`).

The file also compares the orientations of a simplex `ρ` in the face of `τ.cell i` at `s` and of
its image `ρ'` in `τ.cell (Y.faceIdx i s)` under `τ.faceIso i s`
(`MFSet.Triangulation.SimplexAssignment.orientationEquiv_iso_faceOrderIso_stdSimplexOrientation`):
when `τ.vertexEquiv i s` is increasing on the simplex of the face that `ρ` comes from, the
transported standard orientation of `ρ'`, read in `S.cell (a.idx i ρ)` along
`a.idx_faceOrderIso`, is that of `ρ`.
The proof reads the compatibility `a.iso_faceOrderIso` on standard simplices
(`MFSet.Triangulation.SimplexAssignment.stdSimplexCongr_comp_iso_faceOrderIso`), through
`SymplecticGeometry.PLCell.Iso.cylinder_face_atOne_comp_cylinderFaceAtOneIso` and
`SymplecticGeometry.PLCell.faceFaceIso_comp_cylinderFaceAtOneIso`, as
`SymplecticGeometry.MFSet.Triangulation.cylinder_faceIso_face_atOne_comp_stdSimplexIsoSimplex`
does for the assignment by dimension.

## Main results

* `MFSet.Triangulation.SimplexAssignment.orientationEquiv_faceCoeff_stdSimplexOrientation`: the
  face coefficient of the transported standard orientation of a simplex.
* `MFSet.Triangulation.SimplexAssignment.stdSimplexCongr_comp_iso_faceOrderIso`: the
  compatibility of an assignment of simplices with faces, read on standard simplices.
* `MFSet.Triangulation.SimplexAssignment.orientationEquiv_iso_faceOrderIso_stdSimplexOrientation`:
  the transported standard orientations of a simplex in a face of a cell and of its image.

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

/-- **The compatibility of an assignment of simplices with faces, on standard simplices.** Let `ρ`
be a simplex of the triangulation of `τ.cell i` in the face at `s`, `ρ''` the simplex of the
triangulation of the face at `s` that it comes from, and `ρ'` the image of `ρ''` in the
triangulation of `τ.cell (Y.faceIdx i s)` under `τ.faceIso i s`. Precomposed with the isomorphisms
of standard simplices along the bijections of vertices `ρ'' ≃ ρ'` (through `τ.vertexEquiv i s`) and
`ρ'' ≃ ρ` (through `faceVertexEmb s`), the map `a.iso (Y.faceIdx i s) ρ'`, followed by the
identification of cells along `a.idx_faceOrderIso`, and the map `a.iso i ρ` agree. This is
`a.iso_faceOrderIso` with the cylinders cancelled. -/
theorem stdSimplexCongr_comp_iso_faceOrderIso (a : τ.SimplexAssignment S) (i : Y.ι)
    (s : (τ.cell i).Idx) {ρ : Face (τ.cell i).triangulation.K}
    (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s) :
    stdSimplexCongr
        (((facePreimage ρ.val (atOne_le_interval_iff.mp hc)).val.equivMap
          (τ.vertexEquiv i s).toEmbedding).trans
          (Finset.equivOfEq (Iso.faceOrderIso_apply_val (τ.faceIso i s) (τ.vertexEquiv i s)
            (τ.realizes_faceIso i s) (facePreimage ρ.val (atOne_le_interval_iff.mp hc))).symm)) ≫
      a.iso (Y.faceIdx i s) (Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s)
        (τ.realizes_faceIso i s) (facePreimage ρ.val (atOne_le_interval_iff.mp hc))) ≫
      eqToHom (congrArg S.cell (a.idx_faceOrderIso i s ρ hc)) =
    stdSimplexCongr
        (((facePreimage ρ.val (atOne_le_interval_iff.mp hc)).val.equivMap
          ((τ.cell i).faceVertexEmb s)).trans
          (Finset.equivOfEq (map_coe_facePreimage ρ.val (atOne_le_interval_iff.mp hc)))) ≫
      a.iso i ρ := by
  set f := τ.faceIso i s
  set e := τ.vertexEquiv i s
  set he := τ.realizes_faceIso i s
  set ρ'' := facePreimage ρ.val (atOne_le_interval_iff.mp hc)
  let t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx := ⟨atOne ρ, hc⟩
  have h2 : (cylinderFaceIntervalIso (τ.cell i) s).idxIso t = atOne ρ'' :=
    cylinderFaceIntervalIso_idxIso_apply_atOne hc
  refine (cancel_epi ((cylinderFaceIntervalIso (τ.cell i) s).face t ≫
    eqToHom (congrArg ((τ.cell i).face s).cylinder.face h2) ≫ cylinderFaceAtOneIso ρ'')).mp ?_
  have h := a.iso_faceOrderIso i s t hc rfl
  rw [Iso.face_comp, (comp_eqToHom_iff _ _ _).mp (eqToHom_naturality (Iso.face _) h2)] at h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp] at h ⊢
  rw [← Iso.cylinder_face_atOne_comp_cylinderFaceAtOneIso_assoc f e he ρ'']
  refine h.trans ?_
  rw [← faceFaceIso_comp_cylinderFaceAtOneIso_assoc (X := τ.cell i) hc]

/-- **The standard orientations of a simplex and of its image in a face of `Y`.** Let `ρ` be a
simplex of the triangulation of `τ.cell i` in the face at `s`, and `ρ'` its image in the
triangulation of `τ.cell (Y.faceIdx i s)` under `τ.faceIso i s`. If `τ.vertexEquiv i s` is
increasing on `facePreimage ρ`, the simplex of the triangulation of the face at `s` that `ρ`
comes from (as it is when `τ` is ordered, `SymplecticGeometry.MFSet.Triangulation.isOrdered_def`),
then the transport along `a.iso (Y.faceIdx i s) ρ'` of the standard generator of the standard
simplex on the vertices of `ρ'`, read in `S.cell (a.idx i ρ)` along `a.idx_faceOrderIso`, is the
transport along `a.iso i ρ` of the standard generator for `ρ`. -/
theorem orientationEquiv_iso_faceOrderIso_stdSimplexOrientation (a : τ.SimplexAssignment S)
    (i : Y.ι) (s : (τ.cell i).Idx) {ρ : Face (τ.cell i).triangulation.K}
    (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s)
    (hmono : StrictMonoOn (τ.vertexEquiv i s)
      ((facePreimage ρ.val (atOne_le_interval_iff.mp hc)).val : Set _)) :
    PLCell.Iso.orientationEquiv (eqToHom (congrArg S.cell (a.idx_faceOrderIso i s ρ hc)))
        (OrderIso.map_top _)
        ((a.iso (Y.faceIdx i s) (Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s)
            (τ.realizes_faceIso i s)
            (facePreimage ρ.val (atOne_le_interval_iff.mp hc)))).orientationEquiv
          (OrderIso.map_top _) (stdSimplexOrientation ⊤)) =
      (a.iso i ρ).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤) := by
  set f := τ.faceIso i s
  set e := τ.vertexEquiv i s
  set he := τ.realizes_faceIso i s
  set ρ'' := facePreimage ρ.val (atOne_le_interval_iff.mp hc)
  set ρ' := Iso.faceOrderIso f e he ρ''
  -- The vertices of `ρ''` are those of `ρ` through `faceVertexEmb`, and those of `ρ'` through `e`,
  -- in the same order.
  let E₁ : ρ''.val ≃o ρ.val :=
    { toEquiv := (ρ''.val.equivMap ((τ.cell i).faceVertexEmb s)).trans
        (Finset.equivOfEq (map_coe_facePreimage ρ.val (atOne_le_interval_iff.mp hc)))
      map_rel_iff' := ((τ.cell i).strictMono_faceVertexEmb (s := s)).le_iff_le }
  let E₂ : ρ''.val ≃o ρ'.val :=
    { toEquiv := (ρ''.val.equivMap e.toEmbedding).trans
        (Finset.equivOfEq (Iso.faceOrderIso_apply_val f e he ρ'').symm)
      map_rel_iff' := fun {x y} => hmono.le_iff_le x.property y.property }
  have H := a.stdSimplexCongr_comp_iso_faceOrderIso i s hc
  -- The goal is not type-correct at the transparency of `rw`, so the steps are terms, as above.
  refine (congrArg _ (congrArg _ (PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation
    E₂ (OrderIso.map_top _)).symm)).trans ?_
  refine (congrArg _ (PLCell.Iso.orientationEquiv_comp_apply _ _ _ _ _)).trans ?_
  refine (PLCell.Iso.orientationEquiv_comp_apply _ _ _ _ _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    ((Category.assoc _ _ _).trans H) _ (OrderIso.map_top _)) _).trans ?_
  refine (PLCell.Iso.orientationEquiv_comp_apply _ _ (OrderIso.map_top _) (OrderIso.map_top _)
    _).symm.trans ?_
  exact congrArg _ (PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation E₁ _)

end Triangulation.SimplexAssignment

end MFSet

end SymplecticGeometry

end
