/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Singular
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom

/-!
# The faces of the generators of the chains of the MF-set of singular simplices

The MF-set `SymplecticGeometry.MFSet.singular B` of singular simplices of a space `B` has the
cells, face identifications and hence face coefficients of the standard simplicial MF-set
`SymplecticGeometry.MFSet.simplicial`. So, as for `simplicial`
(`SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_simplicialGenerator`), the face of a
generator of its chains on a space `X` at the face of the standard `(n + 1)`-simplex opposite to
the vertex `i`, on the standard generator through the face coefficient, is `(-1) ^ i` times the
generator whose singular simplex and map are those of the generator composed with the inclusion
`PLCell.simplexFacetIncl i` of that face [Pardon2016, §8.7].
The proof adapts that of
`SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_simplicialGenerator`.

Summing over the faces, the differential of the generator of `f` whose map is the identity of the
standard simplex is the alternating sum of the images, under the inclusions of the faces, of the
generators of the faces `f ∘ dⁱ` whose maps are identities
(`SymplecticGeometry.MFSet.chains_d_chainsLof_singular`).

## Main results

* `SymplecticGeometry.MFSet.singular_faceCoeff_stdSimplexOrientation`: the face coefficients of
  `singular B` at the faces opposite to the vertices are the signs `(-1) ^ i`.
* `SymplecticGeometry.MFSet.singular_faceIdx_simplexFacet`: the face of a singular simplex `f`
  opposite to the vertex `i` is `f ∘ PLCell.simplexFacetIncl i`.
* `SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_singular`: the faces of a generator of the
  chains of `singular B`.
* `SymplecticGeometry.MFSet.chains_d_chainsLof_singular`: the differential of the generator of a
  singular simplex with the identity map.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace SymplecticGeometry.MFSet

universe u v w

variable {B : Type u} [TopologicalSpace B] {X : Type v} [TopologicalSpace X]
  (R : Type w) [CommRing R]

/-- The **face coefficients of the MF-set of singular simplices** are those of the standard
simplicial MF-set: at the face `PLCell.simplexFacet i` of a singular `(n + 1)`-simplex `f`
opposite to the vertex `i`, the face coefficient sends the standard generator of the top stratum
to `(-1) ^ i` times the standard generator of the top stratum of the standard simplex of dimension
`(simplexFacet i).card - 1`. -/
theorem singular_faceCoeff_stdSimplexOrientation {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B))
    (i : Fin (n + 2))
    (hdim : ((singular B).cell ⟨⟨n + 1⟩, f⟩).dim ⊤ =
      ((singular B).cell ⟨⟨n + 1⟩, f⟩).dim (PLCell.simplexFacet i) + 1) :
    (singular B).faceCoeff ⟨⟨n + 1⟩, f⟩ (PLCell.simplexFacet i) hdim
        (PLCell.stdSimplexOrientation ⊤) =
      (-1 : ℤ) ^ (i : ℕ) • PLCell.stdSimplexOrientation
        (⊤ : (PLCell.simplex.{u} ((PLCell.simplexFacet.{u} i).val.card - 1)).Idx) := by
  have hlt : PLCell.simplexFacet i < ⊤ := lt_top_iff_ne_top.mpr fun h => by
    rw [h] at hdim
    omega
  rw [← simplicial_faceCoeff_stdSimplexOrientation i hdim,
    faceCoeff_apply (Y := singular B) _ _ hdim hlt,
    faceCoeff_apply (Y := simplicial) _ _ hdim hlt]
  -- The cells and face identifications of `singular B` at `(n + 1, f)` are those of `simplicial`
  -- at `n + 1` by definition.
  rfl

/-- **The faces of a singular simplex.** The face of a singular `(n + 1)`-simplex `f` of `B` at
the face `PLCell.simplexFacet i` of the standard simplex opposite to the vertex `i` is the
singular `n`-simplex `f ∘ dⁱ`, where `dⁱ` is the inclusion `PLCell.simplexFacetIncl i` of that
face. -/
theorem singular_faceIdx_simplexFacet {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B))
    (i : Fin (n + 2)) :
    (singular B).faceIdx ⟨⟨n + 1⟩, f⟩ (PLCell.simplexFacet i) =
      ⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩ :=
  singular_sigma_ext (ULift.ext (PLCell.card_simplexFacet_sub_one i)) fun x => by
    simp [PLCell.simplexFacetIncl_apply, PLCell.eqToHom_apply]

/-- **The faces of a generator of the chains of the MF-set of singular simplices.** Let `f` be a
singular `(n + 1)`-simplex of `B` and `φ` a map from the standard `(n + 1)`-simplex to `X`. For
`i : Fin (n + 2)`, the summand of the face of the generator `(f, φ)` at the face of the standard
simplex opposite to `i`, on the standard generator through the face coefficient, is `(-1) ^ i`
times the summand of the generator `(f ∘ dⁱ, φ ∘ dⁱ)` on the standard generator, where `dⁱ` is
the inclusion `PLCell.simplexFacetIncl i` of that face. -/
theorem chainsLof_face_simplexFacet_singular {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B))
    (φ : C(PLCell.simplex.{u} (n + 1), X)) (i : Fin (n + 2)) (hs) :
    Family.chainsLof R
        ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, φ⟩ :
          ((singular B).cellMapFamily X).Generator (n + 1)).face (PLCell.simplexFacet i) hs)
        (1 ⊗ₜ (singular B).faceCoeff ⟨⟨n + 1⟩, f⟩ (PLCell.simplexFacet i) hs
          (PLCell.stdSimplexOrientation ⊤)) =
      (-1 : ℤ) ^ (i : ℕ) • Family.chainsLof R
        (⟨⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩, PLCell.simplex_dim_top,
          φ.comp (PLCell.simplexFacetIncl i)⟩ : ((singular B).cellMapFamily X).Generator n)
        (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤) := by
  have hval : _root_.cast
      (congrArg ((singular B).cellMapFamily X).obj (singular_faceIdx_simplexFacet f i))
      ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, φ⟩ :
          ((singular B).cellMapFamily X).Generator (n + 1)).face (PLCell.simplexFacet i) hs).val =
      (⟨⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩, PLCell.simplex_dim_top,
          φ.comp (PLCell.simplexFacetIncl i)⟩ : ((singular B).cellMapFamily X).Generator n).val :=
    (cast_continuousMap_eq_iff (singular_faceIdx_simplexFacet f i) _ _).mpr fun x => by
      rw [CellMapFamily.face_val_apply, ContinuousMap.comp_apply,
        PLCell.simplexFacetIncl_apply (n := n) i,
        eqToHom_symm_eqToHom_apply]
      -- The face identifications of `singular B` are `PLCell.simplexFaceIso` by definition.
      rfl
  rw [singular_faceCoeff_stdSimplexOrientation f i hs]
  exact Family.chainsLof_tmul_zsmul_of_idx_eq (singular_faceIdx_simplexFacet f i) hval
    (PLCell.Iso.orientationEquiv_eqToHom_simplex_stdSimplexOrientation
      (PLCell.card_simplexFacet_sub_one i)) 1 _

-- The differential sums over the strata of codimension one of a cell; this makes them a
-- `Fintype`.
attribute [local instance] PLCell.fintypeCodimOne in
/-- **The boundary of the standard generator of a singular simplex.** Let `f` be a singular
`(n + 1)`-simplex of `B`. The differential of the generator `(f, id)` of the chains of
`singular B` on the standard `(n + 1)`-simplex, on the standard generator, is the alternating sum
over the vertices `i` of the images, under the map of chains of the inclusion
`dⁱ = PLCell.simplexFacetIncl i` of the face opposite to `i`, of the generators `(f ∘ dⁱ, id)` on
the standard `n`-simplex, on the standard generator. -/
theorem chains_d_chainsLof_singular {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B)) :
    (((singular B).chains (PLCell.simplex.{u} (n + 1)) R).d (n + 1) n).hom
        (Family.chainsLof R
          (⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, ContinuousMap.id _⟩ :
            ((singular B).cellMapFamily (PLCell.simplex.{u} (n + 1))).Generator (n + 1))
          (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((chainsMap R (PLCell.simplexFacetIncl.{u} i)).f n).hom
          (Family.chainsLof R
            (⟨⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩, PLCell.simplex_dim_top,
              ContinuousMap.id _⟩ :
              ((singular B).cellMapFamily (PLCell.simplex.{u} n)).Generator n)
            (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) := by
  have hs := PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one.{u} (n := n)
  rw [Family.chains_d_chainsLof_tmul]
  refine (PLCell.finsum_codimOne_simplex.{u} _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (chainsLof_face_simplexFacet_singular R f (ContinuousMap.id _) i (hs i)).trans ?_
  rw [chainsMap_f_chainsLof_apply, ContinuousMap.id_comp]
  -- The generator with the map `dⁱ` is the image under `dⁱ` of the generator with the identity
  -- (`CellMapFamily.postcomp_mk_id`), which `rw` does not match: that generator is read on
  -- `PLCell.simplex n`, the cell of its index only by definition.
  rfl

end SymplecticGeometry.MFSet

end
