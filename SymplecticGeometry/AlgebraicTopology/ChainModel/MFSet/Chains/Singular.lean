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
(`SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_simplicialGenerator`), for any family `F`
over `singular B`, the face of a generator `(f, x)` of the chains of `F` at the face of the
standard `(n + 1)`-simplex opposite to the vertex `i`, on the standard generator through the face
coefficient, is `(-1) ^ i` times the generator of index `f ∘ dⁱ`, where `dⁱ` is the inclusion
`PLCell.simplexFacetIncl i` of that face, whose element is that of the face cast to this index
(`SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_singular_cast`) [Pardon2016, §8.7].
The proof adapts that of
`SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_simplicialGenerator`. For the family of
maps from the cells to a space `X`, whose chains are those of `singular B` on `X`, the cast
element of the face of a generator `(f, φ)` is `φ ∘ dⁱ`
(`SymplecticGeometry.MFSet.cast_face_val_simplexFacet_singular`); for a family with a morphism
`Φ` into that family of maps, the image under `Φ` of the cast element of the face of `(f, x)` is
`Φ x ∘ dⁱ` (`SymplecticGeometry.MFSet.app_cast_face_val_simplexFacet_singular`).

The file also records the values of maps carried along the morphism
`SymplecticGeometry.MFSet.singularToSimplicial B` to the standard simplicial MF-set, whose
isomorphisms of cells are identities: a map on the cell of a singular simplex keeps its values
(`SymplecticGeometry.MFSet.cellMapFamilyHomOver_singularToSimplicial_app_apply`), and so does the
image of a generator under a morphism of families to the maps from the cells
(`SymplecticGeometry.MFSet.CellMapFamily.pushforward_singularToSimplicial_map_val_apply`).

## Main results

* `SymplecticGeometry.MFSet.singular_faceCoeff_stdSimplexOrientation`: the face coefficients of
  `singular B` at the faces opposite to the vertices are the signs `(-1) ^ i`.
* `SymplecticGeometry.MFSet.singular_faceIdx_simplexFacet`: the face of a singular simplex `f`
  opposite to the vertex `i` is `f ∘ PLCell.simplexFacetIncl i`.
* `SymplecticGeometry.MFSet.singular_cellFaceMap_comp_eqToHom_simplexFacet`: the face map of the
  cell of `f` at that face, read on the simplex of `f ∘ dⁱ`, is the inclusion
  `dⁱ = PLCell.simplexFacetIncl i`.
* `SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_singular_cast`: the faces of a generator
  of a family over `singular B`.
* `SymplecticGeometry.MFSet.chains_d_chainsLof_singular_cast`: the differential of a generator of
  a family over `singular B`.
* `SymplecticGeometry.MFSet.CellMapFamily.pushforward_singularToSimplicial_map_val_apply`: the
  values of a generator carried to the standard simplicial MF-set.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace SymplecticGeometry.MFSet

universe u v v' w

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

/-- The face map `MFSet.cellFaceMap` of the cell of a singular `(n + 1)`-simplex `f` of `B` at
the face opposite to the vertex `i`, read on the simplex of `f ∘ dⁱ` through
`singular_faceIdx_simplexFacet`, is the inclusion `dⁱ = PLCell.simplexFacetIncl i` of that
face. It is `SymplecticGeometry.MFSet.simplicial_cellFaceMap_comp_eqToHom_simplexFacet`, since the
face identifications of `singular B` and of `simplicial` are both `PLCell.simplexFaceIso`. -/
theorem singular_cellFaceMap_comp_eqToHom_simplexFacet {n : ℕ}
    (f : C(PLCell.simplex.{u} (n + 1), B)) (i : Fin (n + 2)) :
    ((singular B).cellFaceMap ⟨⟨n + 1⟩, f⟩ (PLCell.simplexFacet i)).comp
        (ContinuousMap.ofClass (ConcreteCategory.hom (eqToHom (congrArg (singular B).cell
          (singular_faceIdx_simplexFacet f i).symm)))) =
      PLCell.simplexFacetIncl i := by
  rw [singular_cellFaceMap]
  exact simplicial_cellFaceMap_comp_eqToHom_simplexFacet i

/-- **The faces of a generator of a family over the MF-set of singular simplices.** Let `F` be a
family over `singular B` and `g` a generator of degree `n + 1` of its chains whose index is a
singular `(n + 1)`-simplex `f` of `B`. For `i : Fin (n + 2)` and `r : R`, the summand of the face
of `g` at the face of the standard simplex opposite to `i`, on `r` times the standard generator
through the face coefficient, is `(-1) ^ i` times the summand of the generator with index
`f ∘ dⁱ`, where `dⁱ` is the inclusion `PLCell.simplexFacetIncl i` of that face, and with the
element of the face of `g` cast along `singular_faceIdx_simplexFacet`, on `r` times the standard
generator. -/
theorem chainsLof_face_simplexFacet_singular_cast {F : Family.{u, v'} (singular B)} {n : ℕ}
    (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩) (i : Fin (n + 2)) (hs)
    (r : R) :
    Family.chainsLof R
        ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1)).face
          (PLCell.simplexFacet i) hs)
        (r ⊗ₜ (singular B).faceCoeff ⟨⟨n + 1⟩, f⟩ (PLCell.simplexFacet i) hs
          (PLCell.stdSimplexOrientation ⊤)) =
      (-1 : ℤ) ^ (i : ℕ) • Family.chainsLof R
        (⟨⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩, PLCell.simplex_dim_top,
          _root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet f i))
            ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1)).face
              (PLCell.simplexFacet i) hs).val⟩ : F.Generator n)
        (r ⊗ₜ PLCell.stdSimplexOrientation ⊤) := by
  rw [singular_faceCoeff_stdSimplexOrientation f i hs]
  exact Family.chainsLof_tmul_zsmul_of_idx_eq (singular_faceIdx_simplexFacet f i) rfl
    (PLCell.Iso.orientationEquiv_eqToHom_simplex_stdSimplexOrientation
      (PLCell.card_simplexFacet_sub_one i)) r _

/-- **The faces of a map from the cell of a singular simplex.** Let `f` be a singular
`(n + 1)`-simplex of `B` and `φ` a map from the standard `(n + 1)`-simplex to `X`. For
`i : Fin (n + 2)`, the element of the face of the generator `(f, φ)` of the family of maps from
the cells of `singular B` to `X`, at the face of the standard simplex opposite to `i`, cast along
`singular_faceIdx_simplexFacet`, is `φ ∘ dⁱ`, where `dⁱ` is the inclusion
`PLCell.simplexFacetIncl i` of that face. -/
theorem cast_face_val_simplexFacet_singular {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B))
    (φ : C(PLCell.simplex.{u} (n + 1), X)) (i : Fin (n + 2)) (hs) :
    _root_.cast
        (congrArg ((singular B).cellMapFamily X).obj (singular_faceIdx_simplexFacet f i))
        ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, φ⟩ :
          ((singular B).cellMapFamily X).Generator (n + 1)).face (PLCell.simplexFacet i) hs).val =
      φ.comp (PLCell.simplexFacetIncl i) :=
  (cast_continuousMap_eq_iff (singular_faceIdx_simplexFacet f i) _ _).mpr fun x => by
    rw [CellMapFamily.face_val_apply, ContinuousMap.comp_apply,
      PLCell.simplexFacetIncl_apply (n := n) i,
      eqToHom_symm_eqToHom_apply]
    -- The face identifications of `singular B` are `PLCell.simplexFaceIso` by definition.
    rfl

/-- **Morphisms into the family of maps from the cells of singular simplices on faces.** Let `F`
be a family over `singular B`, `Φ` a morphism from `F` to the family of maps from the cells of
`singular B` to `X`, `f` a singular `(n + 1)`-simplex of `B` and `x` an element of `F` over `f`.
For `i : Fin (n + 2)`, the image under `Φ` of the element of the face of the generator `(f, x)`
at the face of the standard simplex opposite to `i`, cast along `singular_faceIdx_simplexFacet`,
is the image of `x` composed with the inclusion `dⁱ = PLCell.simplexFacetIncl i` of that face. -/
theorem app_cast_face_val_simplexFacet_singular {F : Family.{u, v'} (singular B)} {n : ℕ}
    (Φ : F.Hom ((singular B).cellMapFamily X)) (f : C(PLCell.simplex.{u} (n + 1), B))
    (x : F.obj ⟨⟨n + 1⟩, f⟩) (i : Fin (n + 2)) (hs) :
    Φ.app _ (_root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet f i))
        ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1)).face
          (PLCell.simplexFacet i) hs).val) =
      (Φ.app _ x).comp (PLCell.simplexFacetIncl i) := by
  rw [Family.Hom.app_cast _ (singular_faceIdx_simplexFacet f i)]
  refine Eq.trans ?_ (cast_face_val_simplexFacet_singular f (Φ.app _ x) i hs)
  -- The face of the image of the generator under `Φ` is the image of its face
  -- (`Family.Generator.face_map`); their elements have types that differ by the index.
  exact eq_of_heq ((cast_heq _ _).trans (HEq.trans
    (congr_arg_heq Family.Generator.val (Family.Generator.face_map Φ _ _ hs).symm)
    (cast_heq _ _).symm))

/-- **The differential of a generator of a family over the MF-set of singular simplices.** Let
`F` be a family over `singular B` and `g` a generator of degree `n + 1` of its chains whose index
is a singular `(n + 1)`-simplex `f` of `B`. The differential of the chains of `F` sends `r` times
the standard generator of the summand of `g` to the alternating sum over the vertices `i` of `r`
times the standard generators of the summands of the generators with index `f ∘ dⁱ`, where
`dⁱ = PLCell.simplexFacetIncl i`, and with the element of the face of `g` opposite to `i` cast
along `singular_faceIdx_simplexFacet`. -/
theorem chains_d_chainsLof_singular_cast {F : Family.{u, v'} (singular B)} {n : ℕ}
    (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩) (r : R) :
    ((F.chains R).d (n + 1) n).hom
        (Family.chainsLof R (⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1))
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Family.chainsLof R
        (⟨⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩, PLCell.simplex_dim_top,
          _root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet f i))
            ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1)).face
              (PLCell.simplexFacet i)
              (PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one i)).val⟩ : F.Generator n)
        (r ⊗ₜ PLCell.stdSimplexOrientation ⊤) := by
  rw [Family.chains_d_chainsLof_tmul]
  refine (PLCell.finsum_codimOne_simplex.{u} _).trans (Finset.sum_congr rfl fun i _ => ?_)
  -- `exact` does not see the two sides as equal within the recursion limit; `rw` matches.
  rw [chainsLof_face_simplexFacet_singular_cast]

/-! ### The morphism to the standard simplicial MF-set -/

/-- The morphism of families of maps from the cells to `X` over `singularToSimplicial B` sends a
map `σ` on the cell of a singular simplex to `σ`: the isomorphisms of cells of
`singularToSimplicial B` are identities. -/
theorem cellMapFamilyHomOver_singularToSimplicial_app_apply (i : (singular B).ι)
    (σ : ((singular B).cellMapFamily X).obj i) (x : (singular B).cell i) :
    (cellMapFamilyHomOver X (singularToSimplicial B)).app i σ x = σ x :=
  (cellMapFamilyHomOver_app_apply (singularToSimplicial B) i σ x).trans
    (congrArg σ (inv_singularToSimplicial_iso_apply i x))

/-- Let `φ` be a morphism from a family over `singular B` to the family of maps from the cells to
`X`, and `g` a generator. The image under `singularToSimplicial B` of the generator `g.map φ` takes,
at a point `x` of the cell, the value at `x` of the image `φ.app g.idx g.val` of the element of
`g`. -/
theorem CellMapFamily.pushforward_singularToSimplicial_map_val_apply
    {F : Family.{u, v'} (singular B)} (φ : F.Hom ((singular B).cellMapFamily X)) {n : ℕ}
    (g : F.Generator n) (x : (singular B).cell g.idx) :
    (CellMapFamily.pushforward (singularToSimplicial B) (g.map φ)).val x = φ.app g.idx g.val x :=
  -- The map of `g.map φ` is `φ.app g.idx g.val` by definition (`Family.Generator.map_val`).
  (CellMapFamily.pushforward_val_apply (singularToSimplicial B) (g.map φ) x).trans
    (congrArg (φ.app g.idx g.val) (inv_singularToSimplicial_iso_apply g.idx x))

end SymplecticGeometry.MFSet

end
