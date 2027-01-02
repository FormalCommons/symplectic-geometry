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
`SymplecticGeometry.MFSet.simplicial`. For a family `F` over `singular B`, an element `x` of `F`
over a singular `(n + 1)`-simplex `f` and a vertex `i`, the restriction of `x` to the face of the
standard simplex opposite to `i` lies over the index `f ∘ dⁱ` only up to the equality
`SymplecticGeometry.MFSet.singular_faceIdx_simplexFacet`, where `dⁱ` is the inclusion
`PLCell.simplexFacetIncl i` of that face. The file names this element of `F` over `f ∘ dⁱ`
`SymplecticGeometry.MFSet.Family.singularFacet`, so that statements about faces need not carry
the cast. As for `simplicial`
(`SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_simplicialGenerator`), the face of a
generator `(f, x)` of the chains of `F` at the face opposite to `i`, on the standard generator
through the face coefficient, is `(-1) ^ i` times the generator `(f ∘ dⁱ, F.singularFacet f x i)`
(`SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_singular`) [Pardon2016, §8.7].
The proof adapts that of
`SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_simplicialGenerator`. For the family of
maps from the cells to a space `X`, whose chains are those of `singular B` on `X`, the face of a
map `φ` is `φ ∘ dⁱ` (`SymplecticGeometry.MFSet.Family.singularFacet_cellMapFamily`); for a
family with a morphism `Φ` into that family of maps, the image under `Φ` of the face of `x` is
`Φ x ∘ dⁱ` (`SymplecticGeometry.MFSet.Family.Hom.app_singularFacet`).

## Main definitions

* `SymplecticGeometry.MFSet.Family.singularFacet`: the face opposite to a vertex of an element of
  a family over `singular B`, over the face `f ∘ dⁱ` of its singular simplex.

## Main results

* `SymplecticGeometry.MFSet.singular_faceCoeff_stdSimplexOrientation`: the face coefficients of
  `singular B` at the faces opposite to the vertices are the signs `(-1) ^ i`.
* `SymplecticGeometry.MFSet.singular_faceIdx_simplexFacet`: the face of a singular simplex `f`
  opposite to the vertex `i` is `f ∘ PLCell.simplexFacetIncl i`.
* `SymplecticGeometry.MFSet.singular_cellFaceMap_comp_eqToHom_simplexFacet`: the face map of the
  cell of `f` at that face, read on the simplex of `f ∘ dⁱ`, is the inclusion
  `dⁱ = PLCell.simplexFacetIncl i`.
* `SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_singular`: the faces of a generator
  of a family over `singular B`.
* `SymplecticGeometry.MFSet.chains_d_chainsLof_singular`: the differential of a generator of
  a family over `singular B`.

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

namespace Family

variable (F : Family.{u, v'} (singular B))

/-- **The face of an element of a family over the MF-set of singular simplices.** Let `F` be a
family over `singular B`, `f` a singular `(n + 1)`-simplex of `B` and `x` an element of `F` over
`f`. For `i : Fin (n + 2)`, `F.singularFacet f x i` is the restriction of `x` to the face of the
standard simplex opposite to the vertex `i`, as an element of `F` over the singular `n`-simplex
`f ∘ dⁱ`, where `dⁱ = PLCell.simplexFacetIncl i`, through `singular_faceIdx_simplexFacet`. -/
def singularFacet {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩)
    (i : Fin (n + 2)) : F.obj ⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩ :=
  _root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet f i))
    (F.res ⟨⟨n + 1⟩, f⟩ (PLCell.simplexFacet i) x)

/-- The face `F.singularFacet f x i` is the restriction of `x` to the face opposite to `i`, cast
along `singular_faceIdx_simplexFacet`. -/
theorem singularFacet_def {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B))
    (x : F.obj ⟨⟨n + 1⟩, f⟩) (i : Fin (n + 2)) :
    F.singularFacet f x i = _root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet f i))
      (F.res ⟨⟨n + 1⟩, f⟩ (PLCell.simplexFacet i) x) :=
  (rfl)

/-- The face `F.singularFacet f x i` is the element of the face of the generator `(f, x)` of the
chains of `F` at the face of the standard simplex opposite to `i`, cast along
`singular_faceIdx_simplexFacet`. -/
theorem singularFacet_eq_cast_face_val {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B))
    (x : F.obj ⟨⟨n + 1⟩, f⟩) (i : Fin (n + 2)) (hs) :
    F.singularFacet f x i = _root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet f i))
      ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1)).face
        (PLCell.simplexFacet i) hs).val := by
  rw [singularFacet_def, Generator.face_val]

/-- **The faces of a map from the cell of a singular simplex.** Let `f` be a singular
`(n + 1)`-simplex of `B` and `φ` a map from the standard `(n + 1)`-simplex to `X`, an element over
`f` of the family of maps from the cells of `singular B` to `X`. For `i : Fin (n + 2)`, its face
opposite to `i` is `φ ∘ dⁱ`, where `dⁱ` is the inclusion `PLCell.simplexFacetIncl i` of that
face. -/
theorem singularFacet_cellMapFamily {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B))
    (φ : C(PLCell.simplex.{u} (n + 1), X)) (i : Fin (n + 2)) :
    ((singular B).cellMapFamily X).singularFacet f φ i = φ.comp (PLCell.simplexFacetIncl i) :=
  (cast_continuousMap_eq_iff (singular_faceIdx_simplexFacet f i) _ _).mpr fun x => by
    rw [cellMapFamily_res_apply, ContinuousMap.comp_apply,
      PLCell.simplexFacetIncl_apply (n := n) i,
      eqToHom_symm_eqToHom_apply]
    -- The face identifications of `singular B` are `PLCell.simplexFaceIso` by definition.
    rfl

variable {F}

/-- **Morphisms into the family of maps from the cells of singular simplices on faces.** Let `Φ`
be a morphism from a family `F` over `singular B` to the family of maps from the cells of
`singular B` to `X`, `f` a singular `(n + 1)`-simplex of `B` and `x` an element of `F` over `f`.
For `i : Fin (n + 2)`, the image under `Φ` of the face of `x` opposite to `i` is the image of `x`
composed with the inclusion `dⁱ = PLCell.simplexFacetIncl i` of that face. -/
theorem Hom.app_singularFacet (Φ : F.Hom ((singular B).cellMapFamily X)) {n : ℕ}
    (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩) (i : Fin (n + 2)) :
    Φ.app _ (F.singularFacet f x i) = (Φ.app _ x).comp (PLCell.simplexFacetIncl i) := by
  rw [singularFacet_def, Hom.app_cast _ (singular_faceIdx_simplexFacet f i), Hom.app_res,
    ← singularFacet_def, singularFacet_cellMapFamily]

end Family

/-- **The faces of a generator of a family over the MF-set of singular simplices.** Let `F` be a
family over `singular B` and `g` a generator of degree `n + 1` of its chains whose index is a
singular `(n + 1)`-simplex `f` of `B` and whose element is `x`. For `i : Fin (n + 2)` and `r : R`,
the summand of the face of `g` at the face of the standard simplex opposite to `i`, on `r` times
the standard generator through the face coefficient, is `(-1) ^ i` times the summand of the
generator with index `f ∘ dⁱ`, where `dⁱ` is the inclusion `PLCell.simplexFacetIncl i` of that
face, and element the face `F.singularFacet f x i` of `x`, on `r` times the standard
generator. -/
theorem chainsLof_face_simplexFacet_singular {F : Family.{u, v'} (singular B)} {n : ℕ}
    (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩) (i : Fin (n + 2)) (hs)
    (r : R) :
    Family.chainsLof R
        ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1)).face
          (PLCell.simplexFacet i) hs)
        (r ⊗ₜ (singular B).faceCoeff ⟨⟨n + 1⟩, f⟩ (PLCell.simplexFacet i) hs
          (PLCell.stdSimplexOrientation ⊤)) =
      (-1 : ℤ) ^ (i : ℕ) • Family.chainsLof R
        (⟨⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩, PLCell.simplex_dim_top,
          F.singularFacet f x i⟩ : F.Generator n)
        (r ⊗ₜ PLCell.stdSimplexOrientation ⊤) := by
  rw [singular_faceCoeff_stdSimplexOrientation f i hs,
    Family.singularFacet_eq_cast_face_val _ _ _ _ hs]
  exact Family.chainsLof_tmul_zsmul_of_idx_eq (singular_faceIdx_simplexFacet f i) rfl
    (PLCell.Iso.orientationEquiv_eqToHom_simplex_stdSimplexOrientation
      (PLCell.card_simplexFacet_sub_one i)) r _

/-- **The differential of a generator of a family over the MF-set of singular simplices.** Let
`F` be a family over `singular B` and `g` a generator of degree `n + 1` of its chains whose index
is a singular `(n + 1)`-simplex `f` of `B` and whose element is `x`. The differential of the
chains of `F` sends `r` times the standard generator of the summand of `g` to the alternating sum
over the vertices `i` of `r` times the standard generators of the summands of the generators with
index `f ∘ dⁱ`, where `dⁱ = PLCell.simplexFacetIncl i`, and element the face
`F.singularFacet f x i` of `x` opposite to `i`. -/
theorem chains_d_chainsLof_singular {F : Family.{u, v'} (singular B)} {n : ℕ}
    (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩) (r : R) :
    ((F.chains R).d (n + 1) n).hom
        (Family.chainsLof R (⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1))
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Family.chainsLof R
        (⟨⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩, PLCell.simplex_dim_top,
          F.singularFacet f x i⟩ : F.Generator n)
        (r ⊗ₜ PLCell.stdSimplexOrientation ⊤) := by
  rw [Family.chains_d_chainsLof_tmul]
  refine (PLCell.finsum_codimOne_simplex.{u} _).trans (Finset.sum_congr rfl fun i _ => ?_)
  -- `exact` does not see the two sides as equal within the recursion limit; `rw` matches.
  rw [chainsLof_face_simplexFacet_singular]

end SymplecticGeometry.MFSet

end
