/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Singular
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.PointwiseProd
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
(`SymplecticGeometry.MFSet.CellMapFamily.pushforward_singularToSimplicial_val_apply`, and
`SymplecticGeometry.MFSet.CellMapFamily.pushforward_singularToSimplicial_map_val_apply` for a
generator `g.map φ`).

Finally, let `t` assign to every generator `(f, x)` of degree `n` of `F` a singular chain
`t f x` of the standard `n`-simplex in degree `n + k`, for a fixed offset `k`. For a generator
`(f, x)` of degree `n + 2`, the alternating double sum over the faces of its faces vanishes:
$$\sum_i (-1)^i (d^i)_* \sum_j (-1)^j (d^j)_*\, t\big(f \circ d^i \circ d^j,\
  (x|_{d^i})|_{d^j}\big) = 0,$$
with the elements of the faces cast along `SymplecticGeometry.MFSet.singular_faceIdx_simplexFacet`
(`SymplecticGeometry.MFSet.sum_map_simplexFacetIncl_sum_map_simplexFacetIncl_face_face`). This
shows that the right side of a boundary equation
`∂ h_g = c_g - ι - ∑ i, (-1) ^ i • (dⁱ)_* h_{g ∘ dⁱ}` is a cycle when chains are chosen on the
generators of `F` by induction on the degree [Pardon2016, §8.7]. The proof avoids the simplicial
identities: it pairs `F` with the family of maps from the cells to the standard `(n + 2)`-simplex
(`SymplecticGeometry.MFSet.Family.prod`), reads `t` through the linear map out of the chains of
this product that sends a generator `(f, (x, φ))` to `φ_* t f x`, and applies it to
`HomologicalComplex.d_comp_d` on the generator `(f, (x, id))`.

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
* `SymplecticGeometry.MFSet.sum_map_simplexFacetIncl_sum_map_simplexFacetIncl_face_face`: the
  alternating double sum over the faces of the faces of a generator vanishes.
* `SymplecticGeometry.MFSet.CellMapFamily.pushforward_singularToSimplicial_val_apply`: the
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
-- A pre-lemma, so that `simp` uses it before `cellMapFamilyHomOver_app_apply` rewrites the
-- left side.
@[simp↓]
theorem cellMapFamilyHomOver_singularToSimplicial_app_apply (i : (singular B).ι)
    (σ : ((singular B).cellMapFamily X).obj i) (x : (singular B).cell i) :
    (cellMapFamilyHomOver X (singularToSimplicial B)).app i σ x = σ x :=
  (cellMapFamilyHomOver_app_apply (singularToSimplicial B) i σ x).trans
    (congrArg σ (inv_singularToSimplicial_iso_apply i x))

/-- The image under `singularToSimplicial B` of a generator `c` of the family of maps from the
cells to `X` takes, at a point `x` of the cell, the value at `x` of the map of `c`. -/
-- A pre-lemma, so that `simp` uses it before `CellMapFamily.pushforward_val_apply` rewrites the
-- left side.
@[simp↓]
theorem CellMapFamily.pushforward_singularToSimplicial_val_apply {n : ℕ}
    (c : ((singular B).cellMapFamily X).Generator n) (x : (singular B).cell c.idx) :
    (CellMapFamily.pushforward (singularToSimplicial B) c).val x = c.val x :=
  (CellMapFamily.pushforward_val_apply (singularToSimplicial B) c x).trans
    (congrArg c.val (inv_singularToSimplicial_iso_apply c.idx x))

/-- Let `φ` be a morphism from a family over `singular B` to the family of maps from the cells to
`X`, and `g` a generator. The image under `singularToSimplicial B` of the generator `g.map φ` takes,
at a point `x` of the cell, the value at `x` of the image `φ.app g.idx g.val` of the element of
`g`. -/
-- Not a simp lemma: `simp` proves it from
-- `CellMapFamily.pushforward_singularToSimplicial_val_apply` and `Family.Generator.map_val`.
theorem CellMapFamily.pushforward_singularToSimplicial_map_val_apply
    {F : Family.{u, v'} (singular B)} (φ : F.Hom ((singular B).cellMapFamily X)) {n : ℕ}
    (g : F.Generator n) (x : (singular B).cell g.idx) :
    (CellMapFamily.pushforward (singularToSimplicial B) (g.map φ)).val x = φ.app g.idx g.val x :=
  (pushforward_singularToSimplicial_val_apply (g.map φ) x).trans
    (DFunLike.congr_fun (Family.Generator.map_val φ g) x)

end SymplecticGeometry.MFSet

/-! ### Faces of faces of a generator -/

namespace SymplecticGeometry.MFSet

open TauCeti

universe u v

variable {B : Type u} [TopologicalSpace B] (R : Type u) [CommRing R]
  {F : Family.{u, v} (singular B)}

/-- The face, opposite to the vertex `i`, of a generator `(f, (y, φ))` of the pointwise product
of `F` with the family of maps from the cells of `singular B` to a space `X`, with its element
cast to the index `f ∘ dⁱ`, is the pair of the cast element of the face of `(f, y)` and of
`φ ∘ dⁱ`. -/
private theorem cast_face_val_simplexFacet_prod {X : Type u} [TopologicalSpace X] {n : ℕ}
    (f : C(PLCell.simplex.{u} (n + 1), B)) (y : F.obj ⟨⟨n + 1⟩, f⟩)
    (φ : C(PLCell.simplex.{u} (n + 1), X)) (i : Fin (n + 2)) (hs) :
    _root_.cast (congrArg (F.prod ((singular B).cellMapFamily X)).obj
        (singular_faceIdx_simplexFacet f i))
      ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, (y, φ)⟩ :
        (F.prod ((singular B).cellMapFamily X)).Generator (n + 1)).face
          (PLCell.simplexFacet i) hs).val =
      (_root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet f i))
        ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, y⟩ : F.Generator (n + 1)).face
          (PLCell.simplexFacet i) hs).val, φ.comp (PLCell.simplexFacetIncl i)) := by
  refine Prod.ext ?_ ?_
  · rw [← Family.prodFst_app, Family.Hom.app_cast _ (singular_faceIdx_simplexFacet f i)]
    refine congrArg _ ?_
    rw [Family.prodFst_app, Family.Generator.face_val, Family.Generator.face_val]
  · have h := app_cast_face_val_simplexFacet_singular
      (Family.prodSnd F ((singular B).cellMapFamily X)) f (y, φ) i hs
    rw [Family.prodSnd_app, Family.prodSnd_app] at h
    exact h

variable (k : ℕ) {X : Type u} [TopologicalSpace X]
  (t : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + k))

/-- The `ℤ`-linear map out of the chains over `ℤ` of degree `m` of the pointwise product of `F`
with the family of maps from the cells of `singular B` to `X` that sends the standard generator
of a generator `(f, (y, φ))` to `φ_* t f y`. -/
private def prodPushforward (m : ℕ) :
    ℤ ⊗[ℤ] (F.prod ((singular B).cellMapFamily X)).intChains m →ₗ[ℤ]
      ((singularChains R).obj (TopCat.of X)).X (m + k) :=
  Family.intChainsDesc
    (fun g => ((PLCell.stdSimplexOrientationEquiv
      (⊤ : (PLCell.simplex.{u} g.idx.1.down).Idx)).symm.toLinearMap :
      ((singular B).cell g.idx).orientation ⊤ →ₗ[ℤ] ℤ))
    (fun (g : (F.prod ((singular B).cellMapFamily X)).Generator m) =>
      (((singularChains R).obj (TopCat.of X)).XIsoOfEq
        (congrArg (· + k) (PLCell.simplex_dim_top.symm.trans g.dim_top))).hom
      ((((singularChains R).map (TopCat.ofHom g.val.2)).f (g.idx.1.down + k)).hom
        (t g.idx.2 g.val.1))) ∘ₗ (TensorProduct.lid ℤ _).toLinearMap

/-- `prodPushforward` on the standard generator of a generator `(f, (y, φ))`. -/
private theorem prodPushforward_chainsLof {m : ℕ} (f : C(PLCell.simplex.{u} m, B))
    (y : F.obj ⟨⟨m⟩, f⟩) (φ : C(PLCell.simplex.{u} m, X)) :
    prodPushforward R k t m (Family.chainsLof ℤ
        (⟨⟨⟨m⟩, f⟩, PLCell.simplex_dim_top, (y, φ)⟩ :
          (F.prod ((singular B).cellMapFamily X)).Generator m)
        ((1 : ℤ) ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      (((singularChains R).map (TopCat.ofHom φ)).f (m + k)).hom (t f y) := by
  rw [prodPushforward, LinearMap.comp_apply, Family.chainsLof_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul, one_smul, Family.intChainsDesc_intChainsLof,
    LinearEquiv.coe_toLinearMap,
    PLCell.stdSimplexOrientationEquiv_symm_stdSimplexOrientation, one_smul,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.id_apply]

/-- **The alternating double sum over the faces of the faces of a generator vanishes.** Let `F`
be a family over `singular B` and `t` assign to every generator `(f, x)` of degree `n` of `F` a
singular chain of the standard `n`-simplex in degree `n + k`. For a generator `(f, x)` of degree
`n + 2`, the alternating sum over the vertices `i` of the pushforwards along
`dⁱ = PLCell.simplexFacetIncl i` of the alternating sums over the vertices `j` of the pushforwards
along `dʲ` of the chains `t` of the faces at `j` of the faces at `i` of `(f, x)` vanishes. The
elements of the faces are cast to the indices `f ∘ dⁱ` and `f ∘ dⁱ ∘ dʲ` along
`singular_faceIdx_simplexFacet`, as in `chains_d_chainsLof_singular_cast`. -/
theorem sum_map_simplexFacetIncl_sum_map_simplexFacetIncl_face_face {n : ℕ}
    (f : C(PLCell.simplex.{u} (n + 2), B)) (x : F.obj ⟨⟨n + 2⟩, f⟩) :
    ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
      (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + k)).hom
        (∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
          (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} j))).f
            (n + k)).hom
            (t ((f.comp (PLCell.simplexFacetIncl i)).comp (PLCell.simplexFacetIncl j))
              (_root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet
                  (f.comp (PLCell.simplexFacetIncl i)) j))
                ((⟨⟨⟨n + 1⟩, f.comp (PLCell.simplexFacetIncl i)⟩, PLCell.simplex_dim_top,
                  _root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet f i))
                    ((⟨⟨⟨n + 2⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 2)).face
                      (PLCell.simplexFacet i)
                      (PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one i)).val⟩ :
                    F.Generator (n + 1)).face (PLCell.simplexFacet j)
                  (PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one j)).val))) = 0 := by
  let P := F.prod ((singular B).cellMapFamily (PLCell.simplex.{u} (n + 2)))
  have hdd := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((P.chains ℤ).d_comp_d (n + 2) (n + 1) n)) (Family.chainsLof ℤ
      (⟨⟨⟨n + 2⟩, f⟩, PLCell.simplex_dim_top, (x, ContinuousMap.id _)⟩ : P.Generator (n + 2))
      ((1 : ℤ) ⊗ₜ PLCell.stdSimplexOrientation ⊤))
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
    chains_d_chainsLof_singular_cast, map_sum] at hdd
  have h0 := congrArg (prodPushforward R k t (X := PLCell.simplex.{u} (n + 2)) n) hdd
  rw [map_zero, map_sum] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, cast_face_val_simplexFacet_prod, chains_d_chainsLof_singular_cast,
    map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul, cast_face_val_simplexFacet_prod, prodPushforward_chainsLof]
  congr 1
  simp only [TopCat.ofHom_comp, TopCat.ofHom_id, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_id,
    HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply]

end SymplecticGeometry.MFSet

end
