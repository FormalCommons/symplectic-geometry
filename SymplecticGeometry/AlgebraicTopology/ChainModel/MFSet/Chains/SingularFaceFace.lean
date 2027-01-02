/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Singular
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.PointwiseProd

/-!
# Faces of faces of the generators of a family over the singular MF-set

Let `F` be a family over the MF-set `SymplecticGeometry.MFSet.singular B` of singular simplices
of a space `B`, and let `t` assign to every generator `(f, x)` of degree `n` of `F`, with
`f : C(PLCell.simplex n, B)` and `x : F.obj ⟨⟨n⟩, f⟩`, a singular chain `t f x` of the standard
`n`-simplex in degree `n + k`, for a fixed offset `k`. For a generator `(f, x)` of degree `n + 2`,
the alternating double sum over the faces of its faces vanishes:
$$\sum_i (-1)^i (d^i)_* \sum_j (-1)^j (d^j)_*\, t\big(f \circ d^i \circ d^j,\
  (x|_{d^i})|_{d^j}\big) = 0,$$
where $d^i$ is the inclusion `PLCell.simplexFacetIncl i` of the face opposite to the vertex `i`
and the elements of the faces are cast to the indices `f ∘ dⁱ` along
`SymplecticGeometry.MFSet.singular_faceIdx_simplexFacet`
(`SymplecticGeometry.MFSet.sum_map_simplexFacetIncl_sum_map_simplexFacetIncl_face_face`).
It is what is needed to see that the right side of a boundary equation
`∂ h_g = c_g - ι - ∑ i, (-1) ^ i • (dⁱ)_* h_{g ∘ dⁱ}` is a cycle, when chains are chosen on the
generators of `F` by induction on the degree [Pardon2016, §8.7].

The proof avoids the simplicial identities. It pairs `F` with the family of maps from the cells of
`singular B` to the standard `(n + 2)`-simplex (`SymplecticGeometry.MFSet.Family.prod`), reads
the chains `t` through the linear map out of the chains of this product that sends a generator
`(f, (x, φ))` to `φ_* t f x`, and applies it to the vanishing of the differential squared
(`HomologicalComplex.d_comp_d`) on the generator `(f, (x, id))`, whose faces are computed by
`SymplecticGeometry.MFSet.chains_d_chainsLof_singular_cast` and
`SymplecticGeometry.MFSet.cast_face_val_simplexFacet_singular`.

## Main results

* `SymplecticGeometry.MFSet.sum_map_simplexFacetIncl_sum_map_simplexFacetIncl_face_face`: the
  alternating double sum over the faces of the faces of a generator vanishes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace SymplecticGeometry.MFSet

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
