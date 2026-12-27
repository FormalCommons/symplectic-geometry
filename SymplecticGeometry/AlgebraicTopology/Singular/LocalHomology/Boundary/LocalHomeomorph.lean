/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.OpenEmbedding
import TauCeti.CategoryTheory.Preadditive.NSMul

/-!
# The boundary map of orientation sheaves under open embeddings and homeomorphisms

Let `M` and `M'` be Hausdorff spaces charted on the same half-space `{x | 0 ≤ f x}` of a nonzero
functional `f` on a space `E` of dimension `n + 1`, with the half-space model
`I = f.halfSpaceModelWithCorners hf` and the boundaries `∂M`, `∂M'` charted on `ker f`. An open
embedding `φ : M → M'` is a local homeomorphism, so the orientation sheaves are related by the
isomorphisms `φ^* 𝔬_M' ≅ 𝔬_M` and `(∂φ)^* 𝔬_∂M' ≅ 𝔬_∂M` of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`, `∂φ` being the restriction
`IsLocalHomeomorph.restrictModelWithCornersBoundary` of `φ` to the boundaries.

This file shows that the boundary maps `SymplecticGeometry.orientationSheafBoundaryMap` of `M` and
`M'` commute with these isomorphisms on germs at the boundary points of `M`, with no sign
(`SymplecticGeometry.orientationSheafBoundaryMap_germ_isOpenEmbedding`): a section of `𝔬_M'` over
an open `V`, sent to `𝔬_M` over `φ⁻¹ V` by the unit of the pullback adjunction and the isomorphism
for `φ`, then by the boundary map of `M`, has at `z ∈ ∂M` the germ that the boundary map of `M'`
gives at `φ z`, carried to the stalk at `z` by the isomorphism for `∂φ`.

The proof takes a local collar `c` of `∂M` at `z` inside `φ⁻¹ V`
(`SymplecticGeometry.exists_isCollar_boundary_of_mem_nhds`) and the collar
`TauCeti.IsCollar.embeddingCollar` of `φ '' D` that `φ` carries, computes both germs in local
homology
(`orientationSheafBoundaryMap_app_comp_germ_comp_orientationSheafStalkLocalHomologyIso_hom`), and
compares them by the naturality of the collar suspension
(`TauCeti.IsCollar.localHomologyCollarSuspensionIso_inv_naturality`). At the interior point
`c (z, 1 / 2)` and on the boundary, the stalk maps of the isomorphisms are the maps of local
homology of the embeddings: at the interior point by
`pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ`, and on
the boundary by `orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_modelWithCornersSelf` and
`TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding`.

For a homeomorphism `e : M → M'`, the statement reads with the transport
`orientationSheafPushforwardIsoOfIsHomeomorph` on the side of `M` and the stalk isomorphisms
`orientationSheafStalkIsoOfIsHomeomorph` of the restriction `∂M ≃ₜ ∂M'`
(`Homeomorph.restrictModelWithCornersBoundary`) on the side of `∂M`
(`SymplecticGeometry.orientationSheafBoundaryMap_germ_homeomorph`). It follows from the case of
open embeddings: the unit followed by the isomorphism for `e` is the inverse of the transport
(`pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app`), and
on `∂M` the stalk maps of the isomorphism for `∂e` invert the stalk isomorphisms
(`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph`).

Then `SymplecticGeometry.orientationSheafStalkIso`, the isomorphism of the stalk of `𝔬_M` at a
boundary point `z` with that of `𝔬_∂M`, is natural under homeomorphisms
(`SymplecticGeometry.orientationSheafStalkIso_hom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom`):
checked on germs over the preimages `e⁻¹ V`, which suffice at `z`, this is
`orientationSheafBoundaryMap_germ_homeomorph`.
For a homeomorphism `e : M → M` fixing a boundary point `z`, `orientationSheafStalkIso` thus
carries the stalk endomorphism `SymplecticGeometry.orientationSheafStalkEndOfIsHomeomorph` of `e`
at `z` to that of the restriction `∂M ≃ₜ ∂M` of `e`
(`orientationSheafStalkEndOfIsHomeomorph_comp_orientationSheafStalkIso_hom`).
On the manifold `∂M` without boundary, that one is the map of `Hₙ(∂M, ∂M ∖ {z}; k)` induced by
the restriction, so the first is multiplication by an integer exactly when this map of local
homology is
(`orientationSheafStalkEndOfIsHomeomorph_eq_zsmul_iff_of_mem_boundary`).
For a space charted on the model space `SymplecticGeometry.HalfSpaceOrSelf N` of any dimension
`N`, whose boundary points exist only for `N ≥ 1`, the degree is `N - 1`
(`orientationSheafStalkEndOfIsHomeomorph_halfSpaceOrSelf_eq_zsmul_iff`).

## Main results

* `SymplecticGeometry.orientationSheafBoundaryMap_germ_isOpenEmbedding`: the boundary maps commute
  with `orientationSheafPullbackIsoOfIsLocalHomeomorph` for open embeddings, on germs at boundary
  points.
* `SymplecticGeometry.orientationSheafBoundaryMap_germ_homeomorph`: the same for homeomorphisms,
  with the transport and the stalk isomorphisms; `orientationSheafBoundaryMap_germ_homeomorph'` is
  its form for `e : M ≃ₜ M'`.
* `SymplecticGeometry.orientationSheafStalkIso_hom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom`:
  `orientationSheafStalkIso` is natural under homeomorphisms.
* `orientationSheafStalkEndOfIsHomeomorph_eq_zsmul_iff_of_mem_boundary`
  and its form for `HalfSpaceOrSelf N`: a homeomorphism fixing a boundary point acts on the stalk
  there by an integer exactly when its restriction to `∂M` acts so on the local homology of `∂M`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.6, Definition A.6.2 (the orientation sheaf
  and its boundary map).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Set TauCeti Topology
open scoped Manifold

universe w

namespace SymplecticGeometry

section HalfSpace

variable {n : ℕ} (k : Type w) [Ring k] {M M' : Type w} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace M'] [T2Space M']
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} (hf : f ≠ 0) [ChartedSpace {x : E | 0 ≤ f x} M]
  [ChartedSpace {x : E | 0 ≤ f x} M']

/-- **The boundary map of the orientation sheaf commutes with open embeddings on germs at
boundary points.** Let `φ : M → M'` be an open embedding of Hausdorff spaces charted on the same
half-space `{x | 0 ≤ f x}`, and `∂φ : ∂M → ∂M'` its restriction to the boundaries
(`IsLocalHomeomorph.restrictModelWithCornersBoundary`). Let `V` be an open set of `M'`, `s` a
section of the orientation sheaf of `M'` over `V`, and `z ∈ ∂M` with `φ z ∈ V`. Then two elements
of the stalk at `z` of the orientation sheaf of `∂M` agree: the germ at `z` of the image under
`orientationSheafBoundaryMap` of the section over `φ⁻¹ V` that the unit of the pullback
adjunction and `orientationSheafPullbackIsoOfIsLocalHomeomorph` of `φ` give; and the germ at
`φ z` of the image of `s` under `orientationSheafBoundaryMap`, sent to the stalk at `z` by
`TopCat.Sheaf.stalkPullbackIso` and the stalk map of
`orientationSheafPullbackIsoOfIsLocalHomeomorph` of `∂φ`. -/
theorem orientationSheafBoundaryMap_germ_isOpenEmbedding (hn : Module.finrank ℝ E = n + 1)
    (φ : C(M, M')) (hφ : IsOpenEmbedding φ) (V : Opens M')
    (z : (f.halfSpaceModelWithCorners hf).boundary M) (hz : φ z ∈ V) :
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom φ)
        (orientationSheaf k M' (f.halfSpaceModelWithCorners hf))).app (op V) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) φ hφ.isLocalHomeomorph).hom.hom.app
        (op ((Opens.map (TopCat.ofHom φ)).obj V)) ≫
      (orientationSheafBoundaryMap k M hf hn).hom.app
        (op ((Opens.map (TopCat.ofHom φ)).obj V)) ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
        ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj
          ((Opens.map (TopCat.ofHom φ)).obj V)) z hz =
    (orientationSheafBoundaryMap k M' hf hn).hom.app (op V) ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M')
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
        ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj V)
        (hφ.isLocalHomeomorph.restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) rfl z) hz ≫
      (TopCat.Sheaf.stalkPullbackIso _
        (TopCat.ofHom (hφ.isLocalHomeomorph.restrictModelWithCornersBoundary
          (f.halfSpaceModelWithCorners hf) (f.halfSpaceModelWithCorners hf) rfl))
        (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M')
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) z).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (X := TopCat.of ((f.halfSpaceModelWithCorners hf).boundary M)) z).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          (hφ.isLocalHomeomorph.restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
            (f.halfSpaceModelWithCorners hf) rfl)
          (hφ.isLocalHomeomorph.isLocalHomeomorph_restrictModelWithCornersBoundary
            (f.halfSpaceModelWithCorners hf) (f.halfSpaceModelWithCorners hf) rfl)).hom.hom := by
  have hK : Module.finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) = n :=
    Module.Dual.finrank_ker_eq_of_ne_zero (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn
  subst hK
  have hφl := hφ.isLocalHomeomorph
  have heI : φ ⁻¹' (f.halfSpaceModelWithCorners hf).interior M' =
      (f.halfSpaceModelWithCorners hf).interior M :=
    hφl.preimage_modelWithCorners_interior _ _ rfl
  have heB : φ ⁻¹' (f.halfSpaceModelWithCorners hf).boundary M' =
      (f.halfSpaceModelWithCorners hf).boundary M :=
    hφl.preimage_modelWithCorners_boundary _ _ rfl
  set φB := hφl.restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
    (f.halfSpaceModelWithCorners hf) rfl
  have hφB := hφl.isLocalHomeomorph_restrictModelWithCornersBoundary
    (f.halfSpaceModelWithCorners hf) (f.halfSpaceModelWithCorners hf) rfl
  have hφBe : IsOpenEmbedding φB := hφB.isOpenEmbedding_of_injective fun x y h ↦
    Subtype.ext (hφ.injective (congrArg Subtype.val h))
  -- A local collar of `∂M` at `z` inside `φ⁻¹ V`.
  obtain ⟨D, c, hzD, hc, hDB, hD, hcI, hσU, hKB, -⟩ :=
    exists_isCollar_boundary_of_mem_nhds M hf hn z
      (((Opens.map (TopCat.ofHom φ)).obj V).isOpen.mem_nhds (Opens.mem_map.2 hz))
  set z' : D := ⟨z.val, hzD⟩
  -- The collar carried by `φ`.
  set e := hφ.isEmbedding.homeomorphImage D
  set c' := IsCollar.embeddingCollar hφ.isEmbedding c with hc'_def
  have hc' : IsCollar (Subtype.val : ↥(φ '' D) → M') c' :=
    IsCollar.isCollar_embeddingCollar c hφ hc
  have hDB' : φ '' D ⊆ (f.halfSpaceModelWithCorners hf).boundary M' := by
    rw [← heB] at hDB
    exact image_subset_iff.2 hDB
  have hcI' : ∀ x, 0 < (x.2 : ℝ) → c' x ∈ (f.halfSpaceModelWithCorners hf).interior M' :=
    fun x hx ↦ by
      rw [hc'_def, IsCollar.embeddingCollar_def, Function.comp_apply, Function.comp_apply,
        ← mem_preimage, heI]
      exact hcI _ hx
  have hD' : φ '' D ∈
      𝓝[(f.halfSpaceModelWithCorners hf).boundary M'] ((e z' : ↥(φ '' D)) : M') := by
    -- `show`: the point of `hD` is `z`, which is `z'` only after `Subtype.val` of `⟨z, hzD⟩`
    -- reduces; `rw [← heB]` below needs it written through `z'`
    have h := Filter.image_mem_map (m := φ) (show D ∈ 𝓝[_] (z' : M) from hD)
    rw [hφ.isEmbedding.map_nhdsWithin_eq, ← heB, image_preimage_eq_inter_range,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
        (hφ.isOpen_range.mem_nhds (mem_range_self _)))] at h
    exact h
  have hσ' : IsCollar.collarSegment c' (e z') = φ '' IsCollar.collarSegment c z' :=
    IsCollar.collarSegment_embeddingCollar hφ.isEmbedding c z'
  have hσV : IsCollar.collarSegment c' (e z') ⊆ V := by
    rw [hσ']
    exact image_subset_iff.2 hσU
  have hKB' := hc'.inter_collarSegment_subset_of_disjoint (e z')
    (f.halfSpaceModelWithCorners hf).disjoint_interior_boundary hcI'
  -- the germ lemmas at `z` and at `φ z`
  have hG :=
    orientationSheafBoundaryMap_app_comp_germ_comp_orientationSheafStalkLocalHomologyIso_hom
      k M hf hn hc hDB hcI z' hD _ hσU
  have hG' :=
    orientationSheafBoundaryMap_app_comp_germ_comp_orientationSheafStalkLocalHomologyIso_hom
      k M' hf hn hc' hDB' hcI' (e z') hD' V hσV
  simp only [eqToHom_refl, Category.comp_id] at hG hG'
  have := ChartedSpace.locallyCompactSpace (LinearMap.ker (f : E →ₗ[ℝ] ℝ))
    ((f.halfSpaceModelWithCorners hf).boundary M')
  have := ChartedSpace.locallyCompactSpace (LinearMap.ker (f : E →ₗ[ℝ] ℝ))
    ((f.halfSpaceModelWithCorners hf).boundary M)
  -- the map of local homology of `∂φ` at `z`
  have hL := TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding
    (ModuleCat.of k k) hφB hφBe z (Module.finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)))
  have hS := orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_modelWithCornersSelf k
    (E := LinearMap.ker (f : E →ₗ[ℝ] ℝ)) φB hφB z
  rw [hL, TauCeti.localHomologyIsoOfIsOpenEmbedding_hom] at hS
  refine (cancel_mono ((orientationSheafStalkLocalHomologyIso k
    (E := LinearMap.ker (f : E →ₗ[ℝ] ℝ)) ((f.halfSpaceModelWithCorners hf).boundary M)
      z).hom ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hφBe z _).hom)).1 ?_
  rw [TauCeti.localHomologyIsoOfIsOpenEmbedding_hom]
  have hpU : c (z', CollarModel.half) ∈ (Opens.map (TopCat.ofHom φ)).obj V :=
    hσU (IsCollar.apply_half_mem_collarSegment c z')
  have hN := IsCollar.localHomologyCollarSuspensionIso_inv_naturality hc z' hDB hKB hD hc'
    (e z') hDB' hKB' hD' (ModuleCat.of k k) φ
    (fun _ hx ↦ hφ.injective
      ((mem_singleton_iff.1 hx).trans (IsCollar.embeddingCollar_image_apply _ c z' _)))
    (hσ' ▸ (hφ.injective.preimage_image _).subset) φB (fun _ ↦ rfl)
    (fun _ hx ↦ hφBe.injective (Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hx))))
    (Module.finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)))
  have hU := pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ
    k (f.halfSpaceModelWithCorners hf) (f.halfSpaceModelWithCorners hf)
    φ hφ V ⟨_, hcI _ CollarModel.coe_half_pos⟩ hpU _
    (IsCollar.embeddingCollar_image_apply _ c z' _).symm (hcI' _ CollarModel.coe_half_pos) _ hn
  simp only [Category.assoc] at hG hG' hS hU hN ⊢
  refine (whisker_eq _ (whisker_eq _ ((reassoc_of% hG) _))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ hN))))).trans ?_
  refine ((reassoc_of% hU) _).trans ?_
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ hS)).symm
  exact hG'.symm

/-- **The boundary map of the orientation sheaf commutes with homeomorphisms on germs at boundary
points.** Let `e : M → M'` be a homeomorphism of Hausdorff spaces charted on the same half-space
`{x | 0 ≤ f x}`; it carries `∂M` onto `∂M'`
(`IsLocalHomeomorph.preimage_modelWithCorners_boundary`).
Let `V` be an open set of `M'`, `s` a section of the orientation sheaf of `M` over `e⁻¹ V`, and
`z ∈ ∂M` with `e z ∈ V`. Then two elements of the stalk at `e z` of the orientation sheaf of `∂M'`
agree: the germ at `z` of the image of `s` under `orientationSheafBoundaryMap`, sent by the stalk
isomorphism `orientationSheafStalkIsoOfIsHomeomorph` of the restriction `∂M ≃ₜ ∂M'` of `e`
(`Homeomorph.restrictModelWithCornersBoundary`); and the germ at `e z` of the image under
`orientationSheafBoundaryMap` of the transport of `s` to `V` by
`orientationSheafPushforwardIsoOfIsHomeomorph`. -/
@[reassoc]
theorem orientationSheafBoundaryMap_germ_homeomorph (hn : Module.finrank ℝ E = n + 1)
    (e : C(M, M')) (he : IsHomeomorph e) (V : Opens M')
    (z : (f.halfSpaceModelWithCorners hf).boundary M) (hz : e z ∈ V) :
    (orientationSheafBoundaryMap k M hf hn).hom.app
        (op ((Opens.map (TopCat.ofHom e)).obj V)) ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
        ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj
          ((Opens.map (TopCat.ofHom e)).obj V)) z hz ≫
      (orientationSheafStalkIsoOfIsHomeomorph k 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          ((he.homeomorph e).restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
            (f.halfSpaceModelWithCorners hf) rfl).toContinuousMap
          (Homeomorph.isHomeomorph _) z).hom =
    (orientationSheafPushforwardIsoOfIsHomeomorph k (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) e he).hom.hom.app (op V) ≫
      (orientationSheafBoundaryMap k M' hf hn).hom.app (op V) ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M')
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
        ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj V)
        ((he.homeomorph e).restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) rfl z) hz := by
  have h := orientationSheafBoundaryMap_germ_isOpenEmbedding k hf hn e he.isOpenEmbedding V z hz
  rw [pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app_assoc
      k _ _ e he,
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _
      _ (he.isHomeomorph_restrictModelWithCornersBoundary _ _ rfl)] at h
  have h := orientationSheafBoundaryMap_germ_isOpenEmbedding k hf hn e he.isOpenEmbedding V z hz
  rw [pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app_assoc
    k _ _ e he] at h
  set eB := (he.homeomorph e).restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
    (f.halfSpaceModelWithCorners hf) rfl
  -- on `∂M`, the stalk map of the isomorphism of the restriction of `e` inverts the stalk
  -- isomorphism of `eB`; the restriction is generalized, being `eB` only up to `ContinuousMap.ext`
  have key : ∀ (g : C((f.halfSpaceModelWithCorners hf).boundary M,
        (f.halfSpaceModelWithCorners hf).boundary M')) (_ : g = eB.toContinuousMap)
      (hgz : g z ∈ (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj V)
      (hg : IsLocalHomeomorph g),
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M')
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ _ (g z) hgz ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom g)
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M')
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) z).hom ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
            (X := TopCat.of ((f.halfSpaceModelWithCorners hf).boundary M)) z).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)) g hg).hom.hom ≫
        (orientationSheafStalkIsoOfIsHomeomorph k 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)) eB.toContinuousMap (Homeomorph.isHomeomorph _)
            z).hom =
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M')
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ _ (eB z) hz := by
    rintro g rfl hgz hg
    have hS :=
      stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph
        k 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)) 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)) _
        (Homeomorph.isHomeomorph eB) hg z
    -- term steps: the stalk of the identity is at `eB z` written through `TopCat.ofHom`
    exact (whisker_eq _ ((Category.assoc _ _ _).symm.trans (eq_whisker hS _))).trans
      ((whisker_eq _ (Iso.inv_hom_id _)).trans (Category.comp_id _))
  have hid : (orientationSheafPushforwardIsoOfIsHomeomorph k (f.halfSpaceModelWithCorners hf)
        (f.halfSpaceModelWithCorners hf) e he).hom.hom.app (op V) ≫
      (orientationSheafPushforwardIsoOfIsHomeomorph k (f.halfSpaceModelWithCorners hf)
        (f.halfSpaceModelWithCorners hf) e he).inv.hom.app (op V) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id,
      ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app]
  -- term steps: the sections of `𝔬_M` over `e⁻¹ V` are typed in the pushforward `e_* 𝔬_M` in `h`,
  -- and `rw` then builds ill-typed motives
  exact ((Category.id_comp _).symm.trans (eq_whisker hid.symm _)).trans
    ((Category.assoc _ _ _).trans (whisker_eq _ (((reassoc_of% h) _).trans (whisker_eq _
      (key _ (he.restrictModelWithCornersBoundary_isLocalHomeomorph _ _ rfl) hz _)))))

/-- `orientationSheafBoundaryMap_germ_homeomorph` for a homeomorphism `e : M ≃ₜ M'`, restricted
to `∂M ≃ₜ ∂M'` directly by `Homeomorph.restrictModelWithCornersBoundary`. -/
@[reassoc]
theorem orientationSheafBoundaryMap_germ_homeomorph' (hn : Module.finrank ℝ E = n + 1)
    (e : M ≃ₜ M') (V : Opens M') (z : (f.halfSpaceModelWithCorners hf).boundary M)
    (hz : e z ∈ V) :
    (orientationSheafBoundaryMap k M hf hn).hom.app
        (op ((Opens.map (TopCat.ofHom e.toContinuousMap)).obj V)) ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
        ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj
          ((Opens.map (TopCat.ofHom e.toContinuousMap)).obj V)) z hz ≫
      (orientationSheafStalkIsoOfIsHomeomorph k 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          (e.restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
            (f.halfSpaceModelWithCorners hf) rfl).toContinuousMap
          (Homeomorph.isHomeomorph _) z).hom =
    (orientationSheafPushforwardIsoOfIsHomeomorph k (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) e.toContinuousMap e.isHomeomorph).hom.hom.app (op V) ≫
      (orientationSheafBoundaryMap k M' hf hn).hom.app (op V) ≫
      (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M')
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
        ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj V)
        (e.restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) rfl z) hz := by
  -- `IsHomeomorph.homeomorph` rebuilds `e` with another inverse, equal to `e` but not by
  -- definition; `hz` is reverted so that it is rewritten with the goal
  revert hz
  rw [← show e.isHomeomorph.homeomorph e.toContinuousMap = e from Homeomorph.ext fun _ ↦ rfl]
  exact orientationSheafBoundaryMap_germ_homeomorph k hf hn e.toContinuousMap e.isHomeomorph V z

/-- **`orientationSheafStalkIso` is natural under homeomorphisms.** Let `e : M → M'` be a
homeomorphism of Hausdorff spaces charted on the same half-space `{x | 0 ≤ f x}`, and `z` a
boundary point of `M`; `e` carries `∂M` onto `∂M'`
(`IsLocalHomeomorph.preimage_modelWithCorners_boundary`). Then `orientationSheafStalkIso` at `z`
followed by the stalk isomorphism `orientationSheafStalkIsoOfIsHomeomorph` of the restriction
`∂M ≃ₜ ∂M'` of `e` (`Homeomorph.restrictModelWithCornersBoundary`) equals the stalk isomorphism
of `e` from the stalk at `z` to the stalk at `e z` of the orientation sheaves of `M` and `M'`,
followed by `orientationSheafStalkIso` at `e z`.

This is the compatibility of the boundary isomorphism of [Pardon2016, Definition A.6.2] with
homeomorphisms; it follows from `orientationSheafBoundaryMap_germ_homeomorph`. -/
@[reassoc]
theorem orientationSheafStalkIso_hom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom
    (hn : Module.finrank ℝ E = n + 1) (e : C(M, M')) (he : IsHomeomorph e)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) :
    (orientationSheafStalkIso k M hf hn z).hom ≫
      (orientationSheafStalkIsoOfIsHomeomorph k 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          ((he.homeomorph e).restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
            (f.halfSpaceModelWithCorners hf) rfl).toContinuousMap
          (Homeomorph.isHomeomorph _) z).hom =
    (orientationSheafStalkIsoOfIsHomeomorph k (f.halfSpaceModelWithCorners hf)
        (f.halfSpaceModelWithCorners hf) e he z).hom ≫
      (orientationSheafStalkIso k M' hf hn
        ((he.homeomorph e).restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) rfl z)).hom := by
  refine TopCat.Presheaf.stalk_hom_ext_of_isInducing (f := TopCat.ofHom e) he.isInducing _
    fun V hzV ↦ ?_
  refine ((germ_orientationSheafStalkIso_hom_assoc k M hf hn _ z hzV _).trans
    ((orientationSheafBoundaryMap_germ_homeomorph k hf hn e he V z hzV).trans ?_))
  exact (whisker_eq _ (germ_orientationSheafStalkIso_hom k M' hf hn V
    ((he.homeomorph e).restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
      (f.halfSpaceModelWithCorners hf) rfl z) hzV)).symm.trans
    ((Category.assoc _ _ _).symm.trans
      (germ_orientationSheafStalkIsoOfIsHomeomorph_hom_assoc k _ _ e he V z hzV _).symm)


/-- At a boundary point `z` of `M` fixed by a homeomorphism `e : M → M`, the stalk endomorphism
`orientationSheafStalkEndOfIsHomeomorph` of `e` at `z` is carried by `orientationSheafStalkIso`
at `z` to the stalk endomorphism at `z` of the restriction `∂M ≃ₜ ∂M` of `e`
(`Homeomorph.restrictModelWithCornersBoundary`), on the orientation sheaf of `∂M`. -/
@[reassoc]
theorem orientationSheafStalkEndOfIsHomeomorph_comp_orientationSheafStalkIso_hom
    (hn : Module.finrank ℝ E = n + 1) (e : C(M, M)) (he : IsHomeomorph e)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) (hez : e z = z) :
    orientationSheafStalkEndOfIsHomeomorph k (f.halfSpaceModelWithCorners hf) e he z hez ≫
        (orientationSheafStalkIso k M hf hn z).hom =
      (orientationSheafStalkIso k M hf hn z).hom ≫
        orientationSheafStalkEndOfIsHomeomorph k 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          ((he.homeomorph e).restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
            (f.halfSpaceModelWithCorners hf) rfl).toContinuousMap
          (Homeomorph.isHomeomorph _) z (Subtype.ext hez) := by
  -- the second `_def` is given its map and proof: the proof `Homeomorph.isHomeomorph _` states
  -- `IsHomeomorph` of the restriction and not of its `toContinuousMap`, so `rw` does not find it
  rw [orientationSheafStalkEndOfIsHomeomorph_def, Category.assoc,
    orientationSheafStalkEndOfIsHomeomorph_def k _
      ((he.homeomorph e).restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
        (f.halfSpaceModelWithCorners hf) rfl).toContinuousMap (Homeomorph.isHomeomorph _)]
  have hnat := eqToHom_naturality
    (fun w : (f.halfSpaceModelWithCorners hf).boundary M ↦
      (orientationSheafStalkIso k M hf hn w).hom)
    (show (he.homeomorph e).restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
      (f.halfSpaceModelWithCorners hf) rfl z = z from Subtype.ext hez)
  exact (whisker_eq _ hnat).symm.trans
    (orientationSheafStalkIso_hom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_assoc k hf hn e
      he z _).symm

/-- At a boundary point `z` of `M` fixed by a homeomorphism `e : M → M`, the stalk endomorphism
`orientationSheafStalkEndOfIsHomeomorph` of `e` at `z` is multiplication by an integer `c` exactly
when the restriction `∂M ≃ₜ ∂M` of `e` acts on `Hₙ(∂M, ∂M ∖ {z}; k)` as multiplication by `c`,
where `n + 1 = dim E`. -/
theorem orientationSheafStalkEndOfIsHomeomorph_eq_zsmul_iff_of_mem_boundary
    (hn : Module.finrank ℝ E = n + 1) (e : C(M, M)) (he : IsHomeomorph e)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) (hez : e z = z) (c : ℤ) :
    orientationSheafStalkEndOfIsHomeomorph k (f.halfSpaceModelWithCorners hf) e he z hez =
        c • 𝟙 _ ↔
      TauCeti.localHomologyMap (ModuleCat.of k k)
          ((he.homeomorph e).restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
            (f.halfSpaceModelWithCorners hf) rfl).toContinuousMap (S := {z}) (T := {z})
          (fun _ hy ↦ Subtype.ext (he.injective (congrArg Subtype.val hy |>.trans hez.symm)))
          n = c • 𝟙 _ := by
  set e' := (he.homeomorph e).restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
    (f.halfSpaceModelWithCorners hf) rfl
  have hez' : e' z = z := Subtype.ext hez
  have h₁ := orientationSheafStalkEndOfIsHomeomorph_comp_orientationSheafStalkIso_hom
    k hf hn e he z hez
  have h₂ := orientationSheafStalkEndOfIsHomeomorph_comp_orientationSheafStalkLocalHomologyIso_hom
    (E := LinearMap.ker (f : E →ₗ[ℝ] ℝ)) k e'.toContinuousMap (Homeomorph.isHomeomorph _) z hez'
  rw [(orientationSheafStalkIso k M hf hn z).eq_zsmul_id_iff_of_comp_hom_eq_hom_comp h₁ c,
    (orientationSheafStalkLocalHomologyIso k _ (E := LinearMap.ker (f : E →ₗ[ℝ] ℝ))
      z).eq_zsmul_id_iff_of_comp_hom_eq_hom_comp h₂ c,
    Module.Dual.finrank_ker_eq_of_ne_zero (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn]

end HalfSpace

section HalfSpaceOrSelf

variable (k : Type w) [Ring k] {M : Type w} [TopologicalSpace M] [T2Space M] {N : ℕ}
  [ChartedSpace (HalfSpaceOrSelf.{w} N) M]

/-- For a space `M` charted on the model space `HalfSpaceOrSelf N` of dimension `N`, at a boundary
point `z` fixed by a homeomorphism `e : M → M`, the stalk endomorphism
`orientationSheafStalkEndOfIsHomeomorph` of `e` at `z` is multiplication by an integer `c` exactly
when the restriction `∂M ≃ₜ ∂M` of `e` acts on `H_(N-1)(∂M, ∂M ∖ {z}; k)` as multiplication by
`c`. -/
theorem orientationSheafStalkEndOfIsHomeomorph_halfSpaceOrSelf_eq_zsmul_iff
    (e : C(M, M)) (he : IsHomeomorph e) (z : (modelWithCornersHalfSpaceOrSelf.{w} N).boundary M)
    (hez : e z = z) (c : ℤ) :
    orientationSheafStalkEndOfIsHomeomorph k (modelWithCornersHalfSpaceOrSelf N) e he z hez =
        c • 𝟙 _ ↔
      TauCeti.localHomologyMap (ModuleCat.of k k)
          ((he.homeomorph e).restrictModelWithCornersBoundary (modelWithCornersHalfSpaceOrSelf N)
            (modelWithCornersHalfSpaceOrSelf N) rfl).toContinuousMap (S := {z}) (T := {z})
          (fun _ hy ↦ Subtype.ext (he.injective (congrArg Subtype.val hy |>.trans hez.symm)))
          (N - 1) = c • 𝟙 _ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
    (ne_zero_of_mem_boundary_modelWithCornersHalfSpaceOrSelf z.property)
  -- `hez` and the goal depend on `z`, whose type has the model in it, so the rewrite needs them
  -- reverted: `rw [...] at z hez ⊢` would leave `hez` and the goal about the old `z`.
  revert z hez
  rw [modelWithCornersHalfSpaceOrSelf_succ]
  exact fun z hez ↦
    orientationSheafStalkEndOfIsHomeomorph_eq_zsmul_iff_of_mem_boundary k
      (halfSpaceFunctionalOrZero_succ_ne_zero m)
      (by rw [finrank_ulift, finrank_euclideanSpace_fin]; omega) e he z hez c

end HalfSpaceOrSelf

end SymplecticGeometry

end
