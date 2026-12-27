/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.OpenEmbedding
public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.OpenEmbedding
public import SymplecticGeometry.Topology.Sheaves.BaseChange
import SymplecticGeometry.Topology.IsLocalHomeomorph
import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# The boundary map of orientation sheaves under local homeomorphisms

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

The proof adapts that of `SymplecticGeometry.orientationSheafBoundaryMap_germ_homeomorph`, the
same statement for homeomorphisms. It takes a local collar `c` of `∂M` at `z` inside `φ⁻¹ V`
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

Read on stalks, through `SymplecticGeometry.orientationSheafStalkIso` at `z` and at `φ z`, this
says that `orientationSheafStalkIso` is natural under open embeddings.
The same holds
for a local homeomorphism `φ`, which need not be injective
(`SymplecticGeometry.orientationSheafStalkIso_hom_naturality`): near `z`, `φ` is an open embedding
on an open set `U` (`IsLocalHomeomorph.isOpenCover_isOpenEmbedding_comp_val`), with inclusion
`j : U → M`. The statement for the open embeddings `j` and `φ ∘ j`, and the composition laws
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp` for `φ ∘ j` and for its
restriction `∂φ ∘ ∂j` to the boundaries, read on stalks by
`TopCat.Sheaf.stalkPullbackIso_ofHom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_trans`,
give it for `φ` at `z = j z'`.

As morphisms of sheaves on `M`, from `φ^* 𝔬_M'` to `i_* 𝔬_∂M`, `i` the inclusion of `∂M`, the
isomorphism for `φ` followed by the boundary map of `M` is then `φ^*` of the boundary map of `M'`,
followed by the base change morphism `TopCat.Sheaf.pullbackPushforwardBaseChange` of the square
`i' ∘ ∂φ = φ ∘ i` and by `i_*` of the isomorphism for `∂φ`
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_orientationSheafBoundaryMap`).
Both sides map into a pushforward along `i`, so they agree once their stalk maps at the points of
`∂M` do (`TopCat.Sheaf.hom_ext_pushforward_of_stalkFunctor_map`); there the base change morphism
is the identity on germs (`TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app`), and
the stalk form above gives the rest.

The proof of `TauCeti.IsCollar.collarSegment_embeddingCollar` adapts that of
`TauCeti.IsCollar.collarSegment_homeomorphCollar`, its counterpart for homeomorphisms.

## Main results

* `TauCeti.IsCollar.collarSegment_embeddingCollar`: the segment of the collar carried by an
  embedding is the image of the segment of the collar.
* `SymplecticGeometry.orientationSheafBoundaryMap_germ_isOpenEmbedding`: the boundary maps commute
  with `orientationSheafPullbackIsoOfIsLocalHomeomorph` for open embeddings, on germs at boundary
  points.
* `SymplecticGeometry.orientationSheafStalkIso_hom_naturality`: `orientationSheafStalkIso` is
  natural under local homeomorphisms.
* `orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_orientationSheafBoundaryMap`:
  the boundary maps commute with `orientationSheafPullbackIsoOfIsLocalHomeomorph` for local
  homeomorphisms, as morphisms of sheaves.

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

namespace TauCeti.IsCollar

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {φ : X → X'}
  (hφ : IsEmbedding φ) {D : Set X} (c : D × Ico (0 : ℝ) 1 → X)

/-- The segment of the collar carried by an embedding `φ`, above `φ z`, is the image under `φ` of
the segment of `c` above `z`. -/
lemma collarSegment_embeddingCollar (z : D) :
    collarSegment (embeddingCollar hφ c) (hφ.homeomorphImage D z) = φ '' collarSegment c z := by
  ext x
  simp only [mem_collarSegment_iff, embeddingCollar_image_apply, mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩

end TauCeti.IsCollar

namespace SymplecticGeometry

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


/-- **`orientationSheafStalkIso` is natural under open embeddings.** Let `φ : M → M'` be an open
embedding of Hausdorff spaces charted on the same half-space, `∂φ : ∂M → ∂M'` its restriction to
the boundaries, and `z` a boundary point of `M`. Then two maps from the stalk of the orientation
sheaf of `M'` at `φ z` to the stalk at `z` of the orientation sheaf of `∂M` agree:
`orientationSheafStalkIso` at `φ z`, followed by `TopCat.Sheaf.stalkPullbackIso` for `∂φ` and the
stalk map of `orientationSheafPullbackIsoOfIsLocalHomeomorph` for `∂φ`; and
`TopCat.Sheaf.stalkPullbackIso` for `φ` with the stalk map of
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for `φ`, followed by `orientationSheafStalkIso`
at `z`. It is `orientationSheafBoundaryMap_germ_isOpenEmbedding` read on stalks. -/
private theorem orientationSheafStalkIso_hom_naturality_of_isOpenEmbedding
    (hn : Module.finrank ℝ E = n + 1) (φ : C(M, M')) (hφ : IsOpenEmbedding φ)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) :
    (orientationSheafStalkIso k M' hf hn
        (hφ.isLocalHomeomorph.restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) rfl z)).hom ≫
      (TopCat.Sheaf.stalkPullbackIso _
        (TopCat.ofHom (hφ.isLocalHomeomorph.restrictModelWithCornersBoundary
          (f.halfSpaceModelWithCorners hf) (f.halfSpaceModelWithCorners hf) rfl))
        (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M')
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) z).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (X := TopCat.of ((f.halfSpaceModelWithCorners hf).boundary M)) z).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)) 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          (hφ.isLocalHomeomorph.restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
            (f.halfSpaceModelWithCorners hf) rfl)
          (hφ.isLocalHomeomorph.isLocalHomeomorph_restrictModelWithCornersBoundary
            (f.halfSpaceModelWithCorners hf) (f.halfSpaceModelWithCorners hf) rfl)).hom.hom =
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom φ)
        (orientationSheaf k M' (f.halfSpaceModelWithCorners hf)) (z : M)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of M) (z : M)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) φ hφ.isLocalHomeomorph).hom.hom ≫
      (orientationSheafStalkIso k M hf hn z).hom := by
  refine TopCat.Presheaf.stalk_hom_ext
    (orientationSheaf k M' (f.halfSpaceModelWithCorners hf)).presheaf fun V hz ↦ ?_
  refine ((Category.assoc _ _ _).symm.trans ((eq_whisker
    (germ_orientationSheafStalkIso_hom k M' hf hn V _ hz) _).trans (Category.assoc _ _ _))).trans ?_
  refine (orientationSheafBoundaryMap_germ_isOpenEmbedding k hf hn φ hφ V z hz).symm.trans ?_
  refine Eq.trans ?_ (TopCat.Sheaf.germ_stalkPullbackIso_hom_assoc (TopCat.ofHom φ)
    (orientationSheaf k M' (f.halfSpaceModelWithCorners hf)) (z : M) V hz _).symm
  refine whisker_eq _ (Eq.trans ?_ (TopCat.Presheaf.stalkFunctor_map_germ_assoc
    ((Opens.map (TopCat.ofHom φ)).obj V) (z : M) (Opens.mem_map.2 hz)
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k (f.halfSpaceModelWithCorners hf)
      (f.halfSpaceModelWithCorners hf) φ hφ.isLocalHomeomorph).hom.hom _).symm)
  exact whisker_eq _ (germ_orientationSheafStalkIso_hom k M hf hn _ z _).symm

/-- **`orientationSheafStalkIso` is natural under local homeomorphisms.** Let `φ : M → M'` be a
local homeomorphism of Hausdorff spaces charted on the same half-space, which need not be
injective, `∂φ : ∂M → ∂M'` its restriction to the boundaries, and `z` a boundary point of `M`.
Then two maps from the stalk of the orientation sheaf of `M'` at `φ z` to the stalk at `z` of the
orientation sheaf of `∂M` agree: `orientationSheafStalkIso` at `φ z`, followed by
`TopCat.Sheaf.stalkPullbackIso` for `∂φ` and the stalk map of
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for `∂φ`; and `TopCat.Sheaf.stalkPullbackIso`
for `φ` with the stalk map of `orientationSheafPullbackIsoOfIsLocalHomeomorph` for `φ`, followed
by `orientationSheafStalkIso` at `z`. -/
theorem orientationSheafStalkIso_hom_naturality
    (hn : Module.finrank ℝ E = n + 1) (φ : C(M, M')) (hφ : IsLocalHomeomorph φ)
    (z : (f.halfSpaceModelWithCorners hf).boundary M) :
    (orientationSheafStalkIso k M' hf hn
        (hφ.restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) rfl z)).hom ≫
      (TopCat.Sheaf.stalkPullbackIso _
        (TopCat.ofHom (hφ.restrictModelWithCornersBoundary
          (f.halfSpaceModelWithCorners hf) (f.halfSpaceModelWithCorners hf) rfl))
        (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M')
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) z).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (X := TopCat.of ((f.halfSpaceModelWithCorners hf).boundary M)) z).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)) 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
          (hφ.restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
            (f.halfSpaceModelWithCorners hf) rfl)
          (hφ.isLocalHomeomorph_restrictModelWithCornersBoundary
            (f.halfSpaceModelWithCorners hf) (f.halfSpaceModelWithCorners hf) rfl)).hom.hom =
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom φ)
        (orientationSheaf k M' (f.halfSpaceModelWithCorners hf)) (z : M)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of M) (z : M)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) φ hφ).hom.hom ≫
      (orientationSheafStalkIso k M hf hn z).hom := by
  let I := f.halfSpaceModelWithCorners hf
  let J := 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
  -- an open set `U ∋ z` on which `φ` is an open embedding, with its inclusion `j`
  obtain ⟨⟨U, hU⟩, hzU⟩ := hφ.isOpenCover_isOpenEmbedding_comp_val.exists_mem (z : M)
  let j : C(U, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hj : IsOpenEmbedding j := U.isOpen.isOpenEmbedding_subtypeVal
  have hψ : IsOpenEmbedding (φ.comp j) := hU
  have hjl := hj.isLocalHomeomorph
  let z' : I.boundary U :=
    ⟨⟨z, hzU⟩, (hjl.mem_modelWithCorners_boundary_iff I I rfl ⟨z, hzU⟩).1 z.property⟩
  let φB := hφ.restrictModelWithCornersBoundary I I rfl
  have hφB := hφ.isLocalHomeomorph_restrictModelWithCornersBoundary I I rfl
  let jB := hjl.restrictModelWithCornersBoundary I I rfl
  have hjB := hjl.isLocalHomeomorph_restrictModelWithCornersBoundary I I rfl
  -- the composition laws, for `φ ∘ j` and for its restriction `∂φ ∘ ∂j` to the boundaries
  have hM :=
    TopCat.Sheaf.stalkPullbackIso_ofHom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_trans
      j φ _ (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I φ hφ)
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I j hjl) (z' : U)
  rw [← orientationSheafPullbackIsoOfIsLocalHomeomorph_comp k I I I j φ hjl hφ] at hM
  have hB :=
    TopCat.Sheaf.stalkPullbackIso_ofHom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_trans
      jB φB _ (orientationSheafPullbackIsoOfIsLocalHomeomorph k J J φB hφB)
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k J J jB hjB) z'
  rw [← orientationSheafPullbackIsoOfIsLocalHomeomorph_comp k J J J jB φB hjB hφB] at hB
  have h1 := orientationSheafStalkIso_hom_naturality_of_isOpenEmbedding k hf hn (φ.comp j) hψ z'
  have h2 := orientationSheafStalkIso_hom_naturality_of_isOpenEmbedding k hf hn j hj z'
  -- cancel the isomorphism of stalks that `∂j` gives at `z'`
  refine (cancel_mono ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom jB)
    (orientationSheaf k (I.boundary M) J) z').hom ≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (I.boundary U)) z').map
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k J J jB hjB).hom.hom)).1 ?_
  refine (whisker_eq _ hB.symm).trans ?_
  refine h1.trans ?_
  refine (eq_whisker hM _).trans ?_
  simp only [Category.assoc]
  exact whisker_eq _ (whisker_eq _ h2.symm)

/-- **The boundary map of the orientation sheaf commutes with local homeomorphisms.** Let
`φ : M → M'` be a local homeomorphism of Hausdorff spaces charted on the same half-space
`{x | 0 ≤ f x}`, `∂φ : ∂M → ∂M'` its restriction to the boundaries
(`IsLocalHomeomorph.restrictModelWithCornersBoundary`), and `i : ∂M → M`, `i' : ∂M' → M'` the
inclusions, so that `i' ∘ ∂φ = φ ∘ i`. As morphisms of sheaves on `M` from `φ^* 𝔬_M'` to
`i_* 𝔬_∂M`, the isomorphism `φ^* 𝔬_M' ≅ 𝔬_M` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`
followed by the boundary map `orientationSheafBoundaryMap` of `M` equals `φ^*` of the boundary
map of `M'`, followed by the base change morphism `φ^* i'_* ⟶ i_* (∂φ)^*` of that square
(`TopCat.Sheaf.pullbackPushforwardBaseChange`) and by `i_*` of the isomorphism
`(∂φ)^* 𝔬_∂M' ≅ 𝔬_∂M`. There is no sign. -/
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_orientationSheafBoundaryMap
    (hn : Module.finrank ℝ E = n + 1) (φ : C(M, M')) (hφ : IsLocalHomeomorph φ) :
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k (f.halfSpaceModelWithCorners hf)
        (f.halfSpaceModelWithCorners hf) φ hφ).hom ≫ orientationSheafBoundaryMap k M hf hn =
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ)).map
          (orientationSheafBoundaryMap k M' hf hn) ≫
        (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (hφ.ofHom_restrictModelWithCornersBoundary_comp_subtypeVal
            (f.halfSpaceModelWithCorners hf) (f.halfSpaceModelWithCorners hf) rfl)).app
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary M')
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.ofHom
              (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)) 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
            (hφ.restrictModelWithCornersBoundary (f.halfSpaceModelWithCorners hf)
              (f.halfSpaceModelWithCorners hf) rfl)
            (hφ.isLocalHomeomorph_restrictModelWithCornersBoundary
              (f.halfSpaceModelWithCorners hf) (f.halfSpaceModelWithCorners hf) rfl)).hom := by
  let I := f.halfSpaceModelWithCorners hf
  let J := 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
  refine TopCat.Sheaf.hom_ext_pushforward_of_stalkFunctor_map fun x ↦ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  refine (cancel_epi (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom φ)
    (orientationSheaf k M' I) (x : M)).hom).1 ?_
  refine (cancel_mono (TopCat.Presheaf.stalkPushforwardIso
    (f := TopCat.ofHom (ContinuousMap.subtypeVal (I.boundary M))) Topology.IsInducing.subtypeVal
    (orientationSheaf k (I.boundary M) J).presheaf x).hom).1 ?_
  -- the left side, through `orientationSheafStalkIso` at `x` and the naturality above
  refine (whisker_eq _ (whisker_eq _ (orientationSheafStalkIso_hom k M hf hn x).symm)).trans ?_
  refine (orientationSheafStalkIso_hom_naturality k hf hn φ hφ x).symm.trans ?_
  -- the right side: move the boundary map of `M'` to the stalk at `φ x`
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (whisker_eq _ (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc (TopCat.ofHom φ)
    (orientationSheafBoundaryMap k M' hf hn) (x : M) _)
  have hN := TopCat.Presheaf.stalkPushforward_naturality (C := ModuleCat.{w} k)
    (f := TopCat.ofHom (ContinuousMap.subtypeVal (I.boundary M)))
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k J J
      (hφ.restrictModelWithCornersBoundary I I rfl)
      (hφ.isLocalHomeomorph_restrictModelWithCornersBoundary I I rfl)).hom.hom x
  have hC := TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app (ModuleCat.{w} k)
    (hφ.ofHom_restrictModelWithCornersBoundary_comp_subtypeVal I I rfl)
    (orientationSheaf k (I.boundary M') J) x
  have hC₀ := (Category.assoc _ _ _).trans hC
  have hC' := (Iso.comp_inv_eq _).1 hC₀
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _
    ((whisker_eq _ (TopCat.Presheaf.stalkPushforwardIso_hom _ _ _)).trans hN).symm)))
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _)))
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (eq_whisker hC'.symm _)))
  have hS := stalkFunctor_map_orientationSheafBoundaryMap_comp_stalkSpecializes k M' hf hn
    (hφ.restrictModelWithCornersBoundary I I rfl x) (φ x) (specializes_refl _)
  have hr : (orientationSheaf k M' (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes
      (specializes_refl _ : ((hφ.restrictModelWithCornersBoundary I I rfl x : M') ⤳ φ x)) = 𝟙 _ :=
    TopCat.Presheaf.stalkSpecializes_refl _ _
  replace hS := hS.trans ((eq_whisker hr _).trans (Category.id_comp _))
  simp only [Category.assoc]
  refine (eq_whisker hS.symm _).trans ?_
  refine Eq.trans ?_ (whisker_eq _ (Iso.hom_inv_id_assoc _ _).symm)
  exact Category.assoc _ _ _

end SymplecticGeometry

end
