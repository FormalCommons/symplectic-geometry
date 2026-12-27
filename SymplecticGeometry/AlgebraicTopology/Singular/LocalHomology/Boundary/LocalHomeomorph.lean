/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph
public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.OpenEmbedding

/-!
# The boundary map of orientation sheaves under open embeddings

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
`c (z, 1 / 2)` and on the boundary, the stalk maps of the isomorphisms are the inverses of the
local homology isomorphisms `TauCeti.localHomologyIsoOfIsLocalHomeomorph`
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior`,
`orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_modelWithCornersSelf`), which for open
embeddings are the maps of local homology of the embeddings
(`TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding`).

## Main results

* `TauCeti.IsCollar.collarSegment_embeddingCollar`: the segment of the collar carried by an
  embedding is the image of the segment of the collar.
* `SymplecticGeometry.orientationSheafBoundaryMap_germ_isOpenEmbedding`: the boundary maps commute
  with `orientationSheafPullbackIsoOfIsLocalHomeomorph` for open embeddings, on germs at boundary
  points.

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

section Interior

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H') [ChartedSpace H' M']

/-- **The isomorphism of orientation sheaves of an open embedding, on germs at interior
points.** Let `φ : M → M'` be an open embedding, `p` a point of the interior of `M` and `q = φ p`.
A section of the orientation sheaf of `M'` over an open `V ∋ q`, sent to the orientation sheaf of
`M` over `φ⁻¹ V` by the unit of the pullback adjunction and
`orientationSheafPullbackIsoOfIsLocalHomeomorph` of `φ`, has a germ at `p`, read in
`H_d(M, M ∖ p)` through `orientationSheafStalkIsoOfMemInterior` (`d = dim E`), that the map of
local homology of `φ` sends to the germ of the section at `q`, read in `H_d(M', M' ∖ q)`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ
    (φ : C(M, M')) (hφ : IsOpenEmbedding φ) (V : Opens M') (p : I.interior M)
    (hpV : p.val ∈ (Opens.map (TopCat.ofHom φ)).obj V) (q : M') (hq : φ p = q)
    (hqI : q ∈ I'.interior M') (d : ℕ) (hd : Module.finrank ℝ E = d) :
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom φ) (orientationSheaf k M' I')).app
        (op V) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' φ hφ.isLocalHomeomorph).hom.hom.app
        (op ((Opens.map (TopCat.ofHom φ)).obj V)) ≫
      (orientationSheaf k M I).presheaf.germ _ p.val hpV ≫
      (orientationSheafStalkIsoOfMemInterior k M I p).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({p.val} : Set M)) hd) ≫
      localHomologyMap (ModuleCat.of k k) φ (S := {p.val}) (T := {q})
        (fun _ hx ↦ hφ.injective ((mem_singleton_iff.1 hx).trans hq.symm)) d =
    (orientationSheaf k M' I').presheaf.germ V q (hq ▸ hpV) ≫
      (orientationSheafStalkIsoOfMemInterior k M' I' ⟨q, hqI⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({q} : Set M')) hd) := by
  subst hq hd
  simp only [eqToHom_refl, Category.comp_id]
  have hS :=
    orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
      k I I' φ hφ.isLocalHomeomorph p
  rw [TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding _ _ hφ,
    TauCeti.localHomologyIsoOfIsOpenEmbedding_hom] at hS
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    ← TopCat.Sheaf.germ_stalkPullbackIso_hom_assoc]
  exact whisker_eq _ hS

end Interior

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
  set c' := IsCollar.embeddingCollar hφ.isEmbedding c
  have hc' : IsCollar (Subtype.val : ↥(φ '' D) → M') c' :=
    IsCollar.isCollar_embeddingCollar c hφ hc
  have hDB' : φ '' D ⊆ (f.halfSpaceModelWithCorners hf).boundary M' := by
    rw [← heB] at hDB
    exact image_subset_iff.2 hDB
  have hcI' : ∀ x, 0 < (x.2 : ℝ) → c' x ∈ (f.halfSpaceModelWithCorners hf).interior M' :=
    fun x hx ↦ by
      -- `show`: `c'` is a local definition, which `rw` does not unfold
      rw [show c' x = IsCollar.embeddingCollar hφ.isEmbedding c x from rfl,
        IsCollar.embeddingCollar_def, Function.comp_apply, Function.comp_apply, ← mem_preimage,
        heI]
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

end SymplecticGeometry

end
