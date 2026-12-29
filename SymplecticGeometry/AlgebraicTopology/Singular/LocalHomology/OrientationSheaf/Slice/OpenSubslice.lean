/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph.Corners
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk

/-!
# The stalk isomorphism of a slice on an open subslice

Let `T` be charted with corners, let `ν : T → F` be a normal coordinate of two slices
`S₁ ⊆ S₂` of `T` (`SymplecticGeometry.IsNormalCoordinate`), both charted on the same `H'`, and
suppose that the inclusion `ι : S₁ → S₂` is a local homeomorphism, so that `S₁` is open in `S₂`.
At a point `x` of `S₁` in the manifold interiors of `T` and of `S₁`, this file shows that the
stalk isomorphism `SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv` of `S₁` at
`x` is that of `S₂` at `ι x`, followed by the identity on `k ⊗ o_F` tensored with the stalk map of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` along `ι`, read through
`TopCat.Sheaf.stalkPullbackIso`
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_inclusion_apply`). It is the
analogue, for the identity of `T` and an open subslice, of
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_isLocalHomeomorph_apply`
(`Slice/LocalHomeomorph.lean`), whose proof it follows.

The proof reads both stalk isomorphisms through normal slice charts. Choose an open set `V` of `T`
that meets `S₂` exactly in `S₁`. A normal slice chart `e` of `(ν, S₂)` at `x`, restricted to `V`,
is a normal slice chart of `(ν, S₁)`
(`SymplecticGeometry.IsNormalSliceChart.restrOpen_of_inter_eq`), and its product chart is that of
`e` after `id × ι`. So the local homology isomorphism of the product chart of the restriction is
the map of local homology of `id × ι`, followed by that of `e`
(`IsNormalSliceChart.localHomologyProductChartIso_hom_comp_localHomologyMap_eq`).
The cross product with the orientation line commutes with the map of `ι`
(`SymplecticGeometry.localHomologyMap_comp_orientationLineCross`), and the stalk map along `ι` is
the inverse of the local homology isomorphism of `ι`
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior`),
which for an open embedding is its map of local homology.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps `ψ_IJ`,
  which needs a comparison of the orientation sheaf of the zero set of `s_(J∖I)` in `X_J^reg` over
  `X_I^reg`, a slice, with that of `X_J^reg` twisted by the orientation line of `E_(J∖I)`, here for
  a general slice) and Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

noncomputable section

open CategoryTheory Set Topology Manifold Module TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalSliceChart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {T : Type*} [TopologicalSpace T] [ChartedSpace H T]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {F : Type*} [TopologicalSpace F] [Zero F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}

/-- **A normal slice chart restricted to an open set.** The restriction of a normal slice chart
of `(ν, C)` to an open set `V` is a normal slice chart of `(ν, C₁)` for every `C₁` with the same
trace on `V` as `C`. -/
theorem restrOpen_of_inter_eq (he : IsNormalSliceChart I I' ν C e) {C₁ V : Set T}
    (hV : IsOpen V) (hC : C₁ ∩ V = C ∩ V) :
    IsNormalSliceChart I I' ν C₁ (e.restrOpen V hV) where
  fst_eq y hy := by
    rw [OpenPartialHomeomorph.restrOpen_source] at hy
    rw [OpenPartialHomeomorph.coe_restrOpen]
    exact he.fst_eq y hy.1
  isSliceChart := TauCeti.isSliceChart_iff.2 fun y hy ↦ by
    rw [OpenPartialHomeomorph.restrOpen_source] at hy
    rw [OpenPartialHomeomorph.coe_restrOpen, ← he.isSliceChart.mem_iff hy.1]
    exact ⟨fun h ↦ ((Set.ext_iff.1 hC y).1 ⟨h, hy.2⟩).1,
      fun h ↦ ((Set.ext_iff.1 hC y).2 ⟨h, hy.2⟩).1⟩
  mem_interior_iff y hy := by
    rw [OpenPartialHomeomorph.restrOpen_source] at hy
    rw [OpenPartialHomeomorph.coe_restrOpen]
    exact he.mem_interior_iff y hy.1

end IsNormalSliceChart

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {S₁ S₂ : Set T} [ChartedSpace H' S₁] [ChartedSpace H' S₂]

variable (k : Type w) [CommRing k]

/-- **The stalk isomorphism of a slice on an open subslice.** Let `ν` be a normal coordinate of
two slices `S₁ ⊆ S₂` of `T`, and let the inclusion `ι : S₁ → S₂` be a local homeomorphism. At a
point `x` of `S₁` in the manifold interiors of `T` and of `S₁`, read the stalk of the orientation
sheaf of `S₂` at `ι x` in that of `S₁` at `x` through the stalk map of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for `ι` after
`TopCat.Sheaf.stalkPullbackIso`. Then the stalk isomorphism
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv` of `S₁` at `x` is that of `S₂`
at `ι x`, followed by the identity on `k ⊗ o_F` tensored with that stalk map. -/
theorem orientationSheafStalkEquiv_inclusion_apply (h₁ : IsNormalCoordinate I I' ν S₁)
    (h₂ : IsNormalCoordinate I I' ν S₂) (hS : S₁ ⊆ S₂)
    (hι : IsLocalHomeomorph (ContinuousMap.inclusion hS)) (x : S₁)
    (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior S₁)
    (s : (orientationSheaf k T I).presheaf.stalk (x : T)) :
    h₁.orientationSheafStalkEquiv k x hxT hxC s =
      LinearMap.lTensor _
        ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hS))
            (orientationSheaf k S₂ I') x).hom ≫
          (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of S₁) x).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' (ContinuousMap.inclusion hS)
              hι).hom.hom).hom
        (h₂.orientationSheafStalkEquiv k (ContinuousMap.inclusion hS x) hxT
          ((hι.mem_modelWithCorners_interior_iff I' I' rfl x).2 hxC) s) := by
  have hxC' := (hι.mem_modelWithCorners_interior_iff I' I' rfl x).2 hxC
  have hιinj : Function.Injective (ContinuousMap.inclusion hS) := inclusion_injective hS
  have hιpre : ContinuousMap.inclusion hS ⁻¹' {ContinuousMap.inclusion hS x} ⊆ {x} :=
    fun _ hy ↦ hιinj hy
  -- an open set `V` of `T` that meets `S₂` exactly in `S₁`
  obtain ⟨V, hV, hVS⟩ := isOpen_induced_iff.1 hι.isOpenMap.isOpen_range
  have hC : S₁ ∩ V = S₂ ∩ V := Set.ext fun y ↦
    ⟨fun hy ↦ ⟨hS hy.1, hy.2⟩, fun hy ↦ by
      obtain ⟨z, hz⟩ := (Set.ext_iff.1 hVS ⟨y, hy.1⟩).1 hy.2
      exact ⟨(show (z : T) = y from congrArg Subtype.val hz) ▸ z.property, hy.2⟩⟩
  have hxV : (x : T) ∈ V := (Set.ext_iff.1 hVS (ContinuousMap.inclusion hS x)).2 ⟨x, rfl⟩
  -- a normal slice chart of `S₂` at `x`, and its restriction to `V`, a normal slice chart of `S₁`
  set e₂ := h₂.chart (ContinuousMap.inclusion hS x)
  have he₂ := h₂.isNormalSliceChart_chart (ContinuousMap.inclusion hS x)
  have hx₂ : ((ContinuousMap.inclusion hS x : S₂) : T) ∈ e₂.source := h₂.mem_chart_source _
  have he₁ := he₂.restrOpen_of_inter_eq hV hC
  have hx₁ : (x : T) ∈ (e₂.restrOpen V hV).source := ⟨hx₂, hxV⟩
  rw [h₁.orientationSheafStalkEquiv_eq k he₁ x hx₁ hxT hxC,
    h₂.orientationSheafStalkEquiv_eq k he₂ (ContinuousMap.inclusion hS x) hx₂ hxT hxC']
  have : Nonempty S₁ := ⟨x⟩
  have : Nonempty S₂ := ⟨ContinuousMap.inclusion hS x⟩
  -- the product chart of the restriction is that of `e₂` after `id × ι`
  set g : C(F × S₁, F × S₂) := (ContinuousMap.id F).prodMap (ContinuousMap.inclusion hS)
  have hg : g ⁻¹' {((0 : F), ContinuousMap.inclusion hS x)} ⊆ {((0 : F), x)} :=
    ContinuousMap.preimage_id_prodMap_singleton_subset _ 0 hιpre
  have hgs : ∀ p ∈ he₁.productChart.source, g p ∈ he₂.productChart.source := fun p hp ↦ by
    rw [IsNormalSliceChart.mem_productChart_source_iff] at hp ⊢
    exact ⟨⟨hp.1.1.1, hp.1.2⟩, hp.2.1⟩
  have hgr : ∀ p : he₁.productChart.source,
      ((ContinuousMap.id _) (he₁.productChartInterior p) : T) = he₂.productChart (g p) :=
    fun p ↦ by
      rw [ContinuousMap.id_apply, IsNormalSliceChart.coe_productChartInterior_apply,
        IsNormalSliceChart.productChart_apply, IsNormalSliceChart.productChart_apply,
        OpenPartialHomeomorph.coe_restrOpen, OpenPartialHomeomorph.coe_restrOpen_symm]
      -- `rfl`: `ContinuousMap.inclusion hS` does not change the point of `T`
      rfl
  have hP := he₁.localHomologyProductChartIso_hom_comp_localHomologyMap_eq k he₂ x hx₁ hxT
    (ContinuousMap.inclusion hS x) hx₂ hxT g hg (ContinuousMap.id _) (fun _ h ↦ h) hgs hgr
  have hid : localHomologyMap (S := {(⟨x, hxT⟩ : I.interior T)})
      (T := {(⟨ContinuousMap.inclusion hS x, hxT⟩ : I.interior T)}) (ModuleCat.of k k)
      (ContinuousMap.id _) (fun _ h ↦ h) (finrank ℝ E) = 𝟙 _ :=
    localHomologyMap_eq_id _ rfl _ _
  rw [hid, eqToHom_refl, Category.id_comp] at hP
  replace hP := (Category.comp_id _).symm.trans hP
  set P₁ := he₁.localHomologyProductChartIso k x hx₁ hxT
  set P₂ := he₂.localHomologyProductChartIso k (ContinuousMap.inclusion hS x) hx₂ hxT
  set Mg := localHomologyMap (ModuleCat.of k k) g hg (finrank ℝ F + finrank ℝ E')
  have hinv : ∀ w, Mg (P₁.inv w) = P₂.inv w := fun w ↦
    (Iso.hom_inv_id_apply P₂ _).symm.trans (congrArg P₂.inv.hom
      ((ConcreteCategory.comp_apply _ _ _).symm.trans
        ((ConcreteCategory.congr_hom hP (P₁.inv w)).symm.trans (Iso.inv_hom_id_apply P₁ w))))
  have hMg : Function.Injective Mg := fun a b hab ↦ by
    have ha := hinv (P₁.hom a)
    have hb := hinv (P₁.hom b)
    rw [Iso.hom_inv_id_apply] at ha hb
    exact P₁.toLinearEquiv.injective (P₂.toLinearEquiv.symm.injective
      (ha.symm.trans (hab.trans hb)))
  -- the stalk map of `ι` is the inverse of the map of local homology of `ι`
  set a := finrank ℝ E'
  set φ := (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hS))
      (orientationSheaf k S₂ I') x).hom ≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of S₁) x).map
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' (ContinuousMap.inclusion hS)
        hι).hom.hom
  have hιe : IsOpenEmbedding (ContinuousMap.inclusion hS) :=
    hι.isOpenEmbedding_of_injective hιinj
  have hLC : (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hι x a).hom =
      localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hS) hιpre a := by
    rw [localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding _ hι hιe,
      localHomologyIsoOfIsOpenEmbedding_hom]
    -- `rfl`: the continuous map that `localHomologyIsoOfIsOpenEmbedding_hom` builds from the
    -- open embedding is `ContinuousMap.inclusion hS` itself
    rfl
  have hCs : ∀ v, localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hS) hιpre a
      ((orientationSheafStalkIsoOfMemInterior k S₁ I' ⟨x, hxC⟩).hom (φ v)) =
      (orientationSheafStalkIsoOfMemInterior k S₂ I' ⟨ContinuousMap.inclusion hS x, hxC'⟩).hom v :=
    fun v ↦ by
    rw [← hLC]
    exact ConcreteCategory.congr_hom
      (orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
        k I' I' (ContinuousMap.inclusion hS) hι ⟨x, hxC⟩) v
  set z := he₂.orientationSheafStalkEquiv k (ContinuousMap.inclusion hS x) hx₂ hxT hxC' s
  have hlin : ((localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hS) hιpre
      a).hom.lTensor (k ⊗[ℤ] orientationModule F)) ∘ₗ LinearMap.lTensor _
      (orientationSheafStalkIsoOfMemInterior k S₁ I' ⟨x, hxC⟩).hom.hom ∘ₗ
      LinearMap.lTensor _ φ.hom =
      LinearMap.lTensor _ (orientationSheafStalkIsoOfMemInterior k S₂ I'
        ⟨ContinuousMap.inclusion hS x, hxC'⟩).hom.hom :=
    TensorProduct.ext' fun u v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul]
      exact congrArg (u ⊗ₜ ·) (hCs v)
  -- compare both sides after the cross product with the orientation line and the map of `id × ι`
  refine (orientationLineCrossStalkEquiv k F I' ⟨x, hxC⟩).injective (hMg ?_)
  rw [orientationLineCrossStalkEquiv_apply, orientationLineCrossStalkEquiv_apply,
    he₁.orientationLineCross_map_orientationSheafStalkEquiv k x hx₁ hxT hxC s, hinv]
  have hs₂ := he₂.orientationLineCross_map_orientationSheafStalkEquiv k
    (ContinuousMap.inclusion hS x) hx₂ hxT hxC' s
  have hcross := LinearMap.congr_fun
    (localHomologyMap_comp_orientationLineCross k F (ContinuousMap.inclusion hS) hιpre a)
    ((orientationSheafStalkIsoOfMemInterior k S₁ I' ⟨x, hxC⟩).hom.hom.lTensor _
      (LinearMap.lTensor _ φ.hom z))
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcross
  -- `exact`: `hs₂` is stated at `ι x`, the goal at `x`, the same point of `T`
  exact hs₂.symm.trans ((congrArg (orientationLineCross k F (ContinuousMap.inclusion hS x) a)
    (LinearMap.congr_fun hlin z)).symm.trans hcross.symm)

end IsNormalCoordinate

end SymplecticGeometry

end
