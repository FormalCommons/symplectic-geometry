/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph.Corners
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorStalk
import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom

/-!
# The slice isomorphism on an open subslice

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

The same holds for the slice isomorphisms of sheaves,
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`: pulled back along `ι` and
followed by the comparison of orientation sheaves along `ι`, that of `S₂` is that of `S₁` after
the identification `ι^* i₂^* ≅ i₁^*` of the pullbacks along the inclusions into `T`
(`SymplecticGeometry.IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_of_subset`).
Its form for slices charted on `HalfSpaceOrSelf m'` and `HalfSpaceOrSelf n'` with `m' = n'` given
as an equation, where the comparison along `ι` is
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`, is
`pullback_map_sliceOrientationSheafIso_comp_ofEq_of_subset`; it chains with
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`
(`Slice/HalfSpaceOrSelf.lean`). The proof follows that of
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph`
(`Slice/LocalHomeomorph.lean`): both sides are compared on stalks at interior points
(`SymplecticGeometry.orientationSheaf_hom_ext`), where
`stalkFunctor_map_sliceOrientationSheafIso_hom` reads each slice isomorphism through its stalk
isomorphism, and these are compared by the stalk statement above.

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

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold Module TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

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

omit [ChartedSpace H' S₁] [ChartedSpace H' S₂] in
/-- **The slice isomorphism of sheaves on an open subslice.** Let `ν₁ = ν₂` be normal coordinates
of two slices `S₁ ⊆ S₂` of `T`, and let the inclusion `ι : S₁ → S₂` be a local homeomorphism.
Write `i₁ : S₁ → T` and `i₂ : S₂ → T` for the inclusions and `Hom(Λ, -)` for the twist by
`Λ = k ⊗ o_F`. Two morphisms `ι^* Hom(Λ, i₂^* (orientationSheaf k T I)) ⟶ orientationSheaf k S₁ I'`
agree:

* `ι^*` of `sliceOrientationSheafIso` of `ν₂`, then the comparison
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` along `ι`;
* the twist moved past `ι^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of the
  identification `ι^* i₂^* ≅ i₁^*` (`TopCat.Sheaf.pullbackCompIsoOfEq`), and then
  `sliceOrientationSheafIso` of `ν₁`. -/
theorem pullback_map_sliceOrientationSheafIso_comp_of_subset {ν₁ ν₂ : T → F}
    (h₁ : IsNormalCoordinate I I' ν₁ S₁) (h₂ : IsNormalCoordinate I I' ν₂ S₂) (hν : ν₁ = ν₂)
    (hS : S₁ ⊆ S₂) (hι : IsLocalHomeomorph (ContinuousMap.inclusion hS)) :
    letI := h₁.chartedSpace
    letI := h₂.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hS))).map
        (h₂.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' (ContinuousMap.inclusion hS)
        hι).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        (TopCat.ofHom (ContinuousMap.inclusion hS))).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal S₂))).obj
          (orientationSheaf k T I)) ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (ContinuousMap.inclusion hS))
            (g := TopCat.ofHom (ContinuousMap.subtypeVal S₂))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal S₁)) (by ext; rfl)).hom.app
            (orientationSheaf k T I)) ≫
      (h₁.sliceOrientationSheafIso k).hom := by
  subst hν
  let := h₁.chartedSpace
  let := h₂.chartedSpace
  refine orientationSheaf_hom_ext k S₁ I' fun y ↦ ?_
  obtain ⟨x, hxC⟩ := y
  have hxT : (x : T) ∈ I.interior T := (h₁.mem_interior_iff _).1 hxC
  have hxC' := (hι.mem_modelWithCorners_interior_iff I' I' rfl x).2 hxC
  rw [← cancel_epi (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
    (TopCat.ofHom (ContinuousMap.inclusion hS))
    ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal S₂))).obj
        (orientationSheaf k T I))) x).hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  rw [← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc]
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [stalkFunctor_map_sliceOrientationSheafIso_hom h₁ k ⟨x, hxC⟩]
  -- `erw`: the stalk is taken at `TopCat.ofHom ι x`, which is `ι x` only up to unfolding
  erw [stalkFunctor_map_sliceOrientationSheafIso_hom h₂ k ⟨_, hxC'⟩]
  rw [← LinearMap.comp_apply (f := ModuleCat.Hom.hom _), ← ModuleCat.hom_comp]
  refine Eq.symm (Eq.trans ?_ (Module.Invertible.linearMapEquivOfEquivTensor_comp _ _
    LinearMap.id _ (orientationSheafStalkEquiv_inclusion_apply k h₁ h₂ hS hι x hxT hxC) _))
  congr 1
  refine LinearMap.ext fun m ↦ ?_
  refine (congrArg (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
    (TopCat.ofHom (ContinuousMap.subtypeVal S₁)) (orientationSheaf k T I) x).inv.hom
    (TopCat.Sheaf.stalkCompIso_ihom_pullbackSheafComposeIso_hom_stalkPullbackIso_hom_apply _
      (TopCat.ofHom (ContinuousMap.inclusion hS)) _ x s m)).trans ?_
  have := fun v ↦ ConcreteCategory.congr_hom
    (TopCat.Sheaf.stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_stalkPullbackIso_inv_of_comp_eq
      (TopCat.ofHom (ContinuousMap.inclusion hS)) (TopCat.ofHom (ContinuousMap.subtypeVal S₂))
      (h := TopCat.ofHom (ContinuousMap.subtypeVal S₁)) (by ext; rfl) (orientationSheaf k T I) x)
    ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hS))
      _ x).hom v)
  refine (this _).trans ?_
  simp only [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  -- `rfl`: what is left is the identification `eqToHom` of the stalks of `i₂^*` of the
  -- orientation sheaf at `ι x` and at `x`, one point of `T`, and `LinearMap.id`
  rfl

end IsNormalCoordinate

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {m' n' : ℕ} {S₁ S₂ : Set T} (k : Type w) [CommRing k]

/-- **The slice isomorphism of sheaves on an open subslice, on `HalfSpaceOrSelf` models of equal
dimensions.** The statement of `pullback_map_sliceOrientationSheafIso_comp_of_subset` for slices
`S₁ ⊆ S₂` charted on `HalfSpaceOrSelf m'` and `HalfSpaceOrSelf n'` with `m' = n'` given as an
equation, where the comparison of orientation sheaves along the inclusion `ι : S₁ → S₂` is
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`. Two morphisms
`ι^* Hom(Λ, i₂^* (orientationSheaf k T I)) ⟶ orientationSheaf k S₁ _` agree:

* `ι^*` of `sliceOrientationSheafIso` of `ν₂`, then the comparison
  `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` along `ι`;
* the twist moved past `ι^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of the
  identification `ι^* i₂^* ≅ i₁^*` (`TopCat.Sheaf.pullbackCompIsoOfEq`), and then
  `sliceOrientationSheafIso` of `ν₁`. -/
theorem pullback_map_sliceOrientationSheafIso_comp_ofEq_of_subset (hmn' : m' = n')
    {ν₁ ν₂ : T → F} (h₁ : IsNormalCoordinate I (modelWithCornersHalfSpaceOrSelf.{w} m') ν₁ S₁)
    (h₂ : IsNormalCoordinate I (modelWithCornersHalfSpaceOrSelf.{w} n') ν₂ S₂) (hν : ν₁ = ν₂)
    (hS : S₁ ⊆ S₂) (hι : IsLocalHomeomorph (ContinuousMap.inclusion hS)) :
    letI := h₁.chartedSpace
    letI := h₂.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hS))).map
        (h₂.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hmn' (ContinuousMap.inclusion hS)
        hι).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        (TopCat.ofHom (ContinuousMap.inclusion hS))).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal S₂))).obj
          (orientationSheaf k T I)) ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (ContinuousMap.inclusion hS))
            (g := TopCat.ofHom (ContinuousMap.subtypeVal S₂))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal S₁)) (by ext; rfl)).hom.app
            (orientationSheaf k T I)) ≫
      (h₁.sliceOrientationSheafIso k).hom := by
  subst hmn'
  simp only [orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl]
  exact pullback_map_sliceOrientationSheafIso_comp_of_subset k h₁ h₂ hν hS hι

end IsNormalCoordinate

end SymplecticGeometry

end
