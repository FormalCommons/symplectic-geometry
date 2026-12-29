/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationChart

/-!
# The virtual orientation sheaf pulled back along a map of atlases

Let `𝒜` be an implicit atlas with boundary on `X`, indexed by `A`, and `𝒜'` one on `X'`, indexed
by `A'`, of the same virtual dimension, and `g : X' → X` a map. A
`VirtualOrientationPullbackData 𝒜' 𝒜 k g` is what is needed to compare the virtual orientation
sheaf of `𝒜'` with the pullback along `g` of that of `𝒜`:

* a monotone map `σ` from the finite subsets of `A'` to those of `A`, and group homs
  `π_I : Γ'_I → Γ_(σ I)`;
* maps `j_I : Z'_I → Z_(σ I)` of the regular zero sets, with `j_I ≫ ψ_(σ I) = ψ'_I ≫ g`,
  equivariant along `π_I`, and maps of the slices `W'_IJ → W_(σ I)(σ J)` that commute with the
  inclusions of the slices and with their footprint maps;
* comparisons `R_I : j_I^* (o_(X_(σ I)^reg) ⊗ o_(E_(σ I))^∨) ≅ o_(X'_I^reg) ⊗ o_(E'_I)^∨` of the
  twisted orientation sheaves, equivariant along `π_I`, which carry the slice isomorphism
  `regZeroSetSliceOrientationIso` of `𝒜` at `σ I ⊆ σ J` to that of `𝒜'` at `I ⊆ J`.

From such data, for locally orientable atlases, `VirtualOrientationPullbackData.chartIso` is the
isomorphism of `ψ'_I^* g^* 𝔬_X`, for `𝔬_X = virtualOrientationSheaf 𝒜 k`, with the sheaf of `𝒜'`
at `I`, the composite of

* `ψ'_I^* g^* 𝔬_X ≅ j_I^* ψ_(σ I)^* 𝔬_X`, the library's `TopCat.Sheaf.pullbackCompIsoOfComm`;
* the pullback along `j_I` of the chart isomorphism `virtualOrientationSheafChartIso` of `𝒜` at
  `σ I`;
* `R_I`.

It is equivariant (`isHom_chartIso_hom`) and these isomorphisms form a family compatible with the
slice maps of `𝒜'` (`isCompatibleChartIsoFamily_chartIso`), so the universal property
`virtualOrientationSheafIsoOfChartIso` of the virtual orientation sheaf of `𝒜'` gives an
isomorphism `g^* 𝔬_X ≅ 𝔬_X'` (`VirtualOrientationPullbackData.virtualOrientationSheafIso`).

For two atlases with the same index set, groups, obstruction spaces and representations,
`VirtualOrientationPullbackData.ofIsLocalHomeomorph` builds such data, with the identity of index
sets and groups, from equivariant local homeomorphisms of the regular loci, maps of the regular
zero sets and of the regular zeros of the slices over them, and the compatibility of these maps
with the untwisted slice comparisons `regZeroSetSliceNormalOrientationIso`. Its comparisons of the
twisted sheaves are `regZeroSetTwistedOrientationPullbackIso`, and their compatibility with the
slices is
`pullback_map_regZeroSetTwistedOrientationPullbackIso_inv_comp_regZeroSetSliceOrientationIso`
(`RegZeroSetOrientationPullback.lean`). The two summands of a union of atlases
(`VirtualOrientationUnion.lean`) and a shrinking (`VirtualOrientationShrinking.lean`) are built
this way; the relabelling of an atlas (`VirtualOrientationSubatlas.lean`) is such data too.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.VirtualOrientationPullbackData`: a map of atlases with
  comparisons of the twisted orientation sheaves of their regular zero sets.
* `TauCeti.ImplicitAtlasWithBoundary.VirtualOrientationPullbackData.chartIso`: the isomorphism of
  the pullback of `g^* 𝔬_X` to `Z'_I` with `o_(X'_I^reg) ⊗ o_(E'_I)^∨`, with its equivariance and
  compatibility.
* `TauCeti.ImplicitAtlasWithBoundary.VirtualOrientationPullbackData.virtualOrientationSheafIso`:
  `g^* 𝔬_X ≅ 𝔬_X'`, carrying `chartIso` to the chart isomorphisms of `𝒜'`
  (`pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso`).
* `TauCeti.ImplicitAtlasWithBoundary.VirtualOrientationPullbackData.ofIsLocalHomeomorph`: such
  data along local homeomorphisms of the regular loci, with its chart isomorphisms
  (`ofIsLocalHomeomorph_chartIso`).
* `VirtualOrientationPullbackData.ofIsLocalHomeomorph_virtualOrientationSheafIso_comp`
  and `…_id`: the isomorphisms `virtualOrientationSheafIso` of such data compose along composites
  of maps, and are `TopCat.Sheaf.pullbackIdIso` along maps equal to the identities. Both sides
  carry the chart isomorphisms to the same family, by the laws
  `regZeroSetTwistedOrientationPullbackIso_comp` and `_id`, so they agree by uniqueness
  (`hom_ext_of_pullback_regZeroSetToBase_map`); what is left is a coherence of the
  identifications of iterated pullbacks.
* `TauCeti.ImplicitAtlasWithBoundary.VirtualOrientationPullbackData.virtualOrientationSheafIsoOfId`:
  for such data over the identity of `X`, the isomorphism `𝔬_X ≅ 𝔬_X'` through Tau Ceti's
  `TopCat.Sheaf.pullbackIdIso`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the virtual orientation sheaf and its isomorphisms with
  `o_(X_I^reg) ⊗ o_(E_I)^∨` on the charts) and §5.2.
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A A' : Type w} [DecidableEq A] [DecidableEq A']
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {Γ' : A' → Type*} [∀ α, Group (Γ' α)] [∀ α, Finite (Γ' α)]
  {E' : A' → Type w} [∀ α, NormedAddCommGroup (E' α)] [∀ α, NormedSpace ℝ (E' α)]
  [∀ α, FiniteDimensional ℝ (E' α)] {ρ' : ∀ α, Representation ℝ (Γ' α) (E' α)}
  {T' : Finset A' → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A', ((α : I) → Γ' α) →* (T' I ≃ₜ T' I)}
  {X' : Type w} [TopologicalSpace X'] {bd' : Set X'}
  (𝒜' : ImplicitAtlasWithBoundary Γ' E' ρ' T' act' X' bd' d)
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

/-- **A map of implicit atlases with comparisons of orientations.** For atlases with boundary
`𝒜'` on `X'` and `𝒜` on `X`, over a map `g : X' → X`: a monotone map `index` of finite sets of
indices with group homs `groupHom I : Γ'_I → Γ_(index I)`, equivariant maps `regZeroSetMap I`
of the regular zero sets over `g`, maps `sliceMap` of their slices that commute with the
inclusions and the footprint maps of the slices, and equivariant isomorphisms
`twistedOrientationIso I` from the pullback along `regZeroSetMap I` of the sheaf
`o_(X_(index I)^reg) ⊗ o_(E_(index I))^∨` of `𝒜` to that of `𝒜'` at `I`, which carry the slice
isomorphisms `regZeroSetSliceOrientationIso` of `𝒜` to those of `𝒜'`. -/
structure VirtualOrientationPullbackData (g : TopCat.of X' ⟶ TopCat.of X) where
  /-- The map of finite sets of indices. -/
  index : Finset A' → Finset A
  index_mono ⦃I J : Finset A'⦄ : I ⊆ J → index I ⊆ index J
  /-- The homs of the groups. -/
  groupHom (I : Finset A') : ((α : I) → Γ' α) →* ((α : index I) → Γ α)
  /-- The maps of the regular zero sets. -/
  regZeroSetMap (I : Finset A') : C(𝒜'.regZeroSet I, 𝒜.regZeroSet (index I))
  ofHom_regZeroSetMap_comp_regZeroSetToBase (I : Finset A') :
    ofHom (regZeroSetMap I) ≫ 𝒜.regZeroSetToBase (index I) = 𝒜'.regZeroSetToBase I ≫ g
  regZeroSetMap_restrictAction (I : Finset A') (γ : (α : I) → Γ' α)
    (x : TopCat.of (𝒜'.regZeroSet I)) :
    regZeroSetMap I
        (restrictAction (Y := TopCat.of (𝒜'.regLocus I)) (𝒜'.regLocusAct I) (𝒜'.regZeroSet I)
          (𝒜'.mapsTo_regLocusAct_regZeroSet I) γ x) =
      restrictAction (Y := TopCat.of (𝒜.regLocus (index I))) (𝒜.regLocusAct (index I))
        (𝒜.regZeroSet (index I)) (𝒜.mapsTo_regLocusAct_regZeroSet (index I)) (groupHom I γ)
        (regZeroSetMap I x)
  /-- The maps of the slices of the regular zero sets. -/
  sliceMap ⦃I J : Finset A'⦄ (h : I ⊆ J) :
    C(𝒜'.regZeroSetSlice h, 𝒜.regZeroSetSlice (index_mono h))
  ofHom_subtypeVal_comp_regZeroSetMap ⦃I J : Finset A'⦄ (h : I ⊆ J) :
    ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSetSlice h)) ≫ ofHom (regZeroSetMap J) =
      ofHom (sliceMap h) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (index_mono h)))
  ofHom_sliceMap_comp_regZeroSetSliceFootprint ⦃I J : Finset A'⦄ (h : I ⊆ J) :
    ofHom (sliceMap h) ≫ ofHom (𝒜.regZeroSetSliceFootprint (index_mono h)) =
      ofHom (𝒜'.regZeroSetSliceFootprint h) ≫ ofHom (regZeroSetMap I)
  /-- The comparisons of the twisted orientation sheaves of the regular zero sets. -/
  twistedOrientationIso (I : Finset A') :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (regZeroSetMap I))).obj
        (𝒜.regZeroSetTwistedOrientationSheaf k (index I)) ≅
      𝒜'.regZeroSetTwistedOrientationSheaf k I
  isHom_twistedOrientationIso_hom (I : Finset A') :
    EquivariantStructure.IsHom
      (((𝒜.regZeroSetOrientationEquivariantStructure k (index I)).comap (groupHom I)).pullback
        (ofHom (regZeroSetMap I)) (regZeroSetMap_restrictAction I))
      (𝒜'.regZeroSetOrientationEquivariantStructure k I) (twistedOrientationIso I).hom
  pullback_map_twistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso
      ⦃I J : Finset A'⦄ (h : I ⊆ J) :
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSetSlice h)))).map
        (twistedOrientationIso J).inv ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (ofHom_subtypeVal_comp_regZeroSetMap h).symm).inv.app
        (𝒜.regZeroSetTwistedOrientationSheaf k (index J)) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (sliceMap h))).map
        (𝒜.regZeroSetSliceOrientationIso k (index_mono h)).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (ofHom_sliceMap_comp_regZeroSetSliceFootprint h)).hom.app
        (𝒜.regZeroSetTwistedOrientationSheaf k (index I)) =
    (𝒜'.regZeroSetSliceOrientationIso k h).hom ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜'.regZeroSetSliceFootprint h))).map
        (twistedOrientationIso I).inv

namespace VirtualOrientationPullbackData

variable {𝒜' 𝒜 k} {g : TopCat.of X' ⟶ TopCat.of X}
  (φ : VirtualOrientationPullbackData 𝒜' 𝒜 k g)

/-- **The pullback of the virtual orientation sheaf on the charts.** For a map of atlases `φ`
from `𝒜'` to a locally orientable atlas `𝒜` and a finite `I ⊆ A'`, the pullback along
`ψ'_I : Z'_I → X'` of the pullback along `g` of `virtualOrientationSheaf 𝒜 k` is
isomorphic to the sheaf `o_(X'_I^reg) ⊗ o_(E'_I)^∨` of `𝒜'` on `Z'_I`: through
`ψ'_I ≫ g = j_I ≫ ψ_(σ I)`, for `j_I = φ.regZeroSetMap I`, it is the pullback along `j_I` of the
chart isomorphism `virtualOrientationSheafChartIso` of `𝒜` at `σ I = φ.index I`, followed by
`φ.twistedOrientationIso I`. -/
def chartIso (h : 𝒜.IsLocallyOrientable) (I : Finset A') :
    (Sheaf.pullback _ (𝒜'.regZeroSetToBase I)).obj
        ((Sheaf.pullback _ g).obj (𝒜.virtualOrientationSheaf k)) ≅
      𝒜'.regZeroSetTwistedOrientationSheaf k I :=
  (Sheaf.pullbackCompIsoOfComm _ (φ.ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
      (𝒜.virtualOrientationSheaf k) ≪≫
    (Sheaf.pullback _ (ofHom (φ.regZeroSetMap I))).mapIso
      (𝒜.virtualOrientationSheafChartIso k h (φ.index I)) ≪≫
    φ.twistedOrientationIso I

theorem chartIso_def (h : 𝒜.IsLocallyOrientable) (I : Finset A') :
    φ.chartIso h I =
      (Sheaf.pullbackCompIsoOfComm _ (φ.ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
          (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (φ.regZeroSetMap I))).mapIso
          (𝒜.virtualOrientationSheafChartIso k h (φ.index I)) ≪≫
        φ.twistedOrientationIso I :=
  (rfl)

/-- **The pulled back chart isomorphisms are equivariant.** The forward map of `φ.chartIso`
commutes with the action of `Γ'_I`, for the structure
`SymplecticGeometry.EquivariantStructure.pullbackTrivial` on the pullback of the sheaf on `X'`
and `regZeroSetOrientationEquivariantStructure` of `𝒜'` at `I`. -/
theorem isHom_chartIso_hom (h : 𝒜.IsLocallyOrientable) (I : Finset A') :
    EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial
        ((Sheaf.pullback _ g).obj (𝒜.virtualOrientationSheaf k)) _
        (𝒜'.regZeroSetToBase_restrictAction I))
      (𝒜'.regZeroSetOrientationEquivariantStructure k I) (φ.chartIso h I).hom := by
  rw [chartIso_def, Iso.trans_hom, Iso.trans_hom]
  -- the identification of the two pullbacks of `𝔬_X`, for its trivial structure; the structure
  -- pulled back along `g` is the trivial one by `pullback_trivial`
  have h₁ := EquivariantStructure.IsHom.pullbackCompIsoOfComm_inv_app
    (e'' := EquivariantStructure.trivial
      (1 : ((α : φ.index I) → Γ α) →* (TopCat.of X ≃ₜ TopCat.of X))
      (𝒜.virtualOrientationSheaf k) fun _ ↦ rfl)
    (πf := φ.groupHom I) (πg := MonoidHom.id _) (πf' := MonoidHom.id _)
    (πg' := φ.groupHom I)
    (ρ' := (1 : ((α : I) → Γ' α) →* (TopCat.of X' ≃ₜ TopCat.of X')))
    (φ.regZeroSetMap_restrictAction I)
    (fun γ y ↦ 𝒜.regZeroSetToBase_restrictAction (φ.index I) γ y)
    (fun γ y ↦ 𝒜'.regZeroSetToBase_restrictAction I γ y) (fun _ _ ↦ by simp)
    (φ.ofHom_regZeroSetMap_comp_regZeroSetToBase I) rfl
  have h₂ := ((𝒜.virtualOrientationSheafChartIso_equivariant k h (φ.index I)).comap
    (φ.groupHom I)).pullback (ofHom (φ.regZeroSetMap I)) (φ.regZeroSetMap_restrictAction I)
  have h₃ := φ.isHom_twistedOrientationIso_hom I
  simp only [EquivariantStructure.comap_id] at h₁
  rw [EquivariantStructure.comap_trivial] at h₁
  rw [EquivariantStructure.pullback_trivial g _ (σ := 1) (ρ := _)
    (fun _ ↦ rfl) (fun _ ↦ rfl)] at h₁
  exact h₁.comp (h₂.comp h₃)

/-- **The pulled back chart isomorphisms are compatible with the slice maps.** For `I ⊆ J`, the
isomorphisms `φ.chartIso` at `I` and `J` are related by `regZeroSetSliceOrientationIso` of `𝒜'`,
as `IsCompatibleChartIsoFamily` asks. -/
theorem isCompatibleChartIsoFamily_chartIso (h : 𝒜.IsLocallyOrientable) :
    𝒜'.IsCompatibleChartIsoFamily k (φ.chartIso h) := by
  refine (𝒜'.isCompatibleChartIsoFamily_def k _).2 fun I J hIJ ↦ Iso.ext ?_
  -- the slice isomorphisms of the two atlases, through the comparisons `R_I` and `R_J`
  have hT := φ.pullback_map_twistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso hIJ
  -- the compatibility of the chart isomorphisms of `𝒜` at `σ I ⊆ σ J`
  have hC := congrArg Iso.hom (𝒜.virtualOrientationSheafChartIso_footprint k h (φ.index_mono hIJ))
  simp only [Iso.trans_hom, Functor.mapIso_hom] at hC
  -- write the slice isomorphism of `𝒜'` through `hT`, after composing with `R_I⁻¹`
  rw [← cancel_mono ((Sheaf.pullback _ (ofHom (𝒜'.regZeroSetSliceFootprint hIJ))).map
    (φ.twistedOrientationIso I).inv), Iso.trans_hom, Category.assoc, ← hT]
  simp only [Iso.trans_hom, Functor.mapIso_hom, chartIso_def, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_map_assoc, Iso.hom_inv_id_map, Category.comp_id]
  -- move the chart isomorphisms of `𝒜` past the identifications of iterated pullbacks, and
  -- replace them at `σ J` by those at `σ I` through `hC`
  have hn₁ := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
    (φ.ofHom_subtypeVal_comp_regZeroSetMap hIJ).symm).inv.naturality
    (𝒜.virtualOrientationSheafChartIso k h (φ.index J)).hom
  have hn₂ := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
    (φ.ofHom_sliceMap_comp_regZeroSetSliceFootprint hIJ)).hom.naturality
    (𝒜.virtualOrientationSheafChartIso k h (φ.index I)).hom
  simp only [Functor.comp_map] at hn₁ hn₂
  rw [reassoc_of% hn₁, ← Functor.map_comp_assoc, hC, Functor.map_comp_assoc, hn₂]
  simp only [← Category.assoc]
  congr 1
  -- what is left is a coherence of the identifications of iterated pullbacks of `𝔬_X`, checked
  -- after the identification with the pullback along `W'_IJ → Z'_I → Z_(σ I) → X`
  rw [← cancel_mono ((Sheaf.pullbackCompCompIsoOfEq _
    (f := ofHom (𝒜'.regZeroSetSliceFootprint hIJ)) (g := ofHom (φ.regZeroSetMap I))
    (h := 𝒜.regZeroSetToBase (φ.index I)) rfl).hom.app (𝒜.virtualOrientationSheaf k))]
  simp

/-- **The virtual orientation sheaf pulled back along a map of atlases.** For a map of atlases
`φ` from a locally orientable atlas `𝒜'` to a locally orientable atlas `𝒜`, the pullback along
`g : X' → X` of the virtual orientation sheaf of `𝒜` is isomorphic to the virtual
orientation sheaf of `𝒜'`: the isomorphism `virtualOrientationSheafIsoOfChartIso` of `𝒜'` for
the equivariant and compatible family `φ.chartIso`. -/
def virtualOrientationSheafIso (h : 𝒜.IsLocallyOrientable) (h' : 𝒜'.IsLocallyOrientable) :
    (Sheaf.pullback _ g).obj (𝒜.virtualOrientationSheaf k) ≅
      𝒜'.virtualOrientationSheaf k :=
  𝒜'.virtualOrientationSheafIsoOfChartIso k h' (φ.chartIso h) (φ.isHom_chartIso_hom h)
    (φ.isCompatibleChartIsoFamily_chartIso h)

theorem virtualOrientationSheafIso_def (h : 𝒜.IsLocallyOrientable)
    (h' : 𝒜'.IsLocallyOrientable) :
    φ.virtualOrientationSheafIso h h' =
      𝒜'.virtualOrientationSheafIsoOfChartIso k h' (φ.chartIso h) (φ.isHom_chartIso_hom h)
        (φ.isCompatibleChartIsoFamily_chartIso h) :=
  (rfl)

/-- **The pulled back virtual orientation sheaf, on the charts.** The pullback of
`φ.virtualOrientationSheafIso` along `ψ'_I : Z'_I → X'`, followed by the chart isomorphism
`virtualOrientationSheafChartIso` of `𝒜'`, is `φ.chartIso`. By
`existsUnique_virtualOrientationSheafIso`, no other isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) (h' : 𝒜'.IsLocallyOrientable) (I : Finset A') :
    (Sheaf.pullback _ (𝒜'.regZeroSetToBase I)).mapIso (φ.virtualOrientationSheafIso h h') ≪≫
      𝒜'.virtualOrientationSheafChartIso k h' I =
    φ.chartIso h I := by
  rw [virtualOrientationSheafIso_def]
  exact
    pullback_mapIso_virtualOrientationSheafIsoOfChartIso_trans_virtualOrientationSheafChartIso
      _ k h' _ _ _ I

/-! ### Maps of atlases along local homeomorphisms of the regular loci -/

section OfIsLocalHomeomorph

variable {T₀ : Finset A → Type w} [∀ I, TopologicalSpace (T₀ I)] [∀ I, T2Space (T₀ I)]
  {act₀ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₀ I ≃ₜ T₀ I)} {X₀ : Type w} [TopologicalSpace X₀]
  {bd₀ : Set X₀} {𝒜₀ : ImplicitAtlasWithBoundary Γ E ρ T₀ act₀ X₀ bd₀ d}
  {g : TopCat.of X₀ ⟶ TopCat.of X} (φ : ∀ I, C(𝒜₀.regLocus I, 𝒜.regLocus I))
  (ψ : ∀ I, C(𝒜₀.regZeroSet I, 𝒜.regZeroSet I))
  (s : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J), C(𝒜₀.regZeroSetSlice h, 𝒜.regZeroSetSlice h))

/-- **A map of atlases from local homeomorphisms of the regular loci.** Let `𝒜₀` on `X₀` and `𝒜`
on `X` be atlases with boundary with the same index set, groups, obstruction spaces and
representations, and `g : X₀ → X` a map. Suppose given, for every finite `I`,

* a local homeomorphism `φ I : X₀_I^reg → X_I^reg` that commutes with the actions of `Γ_I`;
* a map `ψ I : Z₀_I → Z_I` of the regular zero sets over `φ I` (`hψ`), which lies over `g` for the
  maps `regZeroSetToBase` to the bases (`hψg`);

and for every `I ⊆ J` a map `s h` of the regular zeros of the slices that commutes with their
inclusions in the regular zero sets at `J` (`hw`) and with their footprint maps (`hfp`), such that
the slice comparisons `regZeroSetSliceNormalOrientationIso` of the two atlases correspond under
`s h` and the comparisons `regZeroSetOrientationPullbackIso` along `ψ I` and `ψ J` (`hΦ`). Then
these maps, with the identity of index sets and groups and the comparisons
`regZeroSetTwistedOrientationPullbackIso` along `ψ I` of the twisted orientation sheaves, are a
map of atlases from `𝒜₀` to `𝒜` over `g`. The models of the regular loci have the same dimension,
by `regLocusDim_eq_regLocusDim`. -/
@[expose, simps index groupHom regZeroSetMap sliceMap twistedOrientationIso]
def ofIsLocalHomeomorph (hφ : ∀ I, IsLocalHomeomorph (φ I))
    (hφact : ∀ I γ x, φ I (𝒜₀.regLocusAct I γ x) = 𝒜.regLocusAct I γ (φ I x))
    (hψ : ∀ I, ofHom (ContinuousMap.subtypeVal (𝒜₀.regZeroSet I)) ≫ ofHom (φ I) =
      ofHom (ψ I) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
    (hψg : ∀ I, ofHom (ψ I) ≫ 𝒜.regZeroSetToBase I = 𝒜₀.regZeroSetToBase I ≫ g)
    (hw : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J),
      ofHom (s h) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) =
        ofHom (ContinuousMap.subtypeVal (𝒜₀.regZeroSetSlice h)) ≫ ofHom (ψ J))
    (hfp : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J),
      ofHom (s h) ≫ ofHom (𝒜.regZeroSetSliceFootprint h) =
        ofHom (𝒜₀.regZeroSetSliceFootprint h) ≫ ofHom (ψ I))
    (hΦ : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J),
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (s h))).map
          (𝒜.regZeroSetSliceNormalOrientationIso k h).hom ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) (hfp h)).hom.app
          (𝒜.regZeroSetOrientationSheaf k I) ≫
        (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₀.regZeroSetSliceFootprint h))).map
          (𝒜₀.regZeroSetOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜₀ I) (hψ I)
            (hφ I)).hom =
      (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (ofHom (s h))).hom.app
          ((Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
            (𝒜.regZeroSetOrientationSheaf k J)) ≫
        (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) (hw h)).hom.app
              (𝒜.regZeroSetOrientationSheaf k J) ≫
            (Sheaf.pullback (ModuleCat.{w} k)
              (ofHom (ContinuousMap.subtypeVal (𝒜₀.regZeroSetSlice h)))).map
              (𝒜₀.regZeroSetOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜₀ J)
                (hψ J) (hφ J)).hom) ≫
        (𝒜₀.regZeroSetSliceNormalOrientationIso k h).hom) :
    VirtualOrientationPullbackData 𝒜₀ 𝒜 k g where
  index I := I
  index_mono _ _ h := h
  groupHom _ := MonoidHom.id _
  regZeroSetMap := ψ
  ofHom_regZeroSetMap_comp_regZeroSetToBase := hψg
  regZeroSetMap_restrictAction I :=
    restrictAction_comp_apply_of_comm (π := MonoidHom.id _) (hφact I)
      (𝒜₀.mapsTo_regLocusAct_regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I) (hψ I)
  sliceMap := s
  ofHom_subtypeVal_comp_regZeroSetMap _ _ h := (hw h).symm
  ofHom_sliceMap_comp_regZeroSetSliceFootprint := hfp
  twistedOrientationIso I :=
    𝒜₀.regZeroSetTwistedOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜₀ I) (hψ I)
      (hφ I)
  isHom_twistedOrientationIso_hom I := by
    rw [EquivariantStructure.comap_id]
    exact 𝒜₀.isHom_regZeroSetTwistedOrientationPullbackIso_hom 𝒜 k _ _ _ (hφact I)
  pullback_map_twistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso _ _ h :=
    𝒜₀.pullback_map_regZeroSetTwistedOrientationPullbackIso_inv_comp_regZeroSetSliceOrientationIso
      𝒜 k h _ _ (hφ _) (hφ _) (hψ _) (hψ _) (hw h) (hfp h) (hΦ h)

/-- **The pulled back chart isomorphisms of a map of atlases along local homeomorphisms.** The
isomorphism `chartIso` of `ofIsLocalHomeomorph` at `I` is the pullback along `ψ I` of the chart
isomorphism of `𝒜` at `I`, followed by `regZeroSetTwistedOrientationPullbackIso` along `ψ I`. -/
theorem ofIsLocalHomeomorph_chartIso (hφ : ∀ I, IsLocalHomeomorph (φ I))
    (hφact : ∀ I γ x, φ I (𝒜₀.regLocusAct I γ x) = 𝒜.regLocusAct I γ (φ I x))
    (hψ : ∀ I, ofHom (ContinuousMap.subtypeVal (𝒜₀.regZeroSet I)) ≫ ofHom (φ I) =
      ofHom (ψ I) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
    (hψg : ∀ I, ofHom (ψ I) ≫ 𝒜.regZeroSetToBase I = 𝒜₀.regZeroSetToBase I ≫ g) (hw hfp hΦ)
    (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    (ofIsLocalHomeomorph (k := k) φ ψ s hφ hφact hψ hψg hw hfp hΦ).chartIso h I =
      (Sheaf.pullbackCompIsoOfComm _ (hψg I)).symm.app (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (ψ I))).mapIso (𝒜.virtualOrientationSheafChartIso k h I) ≪≫
        𝒜₀.regZeroSetTwistedOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜₀ I)
          (hψ I) (hφ I) :=
  -- the fields of `ofIsLocalHomeomorph`
  chartIso_def _ h I

end OfIsLocalHomeomorph

/-! ### Maps of atlases over the identity -/

section OverId

variable {bd₀ : Set X} {𝒜₀ : ImplicitAtlasWithBoundary Γ' E' ρ' T' act' X bd₀ d}
  (ψ : VirtualOrientationPullbackData 𝒜₀ 𝒜 k (𝟙 (TopCat.of X)))

/-- **The virtual orientation sheaf along a map of atlases over the identity.** For a map of
atlases `ψ` over the identity of `X`, from a locally orientable atlas `𝒜₀` on `X` to a locally
orientable atlas `𝒜` on `X`, the virtual orientation sheaves of `𝒜` and `𝒜₀` are isomorphic: the
identification `TopCat.Sheaf.pullbackIdIso` of `𝔬_X` with its pullback along the identity,
followed by `ψ.virtualOrientationSheafIso`. -/
def virtualOrientationSheafIsoOfId (h : 𝒜.IsLocallyOrientable) (h₀ : 𝒜₀.IsLocallyOrientable) :
    𝒜.virtualOrientationSheaf k ≅ 𝒜₀.virtualOrientationSheaf k :=
  ((Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k)).symm ≪≫
    ψ.virtualOrientationSheafIso h h₀

theorem virtualOrientationSheafIsoOfId_def (h : 𝒜.IsLocallyOrientable)
    (h₀ : 𝒜₀.IsLocallyOrientable) :
    ψ.virtualOrientationSheafIsoOfId h h₀ =
      ((Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k)).symm ≪≫
        ψ.virtualOrientationSheafIso h h₀ :=
  (rfl)

/-- **The virtual orientation sheaf along a map of atlases over the identity, on the charts.**
The pullback of `ψ.virtualOrientationSheafIsoOfId` along `ψ₀_I : Z₀_I → X`, followed by the chart
isomorphism `virtualOrientationSheafChartIso` of `𝒜₀`, is the pullback along `ψ₀_I` of the
identification of `𝔬_X` with its pullback along the identity, followed by `ψ.chartIso`. By
`existsUnique_virtualOrientationSheafIso`, no other isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafIsoOfId_trans_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) (h₀ : 𝒜₀.IsLocallyOrientable) (I : Finset A') :
    (Sheaf.pullback _ (𝒜₀.regZeroSetToBase I)).mapIso (ψ.virtualOrientationSheafIsoOfId h h₀) ≪≫
      𝒜₀.virtualOrientationSheafChartIso k h₀ I =
    (Sheaf.pullback _ (𝒜₀.regZeroSetToBase I)).mapIso
        ((Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k)).symm ≪≫
      ψ.chartIso h I := by
  rw [virtualOrientationSheafIsoOfId_def, Functor.mapIso_trans, Iso.trans_assoc,
    pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso]

end OverId

/-! ### Identity and composition laws along local homeomorphisms -/

section Functoriality

variable {T₀ T₁ : Finset A → Type w} [∀ I, TopologicalSpace (T₀ I)] [∀ I, T2Space (T₀ I)]
  [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₀ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₀ I ≃ₜ T₀ I)}
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)} {X₀ X₁ : Type w}
  [TopologicalSpace X₀] [TopologicalSpace X₁] {bd₀ : Set X₀} {bd₁ : Set X₁}
  {𝒜₀ : ImplicitAtlasWithBoundary Γ E ρ T₀ act₀ X₀ bd₀ d}
  {𝒜₁ : ImplicitAtlasWithBoundary Γ E ρ T₁ act₁ X₁ bd₁ d}

/-- **Composition law of the virtual orientation sheaf along maps of atlases.** Let atlases
`𝒜₀` on `X₀`, `𝒜₁` on `X₁` and `𝒜` on `X` have the same index set, groups, obstruction spaces and
representations, and take three maps of atlases built by `ofIsLocalHomeomorph`: from `𝒜₀` to `𝒜₁`
over `g₀`, from `φ₀`, `ψ₀`, `s₀`; from `𝒜₁` to `𝒜` over `g₁`, from `φ₁`, `ψ₁`, `s₁`; and from `𝒜₀`
to `𝒜` over `g`, from `χ`, `ψχ`, `sχ`. If `g₀ ≫ g₁ = g` (`e`), `φ₁ I ∘ φ₀ I = χ I` (`eφ`) and
`ψ₁ I ∘ ψ₀ I = ψχ I` (`eψ`) for every `I`, then the isomorphism `virtualOrientationSheafIso` of
the third map is the identification `g^* ≅ g₀^* g₁^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`,
followed by `g₀^*` of the isomorphism of the second map and by the isomorphism of the first.
The composites are taken with equations, so that the law applies to maps that are composites
only up to a proof, such as the actions of `z`, `w` and `z * w`. -/
theorem ofIsLocalHomeomorph_virtualOrientationSheafIso_comp
    {g₀ : TopCat.of X₀ ⟶ TopCat.of X₁} {g₁ : TopCat.of X₁ ⟶ TopCat.of X}
    {g : TopCat.of X₀ ⟶ TopCat.of X}
    {φ₀ : ∀ I, C(𝒜₀.regLocus I, 𝒜₁.regLocus I)} {ψ₀ : ∀ I, C(𝒜₀.regZeroSet I, 𝒜₁.regZeroSet I)}
    {s₀ : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J), C(𝒜₀.regZeroSetSlice h, 𝒜₁.regZeroSetSlice h)}
    {φ₁ : ∀ I, C(𝒜₁.regLocus I, 𝒜.regLocus I)} {ψ₁ : ∀ I, C(𝒜₁.regZeroSet I, 𝒜.regZeroSet I)}
    {s₁ : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J), C(𝒜₁.regZeroSetSlice h, 𝒜.regZeroSetSlice h)}
    {χ : ∀ I, C(𝒜₀.regLocus I, 𝒜.regLocus I)} {ψχ : ∀ I, C(𝒜₀.regZeroSet I, 𝒜.regZeroSet I)}
    {sχ : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J), C(𝒜₀.regZeroSetSlice h, 𝒜.regZeroSetSlice h)}
    (hφ₀ hφact₀ hψ₀ hψg₀ hw₀ hfp₀ hΦ₀) (hφ₁ hφact₁ hψ₁ hψg₁ hw₁ hfp₁ hΦ₁)
    (hχ hχact hψχ hψgχ hwχ hfpχ hΦχ) (e : g₀ ≫ g₁ = g) (eφ : ∀ I, (φ₁ I).comp (φ₀ I) = χ I)
    (eψ : ∀ I, (ψ₁ I).comp (ψ₀ I) = ψχ I) (h : 𝒜.IsLocallyOrientable)
    (h₁ : 𝒜₁.IsLocallyOrientable) (h₀ : 𝒜₀.IsLocallyOrientable) :
    (ofIsLocalHomeomorph (k := k) χ ψχ sχ hχ hχact hψχ hψgχ hwχ hfpχ
        hΦχ).virtualOrientationSheafIso h h₀ =
      (Sheaf.pullbackCompIsoOfEq _ e).symm.app (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ g₀).mapIso ((ofIsLocalHomeomorph (k := k) φ₁ ψ₁ s₁ hφ₁ hφact₁ hψ₁ hψg₁
          hw₁ hfp₁ hΦ₁).virtualOrientationSheafIso h h₁) ≪≫
        (ofIsLocalHomeomorph (k := k) φ₀ ψ₀ s₀ hφ₀ hφact₀ hψ₀ hψg₀ hw₀ hfp₀
          hΦ₀).virtualOrientationSheafIso h₁ h₀ := by
  ext : 1
  refine 𝒜₀.hom_ext_of_pullback_regZeroSetToBase_map k fun I ↦ ?_
  rw [← cancel_mono (𝒜₀.virtualOrientationSheafChartIso k h₀ I).hom]
  have hχI := congrArg Iso.hom
    (pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso
      (ofIsLocalHomeomorph (k := k) χ ψχ sχ hχ hχact hψχ hψgχ hwχ hfpχ hΦχ) h h₀ I)
  have h₀I := congrArg Iso.hom
    (pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso
      (ofIsLocalHomeomorph (k := k) φ₀ ψ₀ s₀ hφ₀ hφact₀ hψ₀ hψg₀ hw₀ hfp₀ hΦ₀) h₁ h₀ I)
  have h₁I := congrArg Iso.hom
    (pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso
      (ofIsLocalHomeomorph (k := k) φ₁ ψ₁ s₁ hφ₁ hφact₁ hψ₁ hψg₁ hw₁ hfp₁ hΦ₁) h h₁ I)
  rw [ofIsLocalHomeomorph_chartIso,
    𝒜₀.regZeroSetTwistedOrientationPullbackIso_comp 𝒜₁ 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜₁ I)
      (hψ₁ I) (𝒜₁.regLocusDim_eq_regLocusDim 𝒜₀ I) (𝒜.regLocusDim_eq_regLocusDim 𝒜₀ I) (hψ₀ I)
      (hψχ I) (hφ₀ I) (hφ₁ I) (hχ I) (eφ I) (eψ I)] at hχI
  rw [ofIsLocalHomeomorph_chartIso] at h₀I h₁I
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom] at hχI h₀I h₁I ⊢
  -- write both sides through the chart isomorphisms of `𝒜`, moving `g₀^*` of the isomorphism of
  -- the second map past the identification of the pullbacks to `Z₀_I`
  rw [hχI, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h₀I]
  have hn := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) (hψg₀ I)).inv.naturality
    ((ofIsLocalHomeomorph (k := k) φ₁ ψ₁ s₁ hφ₁ hφact₁ hψ₁ hψg₁ hw₁ hfp₁
      hΦ₁).virtualOrientationSheafIso h h₁).hom
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, ← Functor.map_comp_assoc, h₁I]
  simp only [Functor.map_comp, Category.assoc]
  rw [Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc]
  simp only [← Category.assoc]
  congr 3
  -- what is left is a coherence of the identifications of iterated pullbacks of `𝔬_X`, checked
  -- after the identification with the pullback along `Z₀_I → Z₁_I → Z_I → X`
  subst e
  rw [← cancel_mono ((Sheaf.pullbackCompCompIsoOfEq _ (f := ofHom (ψ₀ I)) (g := ofHom (ψ₁ I))
    (h := 𝒜.regZeroSetToBase I) rfl).hom.app (𝒜.virtualOrientationSheaf k))]
  simp only [Functor.comp_obj, Sheaf.pullbackCompIsoOfComm_inv_app, Category.assoc,
    Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app, Functor.map_comp,
    Sheaf.pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app,
    Sheaf.pullbackCompIsoOfEq_hom_app_comp_hom_app]
  -- the identifications through `ψχ_I^* ψ_I^*` and through `ψ₀_I^* ψ₁_I^* ψ_I^*` agree
  rw [Sheaf.pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq (hψgχ I) _ rfl ((hψgχ I).symm.trans _),
    Iso.hom_inv_id_app_assoc]
  rw [← eψ I, TopCat.ofHom_comp, Category.assoc]

/-- **Identity law of the virtual orientation sheaf along maps of atlases.** Let a map of atlases
from `𝒜` to itself be built by `ofIsLocalHomeomorph` over a map `g : X → X` equal to the
identity (`eg`), from maps of the regular loci and of the regular zero sets equal to the
identities (`eφ`, `eψ`). Then its isomorphism `virtualOrientationSheafIso` is the identification
of the pullbacks along `g` and along `𝟙 X`, followed by the isomorphism `(𝟙 X)^* 𝔬_X ≅ 𝔬_X` of
`TopCat.Sheaf.pullbackIdIso`. The maps are taken with equations, not as identities, so that the
law applies to maps that are the identity only up to a proof, such as the action of `1`. -/
theorem ofIsLocalHomeomorph_virtualOrientationSheafIso_id {g : TopCat.of X ⟶ TopCat.of X}
    {φ : ∀ I, C(𝒜.regLocus I, 𝒜.regLocus I)} {ψ : ∀ I, C(𝒜.regZeroSet I, 𝒜.regZeroSet I)}
    {s : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J), C(𝒜.regZeroSetSlice h, 𝒜.regZeroSetSlice h)}
    (hφ hφact hψ hψg hw hfp hΦ) (eg : g = 𝟙 _) (eφ : ∀ I, φ I = ContinuousMap.id _)
    (eψ : ∀ I, ψ I = ContinuousMap.id _) (h : 𝒜.IsLocallyOrientable) :
    (ofIsLocalHomeomorph (k := k) (g := g) φ ψ s hφ hφact hψ hψg hw hfp
        hΦ).virtualOrientationSheafIso h h =
      eqToIso (by rw [eg]) ≪≫
        (Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k) := by
  subst eg
  obtain rfl : φ = fun I ↦ ContinuousMap.id _ := funext eφ
  obtain rfl : ψ = fun I ↦ ContinuousMap.id _ := funext eψ
  ext : 1
  refine 𝒜.hom_ext_of_pullback_regZeroSetToBase_map k fun I ↦ ?_
  rw [← cancel_mono (𝒜.virtualOrientationSheafChartIso k h I).hom]
  have hI := congrArg Iso.hom
    (pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso
      (ofIsLocalHomeomorph (k := k) _ _ s hφ hφact hψ hψg hw hfp hΦ) h h I)
  rw [ofIsLocalHomeomorph_chartIso, regZeroSetTwistedOrientationPullbackIso_id] at hI
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom] at hI ⊢
  rw [hI, eqToIso_refl, Iso.refl_hom, Category.id_comp]
  -- the naturality of `TopCat.Sheaf.pullbackIdIso`, with `ofHom (ContinuousMap.id _)` for `𝟙 _`
  have hn : (Sheaf.pullback _ (ofHom (ContinuousMap.id (𝒜.regZeroSet I)))).map
        (𝒜.virtualOrientationSheafChartIso k h I).hom ≫
      (Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of (𝒜.regZeroSet I))).hom.app
        (𝒜.regZeroSetTwistedOrientationSheaf k I) =
      (Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of (𝒜.regZeroSet I))).hom.app _ ≫
        (𝒜.virtualOrientationSheafChartIso k h I).hom := by
    simpa only [TopCat.ofHom_id, Functor.id_map] using
      (Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of (𝒜.regZeroSet I))).hom.naturality
        (𝒜.virtualOrientationSheafChartIso k h I).hom
  rw [hn, ← Category.assoc]
  congr 1
  -- what is left is the unit coherence of the identifications of iterated pullbacks of `𝔬_X`
  rw [Sheaf.pullbackCompIsoOfComm_inv_app, Category.assoc,
    ← Sheaf.pullbackCompIsoOfEq_hom_app_id_comp (Category.id_comp _),
    Sheaf.pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq (hψg I) (Category.id_comp _) rfl
      (Category.comp_id _), Iso.hom_inv_id_app_assoc,
    Sheaf.pullbackCompIsoOfEq_hom_app_comp_id]

end Functoriality

end VirtualOrientationPullbackData

end TauCeti.ImplicitAtlasWithBoundary

end
