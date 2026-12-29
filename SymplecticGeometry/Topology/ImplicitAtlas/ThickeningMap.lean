/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.Shrinking
import SymplecticGeometry.Topology.IsLocalHomeomorph
import SymplecticGeometry.Topology.Maps.Embedding

/-!
# Maps of thickenings of implicit atlases over a map of base spaces

Let `𝒜'` and `𝒜` be implicit atlases on spaces `X'` and `X`, with the same index set `A`,
isotropy groups `Γ_α` and obstruction representations `E_α`, and thickenings `X'_I` and `X_I`, and
let `g : X' → X` be continuous. A map of thickenings of `𝒜'` to `𝒜` over `g`,
`TauCeti.ImplicitAtlas.Core.ThickeningMap g 𝒜' 𝒜`, is a family of continuous maps
`f_I : X'_I → X_I`, equivariant for `Γ_I`, over `g` at `I = ∅`, with `s_α ∘ f_I = s'_α`,
`f_I(X'^reg_I) ⊆ X_I^reg` and `f_I ∘ ψ'_IJ = ψ_IJ ∘ f_J` on the zero sets. A shrinking
(`TauCeti.ImplicitAtlas.Core.Shrinking`) is such a map over the identity of `X` whose maps are
open embeddings (`TauCeti.ImplicitAtlas.Core.Shrinking.toThickeningMap`). The structure has no
map of index sets: the maps of thickenings are indexed by the same `I`, so that no cast along an
equality of index sets enters them.

From such a map the file derives, once, the maps that the chart orientation sheaves of the two
atlases (`SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf`) are compared along:

* `TauCeti.ImplicitAtlas.Core.ThickeningMap.regLocusMap`: the map `X'_I^reg → X_I^reg`, which
  intertwines the actions of `Γ_I` (`regLocusMap_regLocusAct`).
* `TauCeti.ImplicitAtlas.Core.ThickeningMap.regZeroSetMap`: the map `Z'_I → Z_I`, where `Z'_I`
  is the preimage of `Z_I` (`regLocusMap_mem_regZeroSet_iff`). It commutes with the inclusions
  in the regular loci (`ofHom_subtypeVal_comp_regLocusMap`), with the footprint maps over `g`
  (`coe_regZeroSetFootprint_regZeroSetMap`) and with the maps to the bases
  (`ofHom_regZeroSetMap_comp_regZeroSetToBase`), and intertwines the actions of `Γ_I`
  (`regZeroSetMap_restrictAction`).
* For atlases with boundary and `I ⊆ J`, `regLocusSliceMap` and `regZeroSetSliceMap`: the
  restrictions of the maps at `J` to the slices over the regular loci at `I`, with their
  footprint and inclusion squares. The slice of `X'_J^reg` is an open subset of the preimage of
  that of `X_J^reg` (`isOpenEmbedding_inclusion_regLocusSlice`), and the map of the slices is
  that inclusion followed by the restriction of `X'_J^reg → X_J^reg` to the preimage
  (`restrictPreimage_comp_inclusion_regLocusSlice`). Where `X'_I^reg` is the whole preimage of
  `X_I^reg`, the slices at `J` are the preimages of those of `𝒜`
  (`preimage_regLocusMap_regLocusSlice`, `preimage_regZeroSetMap_regZeroSetSlice`).
* When the maps `f_I` are open embeddings, or local homeomorphisms, so are all the derived maps
  (`isOpenEmbedding_regLocusMap`, `isLocalHomeomorph_regLocusMap` and their analogues).

The maps and their proofs follow those first written for shrinkings in
`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking.Basic`, with `g` in place of the
identity of the base and without asking the maps of thickenings to be open embeddings; the
shrinking file now takes them from here.
The structure is modelled on `TauCeti.ImplicitAtlas.Core.Shrinking`, and through it on Tau Ceti's
`TauCeti.ImplicitAtlas.Core.Iso`. The proof of
`TauCeti.ImplicitAtlas.Core.ThickeningMap.mapsTo_footprint` adapts that of Tau Ceti's
`TauCeti.ImplicitAtlas.Core.Iso.footprint_subset`, by way of
`TauCeti.ImplicitAtlas.Core.Shrinking.footprint_subset`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 4.1.3 (the sheaves on the regular zero sets)
  and §5.2 (maps of atlases).
-/

public section

open Set Topology CategoryTheory TopCat

universe w

namespace TauCeti.ImplicitAtlas.Core

section

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {X' : Type*} [TopologicalSpace X']
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}

/-- A **map of thickenings** `𝒜' → 𝒜` of implicit atlases on `X'` and `X` over a continuous map
`g : X' → X`, with the same index set, isotropy groups and obstruction spaces: continuous maps
`f_I : X'_I → X_I`, equivariant for `Γ_I`, with `f_∅` over `g`, `s_α ∘ f_I = s'_α`,
`X'^reg_I ⊆ f_I⁻¹(X_I^reg)`, and `f_I ∘ ψ'_IJ = ψ_IJ ∘ f_J` on the zero set `Z'_IJ`, which `f_J`
carries into `Z_IJ`
(`TauCeti.ImplicitAtlas.Core.ThickeningMap.thickeningMap_mem_kuranishiZeroSet_iff`). -/
@[ext]
structure ThickeningMap (g : C(X', X)) (𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X')
    (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) where
  /-- The map `f_I : X'_I → X_I` of the thickenings. -/
  thickeningMap (I : Finset A) : T' I → T I
  continuous_thickeningMap (I : Finset A) : Continuous (thickeningMap I)
  /-- `f_I` is `Γ_I`-equivariant. -/
  thickeningMap_act (I : Finset A) (γ : (α : I) → Γ α) (x : T' I) :
    thickeningMap I (act' I γ x) = act I γ (thickeningMap I x)
  /-- `f_∅` lies over `g`. -/
  baseHomeomorph_thickeningMap (x : T' ∅) :
    𝒜.baseHomeomorph (thickeningMap ∅ x) = g (𝒜'.baseHomeomorph x)
  /-- `s_α ∘ f_I = s'_α`. -/
  kuranishi_thickeningMap (I : Finset A) (α : I) (x : T' I) :
    𝒜.kuranishi I α (thickeningMap I x) = 𝒜'.kuranishi I α x
  /-- `f_I` carries the regular locus `X'^reg_I` into `X_I^reg`. -/
  regLocus_subset_preimage_regLocus (I : Finset A) :
    𝒜'.regLocus I ⊆ thickeningMap I ⁻¹' 𝒜.regLocus I
  /-- `f_I ∘ ψ'_IJ = ψ_IJ ∘ f_J` on the zero set `Z'_IJ`. -/
  thickeningMap_footprintMap ⦃I J : Finset A⦄ (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜'.kuranishi I J)
    (hx : thickeningMap J x ∈ kuranishiZeroSet 𝒜.kuranishi I J) :
    thickeningMap I (𝒜'.footprintMap h x) = 𝒜.footprintMap h ⟨thickeningMap J x, hx⟩

namespace ThickeningMap

attribute [simp] thickeningMap_act baseHomeomorph_thickeningMap kuranishi_thickeningMap

variable {g : C(X', X)} {𝒜 : ImplicitAtlas.Core Γ E ρ T act X}
  {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X'} (F : 𝒜'.ThickeningMap g 𝒜)

/-- A map of thickenings carries the zero set `Z'_IJ` of `𝒜'` into the zero set `Z_IJ` of `𝒜`,
and `Z'_IJ = f_J⁻¹(Z_IJ)`. -/
theorem thickeningMap_mem_kuranishiZeroSet_iff {I J : Finset A} {x : T' J} :
    F.thickeningMap J x ∈ kuranishiZeroSet 𝒜.kuranishi I J ↔
      x ∈ kuranishiZeroSet 𝒜'.kuranishi I J := by
  simp only [mem_kuranishiZeroSet, F.kuranishi_thickeningMap]

/-- `f_I ∘ ψ'_IJ = ψ_IJ ∘ f_J`, with the domain of `ψ_IJ` supplied by
`TauCeti.ImplicitAtlas.Core.ThickeningMap.thickeningMap_mem_kuranishiZeroSet_iff`. -/
@[simp]
theorem thickeningMap_footprintMap_mk {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜'.kuranishi I J) :
    F.thickeningMap I (𝒜'.footprintMap h x) =
      𝒜.footprintMap h
        ⟨F.thickeningMap J x, F.thickeningMap_mem_kuranishiZeroSet_iff.2 x.property⟩ :=
  F.thickeningMap_footprintMap h x _

/-- The restriction `X'_I^reg → X_I^reg` of the map `f_I : X'_I → X_I` to the regular loci. -/
def regLocusMap (I : Finset A) : C(𝒜'.regLocus I, 𝒜.regLocus I) :=
  ContinuousMap.restrictMapsTo ⟨F.thickeningMap I, F.continuous_thickeningMap I⟩
    (mapsTo_iff_subset_preimage.2 (F.regLocus_subset_preimage_regLocus I))

/-- The map `X'_I^reg → X_I^reg` is `f_I` on points. -/
@[simp]
theorem coe_regLocusMap_apply (I : Finset A) (x : 𝒜'.regLocus I) :
    (F.regLocusMap I x : T I) = F.thickeningMap I x :=
  (rfl)

/-- The map `X'_I^reg → X_I^reg` intertwines the actions of `γ ∈ Γ_I` on the two regular loci. -/
@[simp]
theorem regLocusMap_regLocusAct (I : Finset A) (γ : (α : I) → Γ α) (x : 𝒜'.regLocus I) :
    F.regLocusMap I (𝒜'.regLocusAct I γ x) = 𝒜.regLocusAct I γ (F.regLocusMap I x) := by
  refine Subtype.ext ?_
  rw [coe_regLocusMap_apply, coe_regLocusAct_apply, coe_regLocusAct_apply, coe_regLocusMap_apply,
    F.thickeningMap_act]

/-- A point of `X'_I^reg` is a regular zero of `𝒜'` exactly when its image in `X_I^reg` is a
regular zero of `𝒜`: the regular zero set `Z'_I` is the preimage of `Z_I`. -/
theorem regLocusMap_mem_regZeroSet_iff (I : Finset A) (x : 𝒜'.regLocus I) :
    F.regLocusMap I x ∈ 𝒜.regZeroSet I ↔ x ∈ 𝒜'.regZeroSet I := by
  rw [mem_regZeroSet, mem_regZeroSet, coe_regLocusMap_apply,
    F.thickeningMap_mem_kuranishiZeroSet_iff]

/-- The restriction `Z'_I → Z_I` of the map `f_I` to the regular zero sets. -/
def regZeroSetMap (I : Finset A) : C(𝒜'.regZeroSet I, 𝒜.regZeroSet I) :=
  (F.regLocusMap I).restrictMapsTo fun x hx ↦ (F.regLocusMap_mem_regZeroSet_iff I x).2 hx

/-- The map `Z'_I → Z_I` is the map `X'_I^reg → X_I^reg` on points. -/
@[simp]
theorem coe_regZeroSetMap_apply (I : Finset A) (x : 𝒜'.regZeroSet I) :
    (F.regZeroSetMap I x : 𝒜.regLocus I) = F.regLocusMap I x :=
  (rfl)

/-- The map `Z'_I → Z_I` commutes with the footprint maps `Z'_I → V'_I` and `Z_I → V_I` read in
`X'` and `X`, through `g`. -/
theorem coe_regZeroSetFootprint_regZeroSetMap (I : Finset A) (x : 𝒜'.regZeroSet I) :
    (𝒜.regZeroSetFootprint I (F.regZeroSetMap I x) : X) = g (𝒜'.regZeroSetFootprint I x) := by
  rw [coe_regZeroSetFootprint_apply, coe_regZeroSetFootprint_apply,
    ← F.baseHomeomorph_thickeningMap, F.thickeningMap_footprintMap_mk]
  simp only [coe_regZeroSetMap_apply, coe_regLocusMap_apply]

include F in
/-- `g` carries the regular footprint `V'_I` of `𝒜'` into the regular footprint `V_I` of `𝒜`. -/
theorem mapsTo_footprint (I : Finset A) : MapsTo g (𝒜'.footprint I) (𝒜.footprint I) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := 𝒜'.mem_footprint.1 hy
  refine 𝒜.mem_footprint.2
    ⟨⟨F.thickeningMap I x, F.thickeningMap_mem_kuranishiZeroSet_iff.2 x.property⟩,
    F.regLocus_subset_preimage_regLocus I hx, ?_⟩
  rw [← F.thickeningMap_footprintMap_mk, F.baseHomeomorph_thickeningMap]

/-! #### Open embeddings and local homeomorphisms -/

/-- If `f_I` is an open embedding, so is the map `X'_I^reg → X_I^reg`. -/
theorem isOpenEmbedding_regLocusMap {I : Finset A} (hF : IsOpenEmbedding (F.thickeningMap I)) :
    IsOpenEmbedding (F.regLocusMap I) :=
  hF.restrict (mapsTo_iff_subset_preimage.2 (F.regLocus_subset_preimage_regLocus I))
    (𝒜'.isOpen_regLocus I)

/-- If `f_I` is a local homeomorphism, so is the map `X'_I^reg → X_I^reg`. -/
theorem isLocalHomeomorph_regLocusMap {I : Finset A}
    (hF : IsLocalHomeomorph (F.thickeningMap I)) : IsLocalHomeomorph (F.regLocusMap I) :=
  hF.restrict (mapsTo_iff_subset_preimage.2 (F.regLocus_subset_preimage_regLocus I))
    (𝒜'.isOpen_regLocus I)

/-- If `f_I` is an open embedding, so is the map `Z'_I → Z_I`. -/
theorem isOpenEmbedding_regZeroSetMap {I : Finset A} (hF : IsOpenEmbedding (F.thickeningMap I)) :
    IsOpenEmbedding (F.regZeroSetMap I) :=
  (F.isOpenEmbedding_regLocusMap hF).restrict_of_mem_iff (F.regLocusMap_mem_regZeroSet_iff I)

/-- If `f_I` is a local homeomorphism, so is the map `Z'_I → Z_I`. -/
theorem isLocalHomeomorph_regZeroSetMap {I : Finset A}
    (hF : IsLocalHomeomorph (F.thickeningMap I)) : IsLocalHomeomorph (F.regZeroSetMap I) :=
  (F.isLocalHomeomorph_regLocusMap hF).mapsToRestrict
    (fun x hx ↦ (F.regLocusMap_mem_regZeroSet_iff I x).2 hx)
    fun x hx ↦ (F.regLocusMap_mem_regZeroSet_iff I x).1 hx

end ThickeningMap

namespace Shrinking

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}

/-- A shrinking is a map of thickenings over the identity of `X`. -/
def toThickeningMap (S : 𝒜'.Shrinking 𝒜) : 𝒜'.ThickeningMap (ContinuousMap.id X) 𝒜 where
  thickeningMap := S.thickeningMap
  continuous_thickeningMap I := (S.isOpenEmbedding_thickeningMap I).continuous
  thickeningMap_act := S.thickeningMap_act
  baseHomeomorph_thickeningMap := S.baseHomeomorph_thickeningMap
  kuranishi_thickeningMap := S.kuranishi_thickeningMap
  regLocus_subset_preimage_regLocus := S.regLocus_subset_preimage_regLocus
  thickeningMap_footprintMap := S.thickeningMap_footprintMap

@[simp]
theorem toThickeningMap_thickeningMap (S : 𝒜'.Shrinking 𝒜) :
    S.toThickeningMap.thickeningMap = S.thickeningMap :=
  (rfl)

/-- The maps of thickenings of a shrinking are open embeddings. -/
theorem isOpenEmbedding_toThickeningMap (S : 𝒜'.Shrinking 𝒜) (I : Finset A) :
    IsOpenEmbedding (S.toThickeningMap.thickeningMap I) :=
  S.isOpenEmbedding_thickeningMap I

end Shrinking

end

/-! ### Squares in `TopCat`

A square of morphisms of `TopCat` asks the thickenings of the two atlases to live in one
universe. The equivariance of `Z'_I → Z_I` follows from it, by
`TopCat.restrictAction_comp_apply_of_comm`. -/

namespace ThickeningMap

section

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {X' : Type*} [TopologicalSpace X']
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {g : C(X', X)} {𝒜 : ImplicitAtlas.Core Γ E ρ T act X}
  {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X'} (F : 𝒜'.ThickeningMap g 𝒜)

/-- The square of the inclusions of the regular zero sets in the regular loci, the map
`X'_I^reg → X_I^reg` and the map `Z'_I → Z_I` commutes, as a square of morphisms of `TopCat`. -/
theorem ofHom_subtypeVal_comp_regLocusMap (I : Finset A) :
    ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)) ≫ ofHom (F.regLocusMap I) =
      ofHom (F.regZeroSetMap I) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, ContinuousMap.subtypeVal_apply,
    coe_regZeroSetMap_apply]

/-- The map `Z'_I → Z_I` intertwines the actions of `γ ∈ Γ_I` on the two regular zero sets. -/
theorem regZeroSetMap_restrictAction (I : Finset A) (γ : (α : I) → Γ α)
    (x : TopCat.of (𝒜'.regZeroSet I)) :
    F.regZeroSetMap I
        (restrictAction (Y := TopCat.of (𝒜'.regLocus I)) (𝒜'.regLocusAct I) (𝒜'.regZeroSet I)
          (𝒜'.mapsTo_regLocusAct_regZeroSet I) γ x) =
      restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I) γ (F.regZeroSetMap I x) :=
  restrictAction_comp_apply_of_comm (π := MonoidHom.id _) (p := ofHom (F.regLocusMap I))
    (F.regLocusMap_regLocusAct I) _ (𝒜.mapsTo_regLocusAct_regZeroSet I)
    (F.ofHom_subtypeVal_comp_regLocusMap I) γ x

end

/-! The maps `Z_I → X` are morphisms of `TopCat`, which asks the bases to live in the universe of
the thickenings. -/

section

variable {A : Type*} [DecidableEq A] {X : Type w} [TopologicalSpace X]
  {X' : Type w} [TopologicalSpace X']
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {g : C(X', X)} {𝒜 : ImplicitAtlas.Core Γ E ρ T act X}
  {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X'} (F : 𝒜'.ThickeningMap g 𝒜)

/-- The map `Z'_I → Z_I` followed by the map `Z_I → X` is the map `Z'_I → X'` followed by `g`. -/
theorem regZeroSetToBase_regZeroSetMap (I : Finset A) (x : 𝒜'.regZeroSet I) :
    𝒜.regZeroSetToBase I (F.regZeroSetMap I x) = g (𝒜'.regZeroSetToBase I x) := by
  rw [regZeroSetToBase_apply, regZeroSetToBase_apply, coe_regZeroSetFootprint_regZeroSetMap]

/-- The map `Z'_I → Z_I` followed by the map `Z_I → X` of `𝒜` is the map `Z'_I → X'` of `𝒜'`
followed by `g`, as morphisms of `TopCat`. -/
theorem ofHom_regZeroSetMap_comp_regZeroSetToBase (I : Finset A) :
    ofHom (F.regZeroSetMap I) ≫ 𝒜.regZeroSetToBase I = 𝒜'.regZeroSetToBase I ≫ ofHom g := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom]
  exact F.regZeroSetToBase_regZeroSetMap I x

end

/-! ### The slices over the regular loci -/

section

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {X' : Type*} [TopologicalSpace X'] {bd' : Set X'} {d' : ℤ}
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {g : C(X', X)} {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X' bd' d'}
  (F : 𝒜'.toCore.ThickeningMap g 𝒜.toCore)

/-- For `I ⊆ J`, the map `X'_J^reg → X_J^reg` carries the slice of `X'_J^reg` over `X'_I^reg`
into the slice of `X_J^reg` over `X_I^reg`. -/
theorem regLocusMap_mem_regLocusSlice {I J : Finset A} (h : I ⊆ J) {y : 𝒜'.regLocus J}
    (hy : y ∈ 𝒜'.regLocusSlice h) : F.regLocusMap J y ∈ 𝒜.regLocusSlice h := by
  obtain ⟨hy, hreg⟩ := 𝒜'.mem_regLocusSlice.1 hy
  refine 𝒜.mem_regLocusSlice.2 ⟨F.thickeningMap_mem_kuranishiZeroSet_iff.2 hy, ?_⟩
  have h' := F.regLocus_subset_preimage_regLocus I hreg
  rwa [mem_preimage, F.thickeningMap_footprintMap_mk] at h'

/-- For `I ⊆ J`, the restriction of the map `X'_J^reg → X_J^reg` to the slices over `X'_I^reg`
and `X_I^reg`. -/
def regLocusSliceMap {I J : Finset A} (h : I ⊆ J) :
    C(𝒜'.regLocusSlice h, 𝒜.regLocusSlice h) :=
  (F.regLocusMap J).restrictMapsTo fun _ hy ↦ F.regLocusMap_mem_regLocusSlice h hy

/-- The map of the slices of the regular loci is the map `X'_J^reg → X_J^reg` on points. -/
@[simp]
theorem coe_regLocusSliceMap_apply {I J : Finset A} (h : I ⊆ J) (y : 𝒜'.regLocusSlice h) :
    (F.regLocusSliceMap h y : 𝒜.regLocus J) = F.regLocusMap J y :=
  (rfl)

/-- For `I ⊆ J`, the map of the slices of the regular loci and the map `X'_I^reg → X_I^reg`
commute with the footprint maps of the slices. -/
theorem regLocusSliceFootprint_regLocusSliceMap {I J : Finset A} (h : I ⊆ J)
    (y : 𝒜'.regLocusSlice h) :
    𝒜.regLocusSliceFootprint h (F.regLocusSliceMap h y) =
      F.regLocusMap I (𝒜'.regLocusSliceFootprint h y) := by
  refine Subtype.ext ?_
  rw [ImplicitAtlasWithBoundary.coe_regLocusSliceFootprint_apply, coe_regLocusMap_apply,
    ImplicitAtlasWithBoundary.coe_regLocusSliceFootprint_apply, F.thickeningMap_footprintMap_mk]
  simp only [coe_regLocusSliceMap_apply, coe_regLocusMap_apply]

/-- `regLocusSliceFootprint_regLocusSliceMap` as a square of morphisms of `TopCat`. -/
theorem ofHom_regLocusSliceMap_comp_regLocusSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    ofHom (F.regLocusSliceMap h) ≫ ofHom (𝒜.regLocusSliceFootprint h) =
      ofHom (𝒜'.regLocusSliceFootprint h) ≫ ofHom (F.regLocusMap I) := by
  ext y
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom,
    F.regLocusSliceFootprint_regLocusSliceMap h y]

/-- The square of the inclusions of the slices in the regular loci at `J`, the map of the slices
and the map `X'_J^reg → X_J^reg` commutes, as a square of morphisms of `TopCat`. -/
theorem ofHom_regLocusSliceMap_comp_subtypeVal {I J : Finset A} (h : I ⊆ J) :
    ofHom (F.regLocusSliceMap h) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)) =
      ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)) ≫ ofHom (F.regLocusMap J) :=
  congrArg ofHom (ContinuousMap.subtypeVal_comp_restrictMapsTo _ _)

/-- For `I ⊆ J`, the slice of `X'_J^reg` over `X'_I^reg` lies in the preimage, under the map
`X'_J^reg → X_J^reg`, of the slice of `X_J^reg` over `X_I^reg`. -/
theorem regLocusSlice_subset_preimage_regLocusSlice {I J : Finset A} (h : I ⊆ J) :
    𝒜'.regLocusSlice h ⊆ F.regLocusMap J ⁻¹' 𝒜.regLocusSlice h :=
  fun _ ↦ F.regLocusMap_mem_regLocusSlice h

/-- For `I ⊆ J`, if `X'_I^reg` is the whole preimage of `X_I^reg` under `X'_I → X_I`, then a point
`y` of `X'_J^reg` lies in the slice over `X'_I^reg` exactly when its image under
`X'_J^reg → X_J^reg` lies in the slice over `X_I^reg`. -/
theorem regLocusMap_mem_regLocusSlice_iff {I J : Finset A} (h : I ⊆ J)
    (hI : F.thickeningMap I ⁻¹' 𝒜.regLocus I ⊆ 𝒜'.regLocus I) (y : 𝒜'.regLocus J) :
    F.regLocusMap J y ∈ 𝒜.regLocusSlice h ↔ y ∈ 𝒜'.regLocusSlice h := by
  refine ⟨fun hy ↦ ?_, F.regLocusMap_mem_regLocusSlice h⟩
  obtain ⟨hy, hreg⟩ := 𝒜.mem_regLocusSlice.1 hy
  have hy₁ := F.thickeningMap_mem_kuranishiZeroSet_iff.1 hy
  refine 𝒜'.mem_regLocusSlice.2 ⟨hy₁, hI ?_⟩
  rwa [mem_preimage, F.thickeningMap_footprintMap_mk h ⟨_, hy₁⟩]

/-- For `I ⊆ J`, if `X'_I^reg` is the whole preimage of `X_I^reg` under `X'_I → X_I`, then the
slice of `X'_J^reg` over `X'_I^reg` is the preimage, under `X'_J^reg → X_J^reg`, of the slice of
`X_J^reg` over `X_I^reg`. -/
theorem preimage_regLocusMap_regLocusSlice {I J : Finset A} (h : I ⊆ J)
    (hI : F.thickeningMap I ⁻¹' 𝒜.regLocus I ⊆ 𝒜'.regLocus I) :
    F.regLocusMap J ⁻¹' 𝒜.regLocusSlice h = 𝒜'.regLocusSlice h :=
  Set.ext (F.regLocusMap_mem_regLocusSlice_iff h hI)

/-- For `I ⊆ J`, the inclusion of the slice of `X'_J^reg` over `X'_I^reg` in the preimage, under
the map `X'_J^reg → X_J^reg`, of the slice of `X_J^reg` over `X_I^reg` is an open embedding. That
preimage lies in the zero set `Z'_IJ`, and on it the slice of `X'_J^reg` is cut out by the open
condition that the footprint `ψ'_IJ` lie in `X'_I^reg`. -/
theorem isOpenEmbedding_inclusion_regLocusSlice {I J : Finset A} (h : I ⊆ J) :
    IsOpenEmbedding (inclusion (F.regLocusSlice_subset_preimage_regLocusSlice h)) :=
  .inclusion _ <| 𝒜'.isOpen_preimage_regLocusSlice h fun _ hy ↦
    F.thickeningMap_mem_kuranishiZeroSet_iff.1 (𝒜.mem_regLocusSlice.1 hy).fst

/-- For `I ⊆ J`, the inclusion of the slice of `X'_J^reg` over `X'_I^reg` in the preimage of the
slice of `X_J^reg` over `X_I^reg`, followed by the restriction of the map `X'_J^reg → X_J^reg` to
that preimage, is the map of the slices. -/
theorem restrictPreimage_comp_inclusion_regLocusSlice {I J : Finset A} (h : I ⊆ J) :
    ((F.regLocusMap J).restrictPreimage (𝒜.regLocusSlice h)).comp
        (ContinuousMap.inclusion (F.regLocusSlice_subset_preimage_regLocusSlice h)) =
      F.regLocusSliceMap h :=
  ContinuousMap.ext fun _ ↦ (rfl)

/-- For `I ⊆ J`, if `f_J` is an open embedding, so is the map of the slices of the regular
loci. -/
theorem isOpenEmbedding_regLocusSliceMap {I J : Finset A} (h : I ⊆ J)
    (hF : IsOpenEmbedding (F.thickeningMap J)) : IsOpenEmbedding (F.regLocusSliceMap h) := by
  rw [← F.restrictPreimage_comp_inclusion_regLocusSlice h, ContinuousMap.coe_comp]
  exact ((F.isOpenEmbedding_regLocusMap hF).restrictPreimage _).comp
    (F.isOpenEmbedding_inclusion_regLocusSlice h)

/-- For `I ⊆ J`, if `f_J` is a local homeomorphism, so is the map of the slices of the regular
loci. -/
theorem isLocalHomeomorph_regLocusSliceMap {I J : Finset A} (h : I ⊆ J)
    (hF : IsLocalHomeomorph (F.thickeningMap J)) : IsLocalHomeomorph (F.regLocusSliceMap h) := by
  rw [← F.restrictPreimage_comp_inclusion_regLocusSlice h, ContinuousMap.coe_comp]
  exact ((F.isLocalHomeomorph_regLocusMap hF).restrictPreimage _).comp
    (F.isOpenEmbedding_inclusion_regLocusSlice h).isLocalHomeomorph

/-- For `I ⊆ J`, the map `Z'_J → Z_J` carries the part `W'_IJ` of `Z'_J` over `X'_I^reg` into
the part `W_IJ` of `Z_J` over `X_I^reg`. -/
theorem regZeroSetMap_mem_regZeroSetSlice {I J : Finset A} (h : I ⊆ J) {x : 𝒜'.regZeroSet J}
    (hx : x ∈ 𝒜'.regZeroSetSlice h) : F.regZeroSetMap J x ∈ 𝒜.regZeroSetSlice h := by
  rw [ImplicitAtlasWithBoundary.mem_regZeroSetSlice, coe_regZeroSetMap_apply]
  exact F.regLocusMap_mem_regLocusSlice h (𝒜'.mem_regZeroSetSlice.1 hx)

/-- For `I ⊆ J`, if `X'_I^reg` is the whole preimage of `X_I^reg` under `X'_I → X_I`, then a point
`x` of `Z'_J` lies in the part `W'_IJ` over `X'_I^reg` exactly when its image under `Z'_J → Z_J`
lies in the part `W_IJ` over `X_I^reg`. -/
theorem regZeroSetMap_mem_regZeroSetSlice_iff {I J : Finset A} (h : I ⊆ J)
    (hI : F.thickeningMap I ⁻¹' 𝒜.regLocus I ⊆ 𝒜'.regLocus I) (x : 𝒜'.regZeroSet J) :
    F.regZeroSetMap J x ∈ 𝒜.regZeroSetSlice h ↔ x ∈ 𝒜'.regZeroSetSlice h := by
  rw [ImplicitAtlasWithBoundary.mem_regZeroSetSlice, ImplicitAtlasWithBoundary.mem_regZeroSetSlice,
    coe_regZeroSetMap_apply, F.regLocusMap_mem_regLocusSlice_iff h hI]

/-- For `I ⊆ J`, if `X'_I^reg` is the whole preimage of `X_I^reg` under `X'_I → X_I`, then the
part `W'_IJ` of `Z'_J` over `X'_I^reg` is the preimage, under `Z'_J → Z_J`, of the part `W_IJ` of
`Z_J` over `X_I^reg`. -/
theorem preimage_regZeroSetMap_regZeroSetSlice {I J : Finset A} (h : I ⊆ J)
    (hI : F.thickeningMap I ⁻¹' 𝒜.regLocus I ⊆ 𝒜'.regLocus I) :
    F.regZeroSetMap J ⁻¹' 𝒜.regZeroSetSlice h = 𝒜'.regZeroSetSlice h :=
  Set.ext (F.regZeroSetMap_mem_regZeroSetSlice_iff h hI)

/-- For `I ⊆ J`, the restriction `W'_IJ → W_IJ` of the map `Z'_J → Z_J` to the parts of the
regular zero sets over `X'_I^reg` and `X_I^reg`. -/
def regZeroSetSliceMap {I J : Finset A} (h : I ⊆ J) :
    C(𝒜'.regZeroSetSlice h, 𝒜.regZeroSetSlice h) :=
  (F.regZeroSetMap J).restrictMapsTo fun _ hx ↦ F.regZeroSetMap_mem_regZeroSetSlice h hx

/-- The map `W'_IJ → W_IJ` is the map `Z'_J → Z_J` on points. -/
@[simp]
theorem coe_regZeroSetSliceMap_apply {I J : Finset A} (h : I ⊆ J) (x : 𝒜'.regZeroSetSlice h) :
    (F.regZeroSetSliceMap h x : 𝒜.regZeroSet J) = F.regZeroSetMap J x :=
  (rfl)

/-- For `I ⊆ J`, if `f_J` is an open embedding, so is the map `W'_IJ → W_IJ`: `W'_IJ` is open in
`Z'_J`. -/
theorem isOpenEmbedding_regZeroSetSliceMap {I J : Finset A} (h : I ⊆ J)
    (hF : IsOpenEmbedding (F.thickeningMap J)) : IsOpenEmbedding (F.regZeroSetSliceMap h) :=
  (F.isOpenEmbedding_regZeroSetMap hF).restrict
    (fun _ hx ↦ F.regZeroSetMap_mem_regZeroSetSlice h hx) (𝒜'.isOpen_regZeroSetSlice h)

/-- For `I ⊆ J`, if `f_J` is a local homeomorphism, so is the map `W'_IJ → W_IJ`: `W'_IJ` is open
in `Z'_J`. -/
theorem isLocalHomeomorph_regZeroSetSliceMap {I J : Finset A} (h : I ⊆ J)
    (hF : IsLocalHomeomorph (F.thickeningMap J)) :
    IsLocalHomeomorph (F.regZeroSetSliceMap h) :=
  (F.isLocalHomeomorph_regZeroSetMap hF).restrict
    (fun _ hx ↦ F.regZeroSetMap_mem_regZeroSetSlice h hx) (𝒜'.isOpen_regZeroSetSlice h)

/-- For `I ⊆ J`, the maps `W'_IJ → W_IJ` and `Z'_I → Z_I` commute with the footprint maps
`W'_IJ → Z'_I` and `W_IJ → Z_I`. -/
theorem regZeroSetSliceFootprint_regZeroSetSliceMap {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜'.regZeroSetSlice h) :
    𝒜.regZeroSetSliceFootprint h (F.regZeroSetSliceMap h x) =
      F.regZeroSetMap I (𝒜'.regZeroSetSliceFootprint h x) := by
  refine Subtype.ext ?_
  rw [ImplicitAtlasWithBoundary.coe_regZeroSetSliceFootprint_apply, coe_regZeroSetMap_apply,
    ImplicitAtlasWithBoundary.coe_regZeroSetSliceFootprint_apply,
    ← regLocusSliceFootprint_regLocusSliceMap]
  refine congrArg _ (Subtype.ext ?_)
  simp only [ImplicitAtlasWithBoundary.coe_regZeroSetSliceInclusion_apply,
    coe_regLocusSliceMap_apply, coe_regZeroSetSliceMap_apply, coe_regZeroSetMap_apply]

/-- `regZeroSetSliceFootprint_regZeroSetSliceMap` as a square of morphisms of `TopCat`. -/
theorem ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    ofHom (F.regZeroSetSliceMap h) ≫ ofHom (𝒜.regZeroSetSliceFootprint h) =
      ofHom (𝒜'.regZeroSetSliceFootprint h) ≫ ofHom (F.regZeroSetMap I) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom,
    F.regZeroSetSliceFootprint_regZeroSetSliceMap h x]

/-- For `I ⊆ J`, the maps `W'_IJ → W_IJ` and `Z'_J → Z_J` commute with the inclusions of `W'_IJ`
in `Z'_J` and of `W_IJ` in `Z_J`, as a square of morphisms of `TopCat`. -/
theorem ofHom_subtypeVal_comp_regZeroSetMap {I J : Finset A} (h : I ⊆ J) :
    ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSetSlice h)) ≫ ofHom (F.regZeroSetMap J) =
      ofHom (F.regZeroSetSliceMap h) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, ContinuousMap.subtypeVal_apply,
    coe_regZeroSetSliceMap_apply]

/-- For `I ⊆ J`, the square of the inclusions of `W'_IJ` and `W_IJ` in the slices of the regular
loci, the map `W'_IJ → W_IJ` and the map of the slices commutes, as a square of morphisms of
`TopCat`. -/
theorem ofHom_regZeroSetSliceInclusion_comp_regLocusSliceMap {I J : Finset A} (h : I ⊆ J) :
    ofHom (𝒜'.regZeroSetSliceInclusion h) ≫ ofHom (F.regLocusSliceMap h) =
      ofHom (F.regZeroSetSliceMap h) ≫ ofHom (𝒜.regZeroSetSliceInclusion h) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, coe_regLocusSliceMap_apply,
    ImplicitAtlasWithBoundary.coe_regZeroSetSliceInclusion_apply, coe_regZeroSetSliceMap_apply,
    coe_regZeroSetMap_apply]

end

end ThickeningMap

end TauCeti.ImplicitAtlas.Core

end
