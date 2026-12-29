/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Subatlas
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationPullback
import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.SliceOrientation

/-!
# The virtual orientation sheaf of a subatlas

Let `𝒜` be a locally orientable implicit atlas with boundary indexed by `A`, `f : A' ↪ A` an
embedding of index types whose regular footprints `V_(f I)` cover `X`, and `𝒜' = 𝒜.relabel f hf`
the relabelled atlas, locally orientable by `IsLocallyOrientable.relabel`. This file shows that
`𝒜'` and `𝒜` have the same virtual orientation sheaf, and so does every subatlas
`𝒜.restrict S hS`, the relabelling along the inclusion `S ↪ A`.

For a finite `I ⊆ A'`, write `e_I : Z'_I ≃ₜ Z_(f I)` for the homeomorphism
`regZeroSetRelabelHomeomorph` of the regular zero sets, which lies over the identity of `X`, and
`R_I` for the comparison `regZeroSetRelabelTwistedOrientationIso` of the twisted orientation
sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨` of the two atlases. With the homeomorphisms of the slices
`regZeroSetSliceRelabelHomeomorph`, these make `𝒜'` a map of atlases to `𝒜` over `𝟙 X`
(`virtualOrientationPullbackDataRelabel`), its groups compared by `MulEquiv.piFinsetMap Γ f I`
and its orientations by the inverses of `R_I`. Its equivariance and its compatibility with the
slices are `regZeroSetRelabelHomeomorph_restrictAction`,
`isHom_regZeroSetRelabelTwistedOrientationIso_hom` and
`pullback_map_regZeroSetRelabelTwistedOrientationIso_hom_comp_regZeroSetSliceOrientationIso`.
The isomorphism `VirtualOrientationPullbackData.virtualOrientationSheafIso` of
`VirtualOrientationPullback.lean` then identifies `(𝟙 X)^* 𝔬_X`, and so `𝔬_X` by Tau Ceti's
`TopCat.Sheaf.pullbackIdIso`, with the virtual orientation sheaf of `𝒜'`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationPullbackDataRelabel`: the relabelled atlas
  as a map of atlases to `𝒜` over the identity of `X`.
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafRelabelIso`: the virtual orientation
  sheaves of `𝒜` and of `𝒜.relabel f hf` are isomorphic, by an isomorphism that carries the chart
  isomorphisms of the map above to those of the relabelled atlas
  (`pullback_mapIso_virtualOrientationSheafRelabelIso_trans_virtualOrientationSheafChartIso`).
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafRestrictIso`: the same for the
  subatlas `𝒜.restrict S hS`, with
  `pullback_mapIso_virtualOrientationSheafRestrictIso_trans_virtualOrientationSheafChartIso`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the virtual orientation sheaf and its isomorphisms with
  `o_(X_I^reg) ⊗ o_(E_I)^∨` on the charts) and §5.2 (subatlases).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A A' : Type w} [DecidableEq A] [DecidableEq A'] (f : A' ↪ A)
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

variable (k : Type w) [CommRing k]

/-- **A relabelled atlas as a map of atlases.** For an embedding `f : A' ↪ A` whose regular
footprints cover `X`, the relabelled atlas `𝒜.relabel f hf` maps to `𝒜` over the identity of `X`:
a finite `I ⊆ A'` goes to its image `f I`, with the isomorphism `MulEquiv.piFinsetMap Γ f I` of
the groups, the homeomorphisms `regZeroSetRelabelHomeomorph` and
`regZeroSetSliceRelabelHomeomorph` of the regular zero sets and of their slices, and the inverses
of the comparisons `regZeroSetRelabelTwistedOrientationIso` of the twisted orientation sheaves. -/
def virtualOrientationPullbackDataRelabel :
    VirtualOrientationPullbackData (𝒜.relabel f hf) 𝒜 k (𝟙 (TopCat.of X)) where
  index I := I.map f
  index_mono _ _ h := Finset.map_subset_map.2 h
  groupHom I := (MulEquiv.piFinsetMap Γ f I).toMonoidHom
  regZeroSetMap I := (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap
  ofHom_regZeroSetMap_comp_regZeroSetToBase I :=
    (𝒜.ofHom_regZeroSetRelabelHomeomorph_comp_regZeroSetToBase f hf I).trans
      (Category.comp_id _).symm
  regZeroSetMap_restrictAction := 𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf
  sliceMap _ _ h := (𝒜.regZeroSetSliceRelabelHomeomorph f hf h).toContinuousMap
  ofHom_subtypeVal_comp_regZeroSetMap _ _ :=
    𝒜.ofHom_subtypeVal_comp_regZeroSetRelabelHomeomorph f hf
  ofHom_sliceMap_comp_regZeroSetSliceFootprint _ _ :=
    𝒜.ofHom_regZeroSetSliceRelabelHomeomorph_comp_regZeroSetSliceFootprint f hf
  twistedOrientationIso I := (𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I).symm
  isHom_twistedOrientationIso_hom I :=
    (𝒜.isHom_regZeroSetRelabelTwistedOrientationIso_hom f hf k I).inv
  pullback_map_twistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso _ _ :=
    𝒜.pullback_map_regZeroSetRelabelTwistedOrientationIso_hom_comp_regZeroSetSliceOrientationIso
      f hf k

theorem virtualOrientationPullbackDataRelabel_index (I : Finset A') :
    (𝒜.virtualOrientationPullbackDataRelabel f hf k).index I = I.map f :=
  (rfl)

/-- **The pulled back chart isomorphisms of a relabelled atlas.** The isomorphism
`VirtualOrientationPullbackData.chartIso` of `virtualOrientationPullbackDataRelabel` at `I` is the
pullback along `regZeroSetRelabelHomeomorph` of the chart isomorphism of `𝒜` at `f I`, followed
by the inverse of `regZeroSetRelabelTwistedOrientationIso`. -/
theorem virtualOrientationPullbackDataRelabel_chartIso (h : 𝒜.IsLocallyOrientable)
    (I : Finset A') :
    (𝒜.virtualOrientationPullbackDataRelabel f hf k).chartIso h I =
      (Sheaf.pullbackCompIsoOfComm _
          ((𝒜.ofHom_regZeroSetRelabelHomeomorph_comp_regZeroSetToBase f hf I).trans
            (Category.comp_id _).symm)).symm.app
          (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).mapIso
          (𝒜.virtualOrientationSheafChartIso k h (I.map f)) ≪≫
        (𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I).symm := by
  rw [VirtualOrientationPullbackData.chartIso_def]
  rfl

/-- **The virtual orientation sheaf of a relabelled atlas.** For a locally orientable atlas with
boundary `𝒜`, the virtual orientation sheaf of `𝒜` is isomorphic to that of the relabelled atlas
`𝒜.relabel f hf`: the identification `TopCat.Sheaf.pullbackIdIso` of `𝔬_X` with its pullback
along the identity, followed by the isomorphism
`VirtualOrientationPullbackData.virtualOrientationSheafIso` of
`virtualOrientationPullbackDataRelabel`. -/
def virtualOrientationSheafRelabelIso (h : 𝒜.IsLocallyOrientable) :
    𝒜.virtualOrientationSheaf k ≅ (𝒜.relabel f hf).virtualOrientationSheaf k :=
  ((Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k)).symm ≪≫
    (𝒜.virtualOrientationPullbackDataRelabel f hf k).virtualOrientationSheafIso h (h.relabel f hf)

theorem virtualOrientationSheafRelabelIso_def (h : 𝒜.IsLocallyOrientable) :
    𝒜.virtualOrientationSheafRelabelIso f hf k h =
      ((Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k)).symm ≪≫
        (𝒜.virtualOrientationPullbackDataRelabel f hf k).virtualOrientationSheafIso h
          (h.relabel f hf) :=
  (rfl)

open VirtualOrientationPullbackData in
/-- **The isomorphism of the virtual orientation sheaves of a relabelled atlas, on the charts.**
The pullback of `virtualOrientationSheafRelabelIso` along the map `ψ'_I : Z'_I → X` from the
regular zero set of the relabelled atlas at `I`, followed by the chart isomorphism
`virtualOrientationSheafChartIso` of the relabelled atlas, is the pullback along `ψ'_I` of the
identification of `𝔬_X` with its pullback along the identity, followed by the isomorphism
`VirtualOrientationPullbackData.chartIso` of `virtualOrientationPullbackDataRelabel`: the
pullback along `regZeroSetRelabelHomeomorph` of the chart isomorphism of `𝒜` at `f I`, followed
by the inverse of `regZeroSetRelabelTwistedOrientationIso`. By
`existsUnique_virtualOrientationSheafIso`, no other isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafRelabelIso_trans_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) (I : Finset A') :
    (Sheaf.pullback _ ((𝒜.relabel f hf).regZeroSetToBase I)).mapIso
        (𝒜.virtualOrientationSheafRelabelIso f hf k h) ≪≫
      (𝒜.relabel f hf).virtualOrientationSheafChartIso k (h.relabel f hf) I =
    (Sheaf.pullback _ ((𝒜.relabel f hf).regZeroSetToBase I)).mapIso
        ((Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k)).symm ≪≫
      (𝒜.virtualOrientationPullbackDataRelabel f hf k).chartIso h I := by
  rw [virtualOrientationSheafRelabelIso_def, Functor.mapIso_trans, Iso.trans_assoc,
    pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso]

/-- **The virtual orientation sheaf of a subatlas.** For a locally orientable atlas with boundary
`𝒜` and a set `S` of indices whose regular footprints `V_I`, `I ⊆ S`, cover `X`, the virtual
orientation sheaf of `𝒜` is isomorphic to that of the subatlas `𝒜.restrict S hS`: the subatlas is
the relabelling of `𝒜` along the inclusion `S ↪ A`, and this is
`virtualOrientationSheafRelabelIso` for it. -/
def virtualOrientationSheafRestrictIso (h : 𝒜.IsLocallyOrientable) (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) :
    𝒜.virtualOrientationSheaf k ≅ (𝒜.restrict S hS).virtualOrientationSheaf k :=
  -- `𝒜.restrict S hS` is by definition this relabelling (`restrict_eq_relabel`)
  𝒜.virtualOrientationSheafRelabelIso (.subtype (· ∈ S))
    (𝒜.toCore.iUnion_footprint_map_subtype_eq_univ hS) k h

theorem virtualOrientationSheafRestrictIso_def (h : 𝒜.IsLocallyOrientable) (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) :
    𝒜.virtualOrientationSheafRestrictIso k h S hS =
      𝒜.virtualOrientationSheafRelabelIso (.subtype (· ∈ S))
        (𝒜.toCore.iUnion_footprint_map_subtype_eq_univ hS) k h :=
  (rfl)

/-- **The isomorphism of the virtual orientation sheaves of a subatlas, on the charts.** For a
finite `I ⊆ S`, the pullback of `virtualOrientationSheafRestrictIso` along the map `Z_I → X` from
the regular zero set of the subatlas at `I`, followed by the chart isomorphism
`virtualOrientationSheafChartIso` of the subatlas, is the pullback along `Z_I → X` of the
identification of `𝔬_X` with its pullback along the identity, followed by the isomorphism
`VirtualOrientationPullbackData.chartIso` of `virtualOrientationPullbackDataRelabel` for the
inclusion `S ↪ A`: the pullback along `regZeroSetRelabelHomeomorph` of the chart isomorphism of
`𝒜` at the image of `I` in `A`, followed by the inverse of
`regZeroSetRelabelTwistedOrientationIso`. -/
theorem pullback_mapIso_virtualOrientationSheafRestrictIso_trans_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) (I : Finset S) :
    (Sheaf.pullback _ ((𝒜.restrict S hS).regZeroSetToBase I)).mapIso
        (𝒜.virtualOrientationSheafRestrictIso k h S hS) ≪≫
      (𝒜.restrict S hS).virtualOrientationSheafChartIso k (h.restrict S hS) I =
    (Sheaf.pullback _ ((𝒜.restrict S hS).regZeroSetToBase I)).mapIso
        ((Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k)).symm ≪≫
      (𝒜.virtualOrientationPullbackDataRelabel (.subtype (· ∈ S))
        (𝒜.toCore.iUnion_footprint_map_subtype_eq_univ hS) k).chartIso h I :=
  -- `𝒜.restrict S hS` is by definition the relabelling along `S ↪ A` (`restrict_eq_relabel`)
  pullback_mapIso_virtualOrientationSheafRelabelIso_trans_virtualOrientationSheafChartIso
    _ 𝒜 _ k h I

end TauCeti.ImplicitAtlasWithBoundary

end
