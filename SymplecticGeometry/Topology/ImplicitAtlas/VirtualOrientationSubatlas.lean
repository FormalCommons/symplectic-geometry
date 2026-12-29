/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Subatlas
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationChart
import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.SliceOrientation

/-!
# The virtual orientation sheaf of a subatlas

Let `𝒜` be a locally orientable implicit atlas with boundary indexed by `A`, `f : A' ↪ A` an
embedding of index types whose regular footprints `V_(f I)` cover `X`, and `𝒜' = 𝒜.relabel f hf`
the relabelled atlas, locally orientable by `IsLocallyOrientable.relabel`. This file shows that
`𝒜'` and `𝒜` have the same virtual orientation sheaf, and so does every subatlas
`𝒜.restrict S hS`, the relabelling along the inclusion `S ↪ A`.

For a finite `I ⊆ A'`, write `ψ'_I : Z'_I → X` and `ψ_(f I) : Z_(f I) → X` for the maps from the
regular zero sets of the two atlases, `e_I : Z'_I ≃ₜ Z_(f I)` for `regZeroSetRelabelHomeomorph`,
with `e_I ≫ ψ_(f I) = ψ'_I`, and `R_I` for the comparison
`regZeroSetRelabelTwistedOrientationIso` of the twisted orientation sheaves
`o_(X_I^reg) ⊗ o_(E_I)^∨` of the two atlases. The isomorphism
`virtualOrientationSheafRelabelChartIso` of `ψ'_I^* 𝔬_X` with the sheaf of `𝒜'` at `I`, for
`𝔬_X = virtualOrientationSheaf 𝒜 k`, is the composite of

* `ψ'_I^* 𝔬_X ≅ e_I^* ψ_(f I)^* 𝔬_X`, Tau Ceti's `TopCat.Sheaf.pullbackCompIsoOfEq`;
* the pullback along `e_I` of the chart isomorphism `virtualOrientationSheafChartIso` of `𝒜` at
  `f I`;
* the inverse of `R_I`.

It is equivariant (`isHom_virtualOrientationSheafRelabelChartIso_hom`), each step being so once
the action of `g ∈ ∏_(α ∈ I) Γ_(f α)` is read through `MulEquiv.piFinsetMap Γ f I`, and these
isomorphisms form a family compatible with the slice maps of `𝒜'`
(`isCompatibleChartIsoFamily_virtualOrientationSheafRelabelChartIso`): this comes from the
compatibility `virtualOrientationSheafChartIso_footprint` of the chart isomorphisms of `𝒜` at
`f I ⊆ f J`, transported along the homeomorphisms of the regular zero sets and of the slices by
`pullback_map_regZeroSetRelabelTwistedOrientationIso_hom_comp_regZeroSetSliceOrientationIso`.
The universal property `virtualOrientationSheafIsoOfChartIso` of the virtual orientation sheaf of
`𝒜'` then gives the isomorphism.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafRelabelChartIso`: the isomorphism of
  the pullback of `virtualOrientationSheaf 𝒜 k` to the regular zero set of the relabelled atlas at
  `I` with its sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨`, with its equivariance and compatibility.
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafRelabelIso`: the virtual orientation
  sheaves of `𝒜` and of `𝒜.relabel f hf` are isomorphic, by the isomorphism that carries the
  family above to the chart isomorphisms of the relabelled atlas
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

/-- **The virtual orientation sheaf on the charts of a relabelled atlas.** For a locally
orientable atlas with boundary `𝒜` and a finite `I ⊆ A'`, the pullback of
`virtualOrientationSheaf 𝒜 k` along the map `ψ'_I : Z'_I → X` from the regular zero set of the
relabelled atlas `𝒜.relabel f hf` at `I` is isomorphic to the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨`
of the relabelled atlas on `Z'_I`: through `ψ'_I = e_I ≫ ψ_(f I)`, for the homeomorphism
`e_I : Z'_I ≃ₜ Z_(f I)` of `regZeroSetRelabelHomeomorph`, it is the pullback along `e_I` of the
chart isomorphism `virtualOrientationSheafChartIso` of `𝒜` at `f I`, followed by the inverse of
the comparison `regZeroSetRelabelTwistedOrientationIso` of the twisted orientation sheaves. -/
def virtualOrientationSheafRelabelChartIso (h : 𝒜.IsLocallyOrientable) (I : Finset A') :
    (Sheaf.pullback _ ((𝒜.relabel f hf).regZeroSetToBase I)).obj (𝒜.virtualOrientationSheaf k) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))).obj
        ((𝒜.relabel f hf).regZeroSetOrientationSheaf k I) :=
  (Sheaf.pullbackCompIsoOfEq _
      (𝒜.ofHom_regZeroSetRelabelHomeomorph_comp_regZeroSetToBase f hf I)).symm.app
      (𝒜.virtualOrientationSheaf k) ≪≫
    (Sheaf.pullback _ (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).mapIso
      (𝒜.virtualOrientationSheafChartIso k h (I.map f)) ≪≫
    (𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I).symm

theorem virtualOrientationSheafRelabelChartIso_def (h : 𝒜.IsLocallyOrientable) (I : Finset A') :
    𝒜.virtualOrientationSheafRelabelChartIso f hf k h I =
      (Sheaf.pullbackCompIsoOfEq _
          (𝒜.ofHom_regZeroSetRelabelHomeomorph_comp_regZeroSetToBase f hf I)).symm.app
          (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).mapIso
          (𝒜.virtualOrientationSheafChartIso k h (I.map f)) ≪≫
        (𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I).symm :=
  (rfl)

/-- **The chart isomorphisms of a relabelled atlas are equivariant.** The forward map of
`virtualOrientationSheafRelabelChartIso` commutes with the action of `∏_(α ∈ I) Γ_(f α)`, for the
structure `SymplecticGeometry.EquivariantStructure.pullbackTrivial` on the pullback of
`virtualOrientationSheaf 𝒜 k` and `regZeroSetOrientationEquivariantStructure` of the relabelled
atlas at `I`. -/
theorem isHom_virtualOrientationSheafRelabelChartIso_hom (h : 𝒜.IsLocallyOrientable)
    (I : Finset A') :
    EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial (𝒜.virtualOrientationSheaf k) _
        ((𝒜.relabel f hf).regZeroSetToBase_restrictAction I))
      ((𝒜.relabel f hf).regZeroSetOrientationEquivariantStructure k I)
      (𝒜.virtualOrientationSheafRelabelChartIso f hf k h I).hom := by
  rw [virtualOrientationSheafRelabelChartIso_def, Iso.trans_hom, Iso.trans_hom]
  -- `ψ'_I^* 𝔬_X ≅ e_I^* ψ_(f I)^* 𝔬_X`, for the trivial structure of `𝔬_X` under `Γ_(f I)`
  have h₁ := EquivariantStructure.IsHom.pullbackCompIsoOfEq_inv_app_of_eq
    (e'' := EquivariantStructure.trivial (1 : ((α : I.map f) → Γ α) →* (TopCat.of X ≃ₜ TopCat.of X))
      (𝒜.virtualOrientationSheaf k) fun _ ↦ rfl)
    (π' := MonoidHom.id _) (π := (MulEquiv.piFinsetMap Γ f I).toMonoidHom)
    (𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf I)
    (𝒜.regZeroSetToBase_restrictAction (I.map f))
    ((𝒜.relabel f hf).regZeroSetToBase_restrictAction I)
    (𝒜.ofHom_regZeroSetRelabelHomeomorph_comp_regZeroSetToBase f hf I)
  have h₂ := (((𝒜.virtualOrientationSheafChartIso_equivariant k h (I.map f)).comap
    (MulEquiv.piFinsetMap Γ f I).toMonoidHom).pullback
      (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)
      (𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf I))
  have h₃ := (𝒜.isHom_regZeroSetRelabelTwistedOrientationIso_hom f hf k I).inv
  rw [EquivariantStructure.comap_id, EquivariantStructure.comap_trivial] at h₁
  -- the source of `h₁` is the trivial structure for the action `1 ∘ π` of `∏_(α ∈ I) Γ_(f α)` on
  -- `X`, which is the trivial action `1` by definition of `MonoidHom.comp`
  exact h₁.comp (h₂.comp h₃)

/-- **The chart isomorphisms of a relabelled atlas are compatible with its slice maps.** For
`I ⊆ J` in `A'`, the isomorphisms `virtualOrientationSheafRelabelChartIso` at `I` and `J` are
related by `regZeroSetSliceOrientationIso` of the relabelled atlas, as
`IsCompatibleChartIsoFamily` asks. -/
theorem isCompatibleChartIsoFamily_virtualOrientationSheafRelabelChartIso
    (h : 𝒜.IsLocallyOrientable) :
    (𝒜.relabel f hf).IsCompatibleChartIsoFamily k
      (𝒜.virtualOrientationSheafRelabelChartIso f hf k h) := by
  refine ((𝒜.relabel f hf).isCompatibleChartIsoFamily_def k _).2 fun I J hIJ ↦ Iso.ext ?_
  have hIJ' : I.map f ⊆ J.map f := Finset.map_subset_map.2 hIJ
  -- the slice isomorphisms of the two atlases, through the comparisons `R_I` and `R_J`
  have hT :=
    𝒜.pullback_map_regZeroSetRelabelTwistedOrientationIso_hom_comp_regZeroSetSliceOrientationIso
      f hf k hIJ
  -- the compatibility of the chart isomorphisms of `𝒜` at `f I ⊆ f J`
  have hC := congrArg Iso.hom (𝒜.virtualOrientationSheafChartIso_footprint k h hIJ')
  simp only [Iso.trans_hom, Functor.mapIso_hom] at hC
  -- write the slice isomorphism of the relabelled atlas through `hT`, after composing with `R_I`
  rw [← cancel_mono ((Sheaf.pullback _ (ofHom ((𝒜.relabel f hf).regZeroSetSliceFootprint hIJ))).map
    (𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I).hom), Iso.trans_hom, Category.assoc, ← hT]
  simp only [Iso.trans_hom, Functor.mapIso_hom, virtualOrientationSheafRelabelChartIso_def,
    Iso.symm_hom, Iso.app_hom, Functor.map_comp, Category.assoc, Iso.inv_hom_id_map,
    Iso.inv_hom_id_map_assoc, Category.comp_id]
  -- move the chart isomorphisms of `𝒜` past the identifications of iterated pullbacks, and
  -- replace them at `J` by those at `I` through `hC`
  have hn₁ := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
    (𝒜.ofHom_subtypeVal_comp_regZeroSetRelabelHomeomorph f hf hIJ).symm).inv.naturality
    (𝒜.virtualOrientationSheafChartIso k h (J.map f)).hom
  have hn₂ := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
    (𝒜.ofHom_regZeroSetSliceRelabelHomeomorph_comp_regZeroSetSliceFootprint f hf
      hIJ)).hom.naturality (𝒜.virtualOrientationSheafChartIso k h (I.map f)).hom
  simp only [Functor.comp_map] at hn₁ hn₂
  rw [reassoc_of% hn₁, ← Functor.map_comp_assoc, hC, Functor.map_comp_assoc, Iso.app_hom, hn₂]
  simp only [← Category.assoc]
  congr 1
  -- what is left is a coherence of the identifications of iterated pullbacks of `𝔬_X`, checked
  -- after the identification with the pullback along `Z'_IJ → Z'_I → X`
  rw [← cancel_mono ((Sheaf.pullbackCompCompIsoOfEq _
    (f := ofHom ((𝒜.relabel f hf).regZeroSetSliceFootprint hIJ))
    (g := ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)
    (h := 𝒜.regZeroSetToBase (I.map f))
    (l := ofHom ((𝒜.relabel f hf).regZeroSetSliceFootprint hIJ) ≫
      (𝒜.relabel f hf).regZeroSetToBase I)
    (by rw [𝒜.ofHom_regZeroSetRelabelHomeomorph_comp_regZeroSetToBase f hf I])).hom.app
    (𝒜.virtualOrientationSheaf k))]
  simp

/-- **The virtual orientation sheaf of a relabelled atlas.** For a locally orientable atlas with
boundary `𝒜`, the virtual orientation sheaf of `𝒜` is isomorphic to that of the relabelled atlas
`𝒜.relabel f hf`: the isomorphism `virtualOrientationSheafIsoOfChartIso` of the relabelled atlas
for the equivariant and compatible family `virtualOrientationSheafRelabelChartIso`. -/
def virtualOrientationSheafRelabelIso (h : 𝒜.IsLocallyOrientable) :
    𝒜.virtualOrientationSheaf k ≅ (𝒜.relabel f hf).virtualOrientationSheaf k :=
  (𝒜.relabel f hf).virtualOrientationSheafIsoOfChartIso k (h.relabel f hf)
    (𝒜.virtualOrientationSheafRelabelChartIso f hf k h)
    (𝒜.isHom_virtualOrientationSheafRelabelChartIso_hom f hf k h)
    (𝒜.isCompatibleChartIsoFamily_virtualOrientationSheafRelabelChartIso f hf k h)

theorem virtualOrientationSheafRelabelIso_def (h : 𝒜.IsLocallyOrientable) :
    𝒜.virtualOrientationSheafRelabelIso f hf k h =
      (𝒜.relabel f hf).virtualOrientationSheafIsoOfChartIso k (h.relabel f hf)
        (𝒜.virtualOrientationSheafRelabelChartIso f hf k h)
        (𝒜.isHom_virtualOrientationSheafRelabelChartIso_hom f hf k h)
        (𝒜.isCompatibleChartIsoFamily_virtualOrientationSheafRelabelChartIso f hf k h) :=
  (rfl)

/-- **The isomorphism of the virtual orientation sheaves of a relabelled atlas, on the charts.**
The pullback of `virtualOrientationSheafRelabelIso` along the map `ψ'_I : Z'_I → X` from the
regular zero set of the relabelled atlas at `I`, followed by the chart isomorphism
`virtualOrientationSheafChartIso` of the relabelled atlas, is
`virtualOrientationSheafRelabelChartIso`. By `existsUnique_virtualOrientationSheafIso`, no other
isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafRelabelIso_trans_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) (I : Finset A') :
    (Sheaf.pullback _ ((𝒜.relabel f hf).regZeroSetToBase I)).mapIso
        (𝒜.virtualOrientationSheafRelabelIso f hf k h) ≪≫
      (𝒜.relabel f hf).virtualOrientationSheafChartIso k (h.relabel f hf) I =
    𝒜.virtualOrientationSheafRelabelChartIso f hf k h I := by
  rw [virtualOrientationSheafRelabelIso_def]
  exact
    pullback_mapIso_virtualOrientationSheafIsoOfChartIso_trans_virtualOrientationSheafChartIso
      _ k (h.relabel f hf) _ _ _ I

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
`virtualOrientationSheafChartIso` of the subatlas, is `virtualOrientationSheafRelabelChartIso`
for the inclusion `S ↪ A`: the pullback along `regZeroSetRelabelHomeomorph` of the chart
isomorphism of `𝒜` at the image of `I` in `A`, followed by the inverse of
`regZeroSetRelabelTwistedOrientationIso`. -/
theorem pullback_mapIso_virtualOrientationSheafRestrictIso_trans_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) (I : Finset S) :
    (Sheaf.pullback _ ((𝒜.restrict S hS).regZeroSetToBase I)).mapIso
        (𝒜.virtualOrientationSheafRestrictIso k h S hS) ≪≫
      (𝒜.restrict S hS).virtualOrientationSheafChartIso k (h.restrict S hS) I =
    𝒜.virtualOrientationSheafRelabelChartIso (.subtype (· ∈ S))
      (𝒜.toCore.iUnion_footprint_map_subtype_eq_univ hS) k h I :=
  -- `𝒜.restrict S hS` is by definition the relabelling along `S ↪ A` (`restrict_eq_relabel`)
  pullback_mapIso_virtualOrientationSheafRelabelIso_trans_virtualOrientationSheafChartIso
    _ 𝒜 _ k h I

end TauCeti.ImplicitAtlasWithBoundary

end
