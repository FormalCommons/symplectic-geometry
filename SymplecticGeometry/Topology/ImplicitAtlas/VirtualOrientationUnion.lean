/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Union
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetUnion.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationChart
import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetUnion.SliceOrientation

/-!
# The virtual orientation sheaf of a union of atlases

Let `𝒜₁` and `𝒜₂` be locally orientable implicit atlases with boundary on `X₁` and `X₂`, indexed
by the same set `A`, and `𝒜₁.union 𝒜₂` their union on `X₁ ⊕ X₂`, locally orientable by
`IsLocallyOrientable.union`. This file shows that the pullback of the virtual orientation sheaf
`𝔬` of the union along `Sum.inl : X₁ → X₁ ⊕ X₂` is the virtual orientation sheaf of `𝒜₁`, and
the same for `Sum.inr` and `𝒜₂`.

For a finite `I ⊆ A`, write `ψ₁_I : Z₁_I → X₁` and `ψ_I : Z_I → X₁ ⊕ X₂` for the maps from the
regular zero sets of `𝒜₁` and of the union, `j_I : Z₁_I → Z_I` for the inclusion
`regZeroSetInl`, with `j_I ≫ ψ_I = ψ₁_I ≫ Sum.inl` (`ofHom_regZeroSetInl_comp_regZeroSetToBase`),
and `R_I` for the comparison `regZeroSetInlTwistedOrientationIso` of the twisted orientation
sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨` of the two atlases. The isomorphism
`virtualOrientationSheafUnionInlChartIso` of `ψ₁_I^* Sum.inl^* 𝔬` with the sheaf of `𝒜₁` at `I`
is the composite of

* `ψ₁_I^* Sum.inl^* 𝔬 ≅ j_I^* ψ_I^* 𝔬`, the library's `TopCat.Sheaf.pullbackCompIsoOfComm`;
* the pullback along `j_I` of the chart isomorphism `virtualOrientationSheafChartIso` of the
  union at `I`;
* `R_I`.

It is equivariant (`isHom_virtualOrientationSheafUnionInlChartIso_hom`), each step being so, and
these isomorphisms form a family compatible with the slice maps of `𝒜₁`
(`isCompatibleChartIsoFamily_virtualOrientationSheafUnionInlChartIso`): this comes from the
compatibility `virtualOrientationSheafChartIso_footprint` of the chart isomorphisms of the union,
pulled back along the inclusions of the slices, and from
`pullback_map_regZeroSetInlTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso`. The
universal property `virtualOrientationSheafIsoOfChartIso` of the virtual orientation sheaf of
`𝒜₁` then gives the isomorphism. The construction follows
`TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafRelabelIso`
(`SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationSubatlas`), which does the same for
a relabelling of the index set.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafUnionInlChartIso`: the isomorphism of
  the pullback to `Z₁_I` of the virtual orientation sheaf of the union, through `X₁`, with the sheaf
  `o_(X₁_I^reg) ⊗ o_(E_I)^∨` of `𝒜₁`, with its equivariance and compatibility.
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafUnionInlIso`: the pullback along
  `Sum.inl` of the virtual orientation sheaf of `𝒜₁.union 𝒜₂` is isomorphic to that of `𝒜₁`, by
  the isomorphism that carries the family above to the chart isomorphisms of `𝒜₁`
  (`pullback_mapIso_virtualOrientationSheafUnionInlIso_trans_virtualOrientationSheafChartIso`).
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafUnionInrIso`: the same for `Sum.inr`
  and `𝒜₂`, with the names containing `Inr` in place of `Inl`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the virtual orientation sheaf and its isomorphisms with
  `o_(X_I^reg) ⊗ o_(E_I)^∨` on the charts) and §5.2 (the disjoint union property).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T₁ T₂ : Finset A → Type w} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}
  {X₁ X₂ : Type w} [TopologicalSpace X₁] [TopologicalSpace X₂] {bd₁ : Set X₁} {bd₂ : Set X₂}
  {d : ℤ} (𝒜₁ : ImplicitAtlasWithBoundary Γ E ρ T₁ act₁ X₁ bd₁ d)
  (𝒜₂ : ImplicitAtlasWithBoundary Γ E ρ T₂ act₂ X₂ bd₂ d) (k : Type w) [CommRing k]

/-! ### The first summand -/

/-- **The virtual orientation sheaf of a union on the charts of the first atlas.** For locally
orientable atlases with boundary `𝒜₁` and `𝒜₂` and a finite `I ⊆ A`, the pullback along the map
`ψ₁_I : Z₁_I → X₁` from the regular zero set of `𝒜₁` of the pullback along `Sum.inl` of the
virtual orientation sheaf of `𝒜₁.union 𝒜₂` is isomorphic to the sheaf `o_(X₁_I^reg) ⊗ o_(E_I)^∨`
of `𝒜₁` on `Z₁_I`: through `ψ₁_I ≫ Sum.inl = j_I ≫ ψ_I`, for the inclusion `j_I : Z₁_I → Z_I`
of `regZeroSetInl`, it is the pullback along `j_I` of the chart isomorphism
`virtualOrientationSheafChartIso` of the union at `I`, followed by the comparison
`regZeroSetInlTwistedOrientationIso` of the twisted orientation sheaves. -/
def virtualOrientationSheafUnionInlChartIso (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    (Sheaf.pullback _ (𝒜₁.regZeroSetToBase I)).obj
        ((Sheaf.pullback _ (ofHom ⟨Sum.inl, continuous_inl⟩)).obj
          ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k)) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜₁.regZeroSetOrientationSheaf k I) :=
  (Sheaf.pullbackCompIsoOfComm _ (𝒜₁.ofHom_regZeroSetInl_comp_regZeroSetToBase 𝒜₂ I)).symm.app
      ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≪≫
    (Sheaf.pullback _ (ofHom (𝒜₁.regZeroSetInl 𝒜₂ I))).mapIso
      ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso k (h₁.union h₂) I) ≪≫
    𝒜₁.regZeroSetInlTwistedOrientationIso 𝒜₂ k I

theorem virtualOrientationSheafUnionInlChartIso_def (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    𝒜₁.virtualOrientationSheafUnionInlChartIso 𝒜₂ k h₁ h₂ I =
      (Sheaf.pullbackCompIsoOfComm _
          (𝒜₁.ofHom_regZeroSetInl_comp_regZeroSetToBase 𝒜₂ I)).symm.app
          ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (𝒜₁.regZeroSetInl 𝒜₂ I))).mapIso
          ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso k (h₁.union h₂) I) ≪≫
        𝒜₁.regZeroSetInlTwistedOrientationIso 𝒜₂ k I :=
  (rfl)

/-- **The chart isomorphisms of a union on the first atlas are equivariant.** The forward map of
`virtualOrientationSheafUnionInlChartIso` commutes with the action of `Γ_I`, for the structure
`SymplecticGeometry.EquivariantStructure.pullbackTrivial` on the pullback of the sheaf on `X₁`
and `regZeroSetOrientationEquivariantStructure` of `𝒜₁` at `I`. -/
theorem isHom_virtualOrientationSheafUnionInlChartIso_hom (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial
        ((Sheaf.pullback _ (ofHom ⟨Sum.inl, continuous_inl⟩)).obj
          ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k)) _
        (𝒜₁.regZeroSetToBase_restrictAction I))
      (𝒜₁.regZeroSetOrientationEquivariantStructure k I)
      (𝒜₁.virtualOrientationSheafUnionInlChartIso 𝒜₂ k h₁ h₂ I).hom := by
  rw [virtualOrientationSheafUnionInlChartIso_def, Iso.trans_hom, Iso.trans_hom]
  -- the identification of the two pullbacks of `𝔬`, for its trivial structure; the structure
  -- pulled back along `Sum.inl` is the trivial one by `pullback_trivial`
  have h₁' := EquivariantStructure.IsHom.pullbackCompIsoOfComm_inv_app
    (e'' := EquivariantStructure.trivial
      (1 : ((α : I) → Γ α) →* (TopCat.of (X₁ ⊕ X₂) ≃ₜ TopCat.of (X₁ ⊕ X₂)))
      ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) fun _ ↦ rfl)
    (πf := MonoidHom.id _) (πg := MonoidHom.id _) (πf' := MonoidHom.id _)
    (πg' := MonoidHom.id _)
    (ρ' := (1 : ((α : I) → Γ α) →* (TopCat.of X₁ ≃ₜ TopCat.of X₁)))
    (𝒜₁.regZeroSetInl_restrictAction 𝒜₂ I)
    (fun g y ↦ (𝒜₁.union 𝒜₂).regZeroSetToBase_restrictAction I g y)
    (fun g y ↦ 𝒜₁.regZeroSetToBase_restrictAction I g y) (fun _ _ ↦ by simp)
    (𝒜₁.ofHom_regZeroSetInl_comp_regZeroSetToBase 𝒜₂ I) rfl
  have h₂' := ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso_equivariant k (h₁.union h₂) I).pullback
    (ofHom (𝒜₁.regZeroSetInl 𝒜₂ I)) (𝒜₁.regZeroSetInl_restrictAction 𝒜₂ I)
  have h₃ := 𝒜₁.isHom_regZeroSetInlTwistedOrientationIso_hom 𝒜₂ k I
  simp only [EquivariantStructure.comap_id] at h₁'
  rw [EquivariantStructure.pullback_trivial (ofHom ⟨Sum.inl, continuous_inl⟩) _ (σ := 1) (ρ := 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)] at h₁'
  exact h₁'.comp (h₂'.comp h₃)

/-- **The chart isomorphisms of a union on the first atlas are compatible with its slice maps.**
For `I ⊆ J`, the isomorphisms `virtualOrientationSheafUnionInlChartIso` at `I` and `J` are related
by `regZeroSetSliceOrientationIso` of `𝒜₁`, as `IsCompatibleChartIsoFamily` asks. -/
theorem isCompatibleChartIsoFamily_virtualOrientationSheafUnionInlChartIso
    (h₁ : 𝒜₁.IsLocallyOrientable) (h₂ : 𝒜₂.IsLocallyOrientable) :
    𝒜₁.IsCompatibleChartIsoFamily k (𝒜₁.virtualOrientationSheafUnionInlChartIso 𝒜₂ k h₁ h₂) := by
  refine (𝒜₁.isCompatibleChartIsoFamily_def k _).2 fun I J hIJ ↦ Iso.ext ?_
  -- the slice isomorphisms of the union and of `𝒜₁`, through the comparisons `R_I` and `R_J`
  have hT :=
    𝒜₁.pullback_map_regZeroSetInlTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso
      𝒜₂ k hIJ
  -- the compatibility of the chart isomorphisms of the union at `I ⊆ J`
  have hC := congrArg Iso.hom
    ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso_footprint k (h₁.union h₂) hIJ)
  simp only [Iso.trans_hom, Functor.mapIso_hom] at hC
  -- write the slice isomorphism of `𝒜₁` through `hT`, after composing with `R_I⁻¹`
  rw [← cancel_mono ((Sheaf.pullback _ (ofHom (𝒜₁.regZeroSetSliceFootprint hIJ))).map
    (𝒜₁.regZeroSetInlTwistedOrientationIso 𝒜₂ k I).inv), Iso.trans_hom, Category.assoc, ← hT]
  simp only [Iso.trans_hom, Functor.mapIso_hom, virtualOrientationSheafUnionInlChartIso_def,
    Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc,
    Iso.hom_inv_id_map, Category.comp_id]
  -- move the chart isomorphisms of the union past the identifications of iterated pullbacks, and
  -- replace them at `J` by those at `I` through `hC`
  have hn₁ := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
    (𝒜₁.ofHom_subtypeVal_comp_regZeroSetInl 𝒜₂ hIJ).symm).inv.naturality
    ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso k (h₁.union h₂) J).hom
  have hn₂ := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
    (𝒜₁.ofHom_regZeroSetSliceInl_comp_regZeroSetSliceFootprint 𝒜₂ hIJ)).hom.naturality
    ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso k (h₁.union h₂) I).hom
  simp only [Functor.comp_map] at hn₁ hn₂
  rw [reassoc_of% hn₁, ← Functor.map_comp_assoc, hC, Functor.map_comp_assoc, hn₂]
  simp only [← Category.assoc]
  congr 1
  -- what is left is a coherence of the identifications of iterated pullbacks of `𝔬`, checked
  -- after the identification with the pullback along `W₁ → Z₁_I → Z_I → X₁ ⊕ X₂`
  rw [← cancel_mono ((Sheaf.pullbackCompCompIsoOfEq _
    (f := ofHom (𝒜₁.regZeroSetSliceFootprint hIJ)) (g := ofHom (𝒜₁.regZeroSetInl 𝒜₂ I))
    (h := (𝒜₁.union 𝒜₂).regZeroSetToBase I) rfl).hom.app
    ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k))]
  simp

/-- **The virtual orientation sheaf of a union on the first summand.** For locally orientable
atlases with boundary `𝒜₁` and `𝒜₂` with one index set, the pullback along `Sum.inl : X₁ → X₁ ⊕ X₂`
of the virtual orientation sheaf of `𝒜₁.union 𝒜₂` is isomorphic to the virtual orientation sheaf
of `𝒜₁`: the isomorphism `virtualOrientationSheafIsoOfChartIso` of `𝒜₁` for the equivariant and
compatible family `virtualOrientationSheafUnionInlChartIso`. -/
def virtualOrientationSheafUnionInlIso (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) :
    (Sheaf.pullback _ (ofHom ⟨Sum.inl, continuous_inl⟩)).obj
        ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≅ 𝒜₁.virtualOrientationSheaf k :=
  𝒜₁.virtualOrientationSheafIsoOfChartIso k h₁
    (𝒜₁.virtualOrientationSheafUnionInlChartIso 𝒜₂ k h₁ h₂)
    (𝒜₁.isHom_virtualOrientationSheafUnionInlChartIso_hom 𝒜₂ k h₁ h₂)
    (𝒜₁.isCompatibleChartIsoFamily_virtualOrientationSheafUnionInlChartIso 𝒜₂ k h₁ h₂)

theorem virtualOrientationSheafUnionInlIso_def (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) :
    𝒜₁.virtualOrientationSheafUnionInlIso 𝒜₂ k h₁ h₂ =
      𝒜₁.virtualOrientationSheafIsoOfChartIso k h₁
        (𝒜₁.virtualOrientationSheafUnionInlChartIso 𝒜₂ k h₁ h₂)
        (𝒜₁.isHom_virtualOrientationSheafUnionInlChartIso_hom 𝒜₂ k h₁ h₂)
        (𝒜₁.isCompatibleChartIsoFamily_virtualOrientationSheafUnionInlChartIso 𝒜₂ k h₁ h₂) :=
  (rfl)

/-- **The isomorphism of the virtual orientation sheaves on the first summand, on the charts.**
The pullback of `virtualOrientationSheafUnionInlIso` along the map `ψ₁_I : Z₁_I → X₁` from the
regular zero set of `𝒜₁` at `I`, followed by the chart isomorphism
`virtualOrientationSheafChartIso` of `𝒜₁`, is `virtualOrientationSheafUnionInlChartIso`. By
`existsUnique_virtualOrientationSheafIso`, no other isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafUnionInlIso_trans_virtualOrientationSheafChartIso
    (h₁ : 𝒜₁.IsLocallyOrientable) (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    (Sheaf.pullback _ (𝒜₁.regZeroSetToBase I)).mapIso
        (𝒜₁.virtualOrientationSheafUnionInlIso 𝒜₂ k h₁ h₂) ≪≫
      𝒜₁.virtualOrientationSheafChartIso k h₁ I =
    𝒜₁.virtualOrientationSheafUnionInlChartIso 𝒜₂ k h₁ h₂ I := by
  rw [virtualOrientationSheafUnionInlIso_def]
  exact
    pullback_mapIso_virtualOrientationSheafIsoOfChartIso_trans_virtualOrientationSheafChartIso
      _ k h₁ _ _ _ I

/-! ### The second summand -/

/-- **The virtual orientation sheaf of a union on the charts of the second atlas.** For locally
orientable atlases with boundary `𝒜₁` and `𝒜₂` and a finite `I ⊆ A`, the pullback along the map
`ψ₂_I : Z₂_I → X₂` from the regular zero set of `𝒜₂` of the pullback along `Sum.inr` of the
virtual orientation sheaf of `𝒜₁.union 𝒜₂` is isomorphic to the sheaf `o_(X₂_I^reg) ⊗ o_(E_I)^∨`
of `𝒜₂` on `Z₂_I`: through `ψ₂_I ≫ Sum.inr = j_I ≫ ψ_I`, for the inclusion `j_I : Z₂_I → Z_I`
of `regZeroSetInr`, it is the pullback along `j_I` of the chart isomorphism
`virtualOrientationSheafChartIso` of the union at `I`, followed by the comparison
`regZeroSetInrTwistedOrientationIso` of the twisted orientation sheaves. -/
def virtualOrientationSheafUnionInrChartIso (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    (Sheaf.pullback _ (𝒜₂.regZeroSetToBase I)).obj
        ((Sheaf.pullback _ (ofHom ⟨Sum.inr, continuous_inr⟩)).obj
          ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k)) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜₂.regZeroSetOrientationSheaf k I) :=
  (Sheaf.pullbackCompIsoOfComm _ (𝒜₁.ofHom_regZeroSetInr_comp_regZeroSetToBase 𝒜₂ I)).symm.app
      ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≪≫
    (Sheaf.pullback _ (ofHom (𝒜₁.regZeroSetInr 𝒜₂ I))).mapIso
      ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso k (h₁.union h₂) I) ≪≫
    𝒜₁.regZeroSetInrTwistedOrientationIso 𝒜₂ k I

theorem virtualOrientationSheafUnionInrChartIso_def (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    𝒜₁.virtualOrientationSheafUnionInrChartIso 𝒜₂ k h₁ h₂ I =
      (Sheaf.pullbackCompIsoOfComm _
          (𝒜₁.ofHom_regZeroSetInr_comp_regZeroSetToBase 𝒜₂ I)).symm.app
          ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (𝒜₁.regZeroSetInr 𝒜₂ I))).mapIso
          ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso k (h₁.union h₂) I) ≪≫
        𝒜₁.regZeroSetInrTwistedOrientationIso 𝒜₂ k I :=
  (rfl)

/-- **The chart isomorphisms of a union on the second atlas are equivariant.** The forward map of
`virtualOrientationSheafUnionInrChartIso` commutes with the action of `Γ_I`, for the structure
`SymplecticGeometry.EquivariantStructure.pullbackTrivial` on the pullback of the sheaf on `X₂`
and `regZeroSetOrientationEquivariantStructure` of `𝒜₂` at `I`. -/
theorem isHom_virtualOrientationSheafUnionInrChartIso_hom (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial
        ((Sheaf.pullback _ (ofHom ⟨Sum.inr, continuous_inr⟩)).obj
          ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k)) _
        (𝒜₂.regZeroSetToBase_restrictAction I))
      (𝒜₂.regZeroSetOrientationEquivariantStructure k I)
      (𝒜₁.virtualOrientationSheafUnionInrChartIso 𝒜₂ k h₁ h₂ I).hom := by
  rw [virtualOrientationSheafUnionInrChartIso_def, Iso.trans_hom, Iso.trans_hom]
  -- the identification of the two pullbacks of `𝔬`, for its trivial structure; the structure
  -- pulled back along `Sum.inr` is the trivial one by `pullback_trivial`
  have h₁' := EquivariantStructure.IsHom.pullbackCompIsoOfComm_inv_app
    (e'' := EquivariantStructure.trivial
      (1 : ((α : I) → Γ α) →* (TopCat.of (X₁ ⊕ X₂) ≃ₜ TopCat.of (X₁ ⊕ X₂)))
      ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) fun _ ↦ rfl)
    (πf := MonoidHom.id _) (πg := MonoidHom.id _) (πf' := MonoidHom.id _)
    (πg' := MonoidHom.id _)
    (ρ' := (1 : ((α : I) → Γ α) →* (TopCat.of X₂ ≃ₜ TopCat.of X₂)))
    (𝒜₁.regZeroSetInr_restrictAction 𝒜₂ I)
    (fun g y ↦ (𝒜₁.union 𝒜₂).regZeroSetToBase_restrictAction I g y)
    (fun g y ↦ 𝒜₂.regZeroSetToBase_restrictAction I g y) (fun _ _ ↦ by simp)
    (𝒜₁.ofHom_regZeroSetInr_comp_regZeroSetToBase 𝒜₂ I) rfl
  have h₂' := ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso_equivariant k (h₁.union h₂) I).pullback
    (ofHom (𝒜₁.regZeroSetInr 𝒜₂ I)) (𝒜₁.regZeroSetInr_restrictAction 𝒜₂ I)
  have h₃ := 𝒜₁.isHom_regZeroSetInrTwistedOrientationIso_hom 𝒜₂ k I
  simp only [EquivariantStructure.comap_id] at h₁'
  rw [EquivariantStructure.pullback_trivial (ofHom ⟨Sum.inr, continuous_inr⟩) _ (σ := 1) (ρ := 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)] at h₁'
  exact h₁'.comp (h₂'.comp h₃)

/-- **The chart isomorphisms of a union on the second atlas are compatible with its slice maps.**
For `I ⊆ J`, the isomorphisms `virtualOrientationSheafUnionInrChartIso` at `I` and `J` are related
by `regZeroSetSliceOrientationIso` of `𝒜₂`, as `IsCompatibleChartIsoFamily` asks. -/
theorem isCompatibleChartIsoFamily_virtualOrientationSheafUnionInrChartIso
    (h₁ : 𝒜₁.IsLocallyOrientable) (h₂ : 𝒜₂.IsLocallyOrientable) :
    𝒜₂.IsCompatibleChartIsoFamily k (𝒜₁.virtualOrientationSheafUnionInrChartIso 𝒜₂ k h₁ h₂) := by
  refine (𝒜₂.isCompatibleChartIsoFamily_def k _).2 fun I J hIJ ↦ Iso.ext ?_
  -- the slice isomorphisms of the union and of `𝒜₂`, through the comparisons `R_I` and `R_J`
  have hT :=
    𝒜₁.pullback_map_regZeroSetInrTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso
      𝒜₂ k hIJ
  -- the compatibility of the chart isomorphisms of the union at `I ⊆ J`
  have hC := congrArg Iso.hom
    ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso_footprint k (h₁.union h₂) hIJ)
  simp only [Iso.trans_hom, Functor.mapIso_hom] at hC
  -- write the slice isomorphism of `𝒜₂` through `hT`, after composing with `R_I⁻¹`
  rw [← cancel_mono ((Sheaf.pullback _ (ofHom (𝒜₂.regZeroSetSliceFootprint hIJ))).map
    (𝒜₁.regZeroSetInrTwistedOrientationIso 𝒜₂ k I).inv), Iso.trans_hom, Category.assoc, ← hT]
  simp only [Iso.trans_hom, Functor.mapIso_hom, virtualOrientationSheafUnionInrChartIso_def,
    Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc,
    Iso.hom_inv_id_map, Category.comp_id]
  -- move the chart isomorphisms of the union past the identifications of iterated pullbacks, and
  -- replace them at `J` by those at `I` through `hC`
  have hn₁ := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
    (𝒜₁.ofHom_subtypeVal_comp_regZeroSetInr 𝒜₂ hIJ).symm).inv.naturality
    ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso k (h₁.union h₂) J).hom
  have hn₂ := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
    (𝒜₁.ofHom_regZeroSetSliceInr_comp_regZeroSetSliceFootprint 𝒜₂ hIJ)).hom.naturality
    ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso k (h₁.union h₂) I).hom
  simp only [Functor.comp_map] at hn₁ hn₂
  rw [reassoc_of% hn₁, ← Functor.map_comp_assoc, hC, Functor.map_comp_assoc, hn₂]
  simp only [← Category.assoc]
  congr 1
  -- what is left is a coherence of the identifications of iterated pullbacks of `𝔬`, checked
  -- after the identification with the pullback along `W₂ → Z₂_I → Z_I → X₁ ⊕ X₂`
  rw [← cancel_mono ((Sheaf.pullbackCompCompIsoOfEq _
    (f := ofHom (𝒜₂.regZeroSetSliceFootprint hIJ)) (g := ofHom (𝒜₁.regZeroSetInr 𝒜₂ I))
    (h := (𝒜₁.union 𝒜₂).regZeroSetToBase I) rfl).hom.app
    ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k))]
  simp

/-- **The virtual orientation sheaf of a union on the second summand.** For locally orientable
atlases with boundary `𝒜₁` and `𝒜₂` with one index set, the pullback along `Sum.inr : X₂ → X₁ ⊕ X₂`
of the virtual orientation sheaf of `𝒜₁.union 𝒜₂` is isomorphic to the virtual orientation sheaf
of `𝒜₂`: the isomorphism `virtualOrientationSheafIsoOfChartIso` of `𝒜₂` for the equivariant and
compatible family `virtualOrientationSheafUnionInrChartIso`. -/
def virtualOrientationSheafUnionInrIso (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) :
    (Sheaf.pullback _ (ofHom ⟨Sum.inr, continuous_inr⟩)).obj
        ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≅ 𝒜₂.virtualOrientationSheaf k :=
  𝒜₂.virtualOrientationSheafIsoOfChartIso k h₂
    (𝒜₁.virtualOrientationSheafUnionInrChartIso 𝒜₂ k h₁ h₂)
    (𝒜₁.isHom_virtualOrientationSheafUnionInrChartIso_hom 𝒜₂ k h₁ h₂)
    (𝒜₁.isCompatibleChartIsoFamily_virtualOrientationSheafUnionInrChartIso 𝒜₂ k h₁ h₂)

theorem virtualOrientationSheafUnionInrIso_def (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) :
    𝒜₁.virtualOrientationSheafUnionInrIso 𝒜₂ k h₁ h₂ =
      𝒜₂.virtualOrientationSheafIsoOfChartIso k h₂
        (𝒜₁.virtualOrientationSheafUnionInrChartIso 𝒜₂ k h₁ h₂)
        (𝒜₁.isHom_virtualOrientationSheafUnionInrChartIso_hom 𝒜₂ k h₁ h₂)
        (𝒜₁.isCompatibleChartIsoFamily_virtualOrientationSheafUnionInrChartIso 𝒜₂ k h₁ h₂) :=
  (rfl)

/-- **The isomorphism of the virtual orientation sheaves on the second summand, on the charts.**
The pullback of `virtualOrientationSheafUnionInrIso` along the map `ψ₂_I : Z₂_I → X₂` from the
regular zero set of `𝒜₂` at `I`, followed by the chart isomorphism
`virtualOrientationSheafChartIso` of `𝒜₂`, is `virtualOrientationSheafUnionInrChartIso`. By
`existsUnique_virtualOrientationSheafIso`, no other isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafUnionInrIso_trans_virtualOrientationSheafChartIso
    (h₁ : 𝒜₁.IsLocallyOrientable) (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    (Sheaf.pullback _ (𝒜₂.regZeroSetToBase I)).mapIso
        (𝒜₁.virtualOrientationSheafUnionInrIso 𝒜₂ k h₁ h₂) ≪≫
      𝒜₂.virtualOrientationSheafChartIso k h₂ I =
    𝒜₁.virtualOrientationSheafUnionInrChartIso 𝒜₂ k h₁ h₂ I := by
  rw [virtualOrientationSheafUnionInrIso_def]
  exact
    pullback_mapIso_virtualOrientationSheafIsoOfChartIso_trans_virtualOrientationSheafChartIso
      _ k h₂ _ _ _ I

end TauCeti.ImplicitAtlasWithBoundary

end
