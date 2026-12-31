/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.ClosedStratum
import SymplecticGeometry.CategoryTheory.Monoidal.Closed.Preadditive
import SymplecticGeometry.CategoryTheory.Sites.Whiskering.Preadditive
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pullback
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Equivariant
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The normal isomorphisms of the boundary orientation data

Let `o` be orientation data of a cell-like stratification `σ` of an implicit atlas with boundary
`𝒜` by `(S, ∂S)`, and `σ' = σ.boundaryStratification` the stratification of the boundary atlas
`𝒜.boundaryAtlas` on `∂X` by the boundary faces `∂S`. This file builds, for each `I` and each
boundary face `s`, the isomorphism that is to be condition 3 of the orientation data of `σ'`
with lines `o_s` (Pardon, Definition 6.1.6), and proves that it is `Γ_I`-equivariant.

Write `Y'` for the closed stratum of `s` of the regular locus `X'_I^reg` of the boundary atlas,
`Y = Y_I^s` for that of `X_I^reg`, `φ : Y' ≃ₜ Y` for `boundaryRegStratumIicHomeomorph I s`,
`ι' : Y' → X'_I^reg`, `ι : Y → X_I^reg` for the inclusions, `j : X'_I^reg → X_I^reg` for
`regLocusBoundaryAtlasInclusion I`, and `L = k ⊗ o_s`; then `ι' ≫ j = φ ≫ ι`.

* `Orientation.boundaryNormalIso o I s : Hom(L, ι'^* o_(X'_I^reg)) ≅ o_(Y')`: the sign
  `(-1)^(m_I)`, `m_I = ∑ α ∈ I, dim E_α`, as an automorphism of `L`; then the inverse of the
  comparison `regLocusOrientationSheafBoundaryIso k I : j^* o_(X_I^reg) ≅ o_(X'_I^reg)` and the
  identification `ι'^* j^* ≅ φ^* ι^*` of the square (`TopCat.Sheaf.pullbackCompIsoOfComm`),
  inside the twist; the twist moved past `φ^*`; `φ^*` of `o.normalIso I s`; and the inverse-image
  transport `φ^* o_Y ≅ o_(Y')` of orientation sheaves
  between manifolds with boundary, `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`
  in the namespace `TauCeti.IsManifoldBoundaryPair`.
* `Orientation.sheafComposeMapIso_boundarySignIso_hom_app`: the twist by `L` of the sign is the
  scalar `(-1)^(m_I)`, by `CategoryTheory.MonoidalClosed.pre_zsmul` and
  `CategoryTheory.sheafCompose_map_zsmul`.
* `Orientation.isHom_sheafComposeMapIso_boundarySignIso_hom_app`: the sign is equivariant for the
  twist by `L` with the trivial action of `Γ_I`.
* `Orientation.isHom_boundaryNormalIso_hom`: it is `Γ_I`-equivariant, for the equivariant
  structure `TauCeti.IsManifoldBoundaryPair.orientationSheafEquivariantStructure` of `o_(Y')`;
  through `TauCeti.IsManifoldBoundaryPair.isHom_comp_eqToHom_orientationSheaf_def_iff`, this is
  what the field `normalIso_isHom` of `Orientation` asks of `σ'`.

## The sign

The boundary maps of the orientation sheaves of the regular loci commute with the slice
comparisons only up to `(-1)^(dim E_(J∖I))`
(`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`, and
`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryIso`
for the comparison `regLocusOrientationSheafBoundaryIso` used here). The closed strata `Y'` and
`Y` are compared by the transport `boundaryRegStratumIicOrientationSheafIso` along a
homeomorphism. The field `normalIso_footprintMap` compares the data at `I` with those at
`J ⊇ I`; since `m_J = m_I + dim E_(J∖I)`, the factor `(-1)^(m_I)` chosen here enters it as
`(-1)^(m_I + m_J) = (-1)^(dim E_(J∖I))`, the sign of the slice square, which it is meant to
cancel. The field `normalIso_coboundary` compares the data at one `I` on both sides, so the factor
enters both sides alike there. Those two fields are not proved in this file.

Pardon's boundary lines are the graded lines `o_s ⊗ o_ℝ` (Definition 6.1.6), with a factor for
the normal direction of `∂X` in `X`. The lines of the library carry no parity, and the lines here
are the lines `o_s` themselves: the normal direction is accounted for by
`regLocusOrientationSheafBoundaryIso`, the transpose of the boundary map of the orientation sheaf
of `X_I^reg`. So the isomorphism here is Pardon's with the factor `o_ℝ` absorbed into that
comparison, up to the sign `(-1)^(m_I)` and the sign of moving `o_ℝ` past the twist by `o_s`. The
comparison of the finished boundary data with Pardon's and the plan's is not part of this file.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology TopCat SymplecticGeometry
  TensorProduct

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k]

namespace Orientation

variable (o : σ.Orientation k) (I : Finset A) (s : bdS)

/-- The automorphism `(-1)^(m_I)` of `k ⊗ o_s`, for `m_I = ∑ α ∈ I, dim E_α`: the sign of
`boundaryNormalIso`. -/
def boundarySignIso :
    ModuleCat.of k (k ⊗[ℤ] o.line s) ≅ ModuleCat.of k (k ⊗[ℤ] o.line s) :=
  -- the sign is its own inverse, so one computation gives both inverse laws
  have h : ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) • 𝟙 _) ≫
      ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) • 𝟙 _) =
        𝟙 (ModuleCat.of k (k ⊗[ℤ] o.line s)) := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, TauCeti.neg_one_pow_smul_neg_one_pow_smul,
      Category.comp_id]
  { hom := ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) • 𝟙 _)
    inv := ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) • 𝟙 _)
    hom_inv_id := h
    inv_hom_id := h }

theorem boundarySignIso_hom :
    (o.boundarySignIso I s).hom =
      ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) • 𝟙 _) :=
  (rfl)

theorem boundarySignIso_inv :
    (o.boundarySignIso I s).inv =
      ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) • 𝟙 _) :=
  (rfl)

/-- The sign `boundarySignIso`, as the twist of a sheaf by `k ⊗ o_s`, is the scalar
`(-1)^(m_I)`, for `m_I = ∑ α ∈ I, dim E_α`. -/
theorem sheafComposeMapIso_boundarySignIso_hom_app {Y : TopCat.{u}}
    (F : Y.Sheaf (ModuleCat.{u} k)) :
    (sheafComposeMapIso _ (G := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (G' := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (internalHom.mapIso (o.boundarySignIso I s).op)).hom.app F =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) • 𝟙 _ := by
  rw [Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom, boundarySignIso_hom,
    MonoidalClosed.pre_zsmul, sheafCompose_map_zsmul, pre_id, sheafCompose_id, NatTrans.app_zsmul,
    NatTrans.id_app]

open EquivariantStructure in
/-- The sign `boundarySignIso` is equivariant: for a `Γ_I`-equivariant sheaf `F` of `k`-modules,
precomposition with it is a morphism of equivariant sheaves from `Hom(k ⊗ o_s, F)`, the twist of
`F` by `k ⊗ o_s` with the trivial action, to itself. -/
theorem isHom_sheafComposeMapIso_boundarySignIso_hom_app {Y : TopCat.{u}}
    {ρ : ((α : I) → Γ α) →* (Y ≃ₜ Y)} {F : Y.Sheaf (ModuleCat.{u} k)}
    (e : EquivariantStructure ρ F) :
    IsHom (e.twist (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line s)))
      (e.twist (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line s)))
      ((sheafComposeMapIso _ (G := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (G' := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (internalHom.mapIso (o.boundarySignIso I s).op)).hom.app F) := by
  rw [Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom]
  exact isHom_twist_sheafCompose_map_pre_app e
    ((o.boundarySignIso I s).hom.hom.intertwiningMap_of_isIntertwiningMap
      (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line s))
      (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line s))
      fun _ _ ↦ by simp only [Representation.trivial_apply])

/-- **The normal isomorphisms of the boundary orientation data.** For orientation data `o` of `σ`,
a finite set `I` and a boundary face `s`, the isomorphism of sheaves of `k`-modules on the closed
stratum `Y'` of `s` of the regular locus `X'_I^reg` of the boundary atlas, from
`Hom(k ⊗ o_s, ι'^* o_(X'_I^reg))`, for the inclusion `ι' : Y' → X'_I^reg`, to the orientation
sheaf of `Y'`: the one that condition 3 asks of `σ.boundaryStratification` with the lines `o_s`.
It is `(-1)^(m_I)`, for `m_I = ∑ α ∈ I, dim E_α`, times the composite of

* inside the twist by `k ⊗ o_s`: the inverse of `ι'^*` of
  `regLocusOrientationSheafBoundaryIso k I : j^* o_(X_I^reg) ≅ o_(X'_I^reg)` and the
  identification `ι'^* j^* ≅ φ^* ι^*` of the square `ι' ≫ j = φ ≫ ι`, for
  `φ = boundaryRegStratumIicHomeomorph I s` and the inclusion `ι : Y_I^s → X_I^reg`
  (`TopCat.Sheaf.pullbackCompIsoOfComm`);
* the twist moved past `φ^*` (`TopCat.Sheaf.pullbackSheafComposeIso`);
* `φ^*` of `o.normalIso I s`;
* the transport `φ^* o_(Y_I^s) ≅ o_(Y')`,
  `TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`.

The sign is the precomposition with `boundarySignIso`; see the module docstring for why it is
needed. -/
def boundaryNormalIso :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)))).obj
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))) ≅
      (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k :=
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace I
  (sheafComposeMapIso _ (G := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
    (G' := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
    (internalHom.mapIso (o.boundarySignIso I s).op)).app _ ≪≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).mapIso
      ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)))).mapIso
          (𝒜.regLocusOrientationSheafBoundaryIso k I).symm ≪≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s)).app _) ≪≫
    ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
      (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).app
        _).symm ≪≫
    (Sheaf.pullback (ModuleCat.{u} k)
      (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).mapIso
      (o.normalIso I s) ≪≫
    IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
      (σ.isManifoldBoundaryPair_regStratumIic I s)
      (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s) rfl
      (σ.boundaryRegStratumIicHomeomorph I s)

theorem boundaryNormalIso_def :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    o.boundaryNormalIso I s =
      (sheafComposeMapIso _ (G := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (G' := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (internalHom.mapIso (o.boundarySignIso I s).op)).app _ ≪≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).mapIso
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              (σ.boundaryStratification.regStratumIic I s)))).mapIso
              (𝒜.regLocusOrientationSheafBoundaryIso k I).symm ≪≫
            (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
              (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s)).app _) ≪≫
        ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).app
            _).symm ≪≫
        (Sheaf.pullback (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).mapIso
          (o.normalIso I s) ≪≫
        IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ.isManifoldBoundaryPair_regStratumIic I s)
          (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s) rfl
          (σ.boundaryRegStratumIicHomeomorph I s) :=
  (rfl)

/-- The morphism of `boundaryNormalIso`, as the composite of the morphisms of its steps. -/
theorem boundaryNormalIso_hom :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    (o.boundaryNormalIso I s).hom =
      (sheafComposeMapIso _ (G := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (G' := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (internalHom.mapIso (o.boundarySignIso I s).op)).hom.app _ ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
          ((Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)))).map
              (𝒜.regLocusOrientationSheafBoundaryIso k I).inv ≫
            (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
              (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s)).hom.app _) ≫
        (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).inv.app
            _ ≫
        (Sheaf.pullback (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).map
          (o.normalIso I s).hom ≫
        (IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ.isManifoldBoundaryPair_regStratumIic I s)
          (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s) rfl
          (σ.boundaryRegStratumIicHomeomorph I s)).hom :=
  (rfl)

open EquivariantStructure in
/-- **The normal isomorphisms of the boundary orientation data are `Γ_I`-equivariant.** The
isomorphism `o.boundaryNormalIso I s` is a morphism of equivariant sheaves: from the restriction to
the closed stratum `Y'` of `s` of the boundary stratification of the equivariant structure of the
orientation sheaf of the regular locus of the boundary atlas at `I`, twisted by `k ⊗ o_s` with the
trivial action, to the equivariant structure of the orientation sheaf of `Y'` for the action of
`Γ_I` restricted from that regular locus. Through
`TauCeti.IsManifoldBoundaryPair.isHom_comp_eqToHom_orientationSheaf_def_iff`, this is the field
`normalIso_isHom` for the boundary data. -/
theorem isHom_boundaryNormalIso_hom :
    IsHom
      (((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusOrientationSheafEquivariantStructure
          k I).restrict (σ.boundaryStratification.regStratumIic I s)
          (σ.boundaryStratification.mapsTo_regLocusAct_regStratumIic I s)).twist
        (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line s)))
      ((σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I
          s).orientationSheafEquivariantStructure k
        (restrictAction (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I)
          (σ.boundaryStratification.regStratumIic I s)
          (σ.boundaryStratification.mapsTo_regLocusAct_regStratumIic I s)))
      (o.boundaryNormalIso I s).hom := by
  rw [← IsManifoldBoundaryPair.isHom_comp_eqToHom_orientationSheaf_def_iff]
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace I
  let := (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  set e' := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusOrientationSheafEquivariantStructure
    k I
  set eX := 𝒜.regLocusOrientationSheafEquivariantStructure k I
  have hY' := σ.boundaryStratification.mapsTo_regLocusAct_regStratumIic I s
  have hY := σ.mapsTo_regLocusAct_regStratumIic I s
  have hφ := σ.boundaryRegStratumIicHomeomorph_restrictAction I s
  -- the sign
  have h1 := o.isHom_sheafComposeMapIso_boundarySignIso_hom_app I s (e'.restrict _ hY')
  -- the comparison of the orientation sheaves of the regular loci
  have h2 := (IsHom.inv (φ := 𝒜.regLocusOrientationSheafBoundaryIso k I)
    (𝒜.isHom_regLocusOrientationSheafBoundaryIso_hom k I)).pullback _
    (ofHom_subtypeVal_restrictAction
      (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)) _ _ hY')
  -- `ι'^* j^* ≅ (φ ≫ ι)^* ≅ φ^* ι^*`
  have h3 := IsHom.pullbackCompIsoOfComm_hom_app (e'' := eX) (πf := MonoidHom.id _)
    (πg := MonoidHom.id _) (πf' := MonoidHom.id _) (πg' := MonoidHom.id _)
    (ofHom_subtypeVal_restrictAction
      (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)) _ _ hY')
    (𝒜.regLocusBoundaryAtlasInclusion_act I) hφ
    (ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regLocus I)) _ _ hY)
    (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s) rfl
  simp only [comap_id] at h3
  -- the twist moved past `φ^*`
  have h4 := IsHom.pullbackSheafComposeIso_inv_app_twist (eX.restrict _ hY)
    (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line s))
    (f := (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom) hφ
  have h5 := (o.normalIso_isHom I s).pullback
    (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom hφ
  -- the transport of the orientation sheaves of the closed strata
  have h6 :=
    IsManifoldBoundaryPair.isHom_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
    k (σ.isManifoldBoundaryPair_regStratumIic I s)
    (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s) rfl _ _ (MonoidHom.id _) _
    hφ
  simp only [comap_id] at h6
  simp only [EquivariantStructure.restrict_def] at h1 h3 h4 h5
  have key := h1.comp (((h2.comp h3).twist _).comp (h4.comp (h5.comp h6)))
  rw [EquivariantStructure.restrict_def]
  convert key using 1
  rw [boundaryNormalIso_hom]
  simp only [Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification
