/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.RegStratumRelabel
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.Orientation
import SymplecticGeometry.RepresentationTheory.Trivial
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pullback
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Equivariant

/-!
# The isomorphisms of condition 3 of a relabelled cell-like stratification

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` indexed by `A`, `o`
orientation data of `σ` over `k` (`CellLikeStratification.Orientation`), `f : A' ↪ A` an
embedding whose footprints cover `X`, and `σ.relabel f hf` the relabelled stratification of
`𝒜.relabel f hf`. For a finite `I ⊆ A'`, write `X'_I^reg` for the regular locus of the
relabelled atlas at `I` and `Y'_I^s` for its closed stratum of `s`; as spaces they are
`X_(f I)^reg` and `Y_(f I)^s`, but with charts of their own. This file builds, from
`o.normalIso (I.map f) s`, the isomorphism of condition 3 of the relabelled data:

* `CellLikeStratification.Orientation.relabelNormalIso o f hf I s`: the isomorphism
  `Hom(k ⊗ o_s, j'^* o_(X'_I^reg)) ≅ o_(Y'_I^s)`, for the inclusion `j' : Y'_I^s → X'_I^reg`. Write
  `φ : Y'_I^s ≃ₜ Y_(f I)^s` for `relabelRegStratumIicHomeomorph f hf I s`,
  `ι : X'_I^reg → X_(f I)^reg` for the identity of the regular loci and `j` for the inclusion of
  `Y_(f I)^s`; every pullback along `φ` below, the square's included, is along the morphism
  `(TopCat.isoOfHomeo φ).hom`. It is
  `j'^*` of the inverse of `regLocusRelabelOrientationIso` and the identification
  `j'^* ι^* ≅ φ^* j^*` of the square
  `ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel`,
  both inside the twist by `k ⊗ o_s`; the move of the twist into the pullback along `φ`
  (`TopCat.Sheaf.pullbackSheafComposeIso`); `φ^*` of `o.normalIso (I.map f) s`; and last the
  comparison `relabelRegStratumIicOrientationSheafIso k f hf I s` of the orientation sheaves of the
  closed strata (`relabelNormalIso_hom`).
* `isHom_relabelNormalIso_hom`: `relabelNormalIso` is `∏_(α ∈ I) Γ_(f α)`-equivariant, as the
  field `normalIso_isHom` asks of the relabelled data. Each step is equivariant, along the
  relabelling `MulEquiv.piFinsetMap Γ f I` of the groups: the first by
  `isHom_regLocusRelabelOrientationIso_hom`, the second by
  `SymplecticGeometry.EquivariantStructure.IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm`,
  the third by
  `SymplecticGeometry.EquivariantStructure.IsHom.pullbackSheafComposeIso_inv_app_twist`,
  the fourth by `normalIso_isHom` of `o` at `f I`, and the last by
  `isHom_relabelRegStratumIicOrientationSheafIso_hom`. The trivial action on `k ⊗ o_s` stays
  trivial under the restriction along `MulEquiv.piFinsetMap Γ f I`.

The construction follows that of `Orientation.restrictNormalIso` for the restriction to a closed
stratum (`CellLike/Orientation/Basic.lean`), with pullbacks in place of pushforwards, as the
comparisons of `CellLike/RegStratumRelabel.lean` are.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §5.2 (subatlases)
  and §6.1 (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set TopCat SymplecticGeometry
  TensorProduct EquivariantStructure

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
  {k : Type u} [CommRing k] {A' : Type u} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

namespace Orientation

variable (o : σ.Orientation k) (I : Finset A') (s : S)

/-- **The isomorphisms of condition 3 of a relabelled stratification.** For orientation data `o`
of `σ`, the isomorphism `Hom(k ⊗ o_s, j'^* o_(X'_I^reg)) ≅ o_(Y'_I^s)` on the closed stratum
`Y'_I^s` of `s` of `σ.relabel f hf` at `I`, for the inclusion `j'` of `Y'_I^s` in the regular
locus `X'_I^reg` of `𝒜.relabel f hf` at `I`: the pullback along
`φ = relabelRegStratumIicHomeomorph f hf I s : Y'_I^s ≃ₜ Y_(f I)^s` of `o.normalIso (I.map f) s`,
composed on the source with the inverse of the comparison `regLocusRelabelOrientationIso` of the
orientation sheaves of the regular loci, restricted to `Y'_I^s` and moved past the twist, and on
the target with the comparison `relabelRegStratumIicOrientationSheafIso k f hf I s` of the
orientation sheaves of the closed strata. -/
def relabelNormalIso :
    letI := (𝒜.relabel f hf).regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic I s)))).obj
          (orientationSheaf k ((𝒜.relabel f hf).regLocus I)
            (modelWithCornersHalfSpaceOrSelf ((𝒜.relabel f hf).regLocusDim I)))) ≅
      ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k :=
  letI := (𝒜.relabel f hf).regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace (I.map f)
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).mapIso
      ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic I s)))).mapIso
          (𝒜.regLocusRelabelOrientationIso f hf k I).symm ≪≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf I s)).app
          (orientationSheaf k (𝒜.regLocus (I.map f))
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f))))) ≪≫
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (isoOfHomeo (X := of _) (Y := of _)
          (σ.relabelRegStratumIicHomeomorph f hf I s)).hom).symm.app _ ≪≫
    (Sheaf.pullback (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.relabelRegStratumIicHomeomorph f hf I s)).hom).mapIso
        (o.normalIso (I.map f) s) ≪≫
    σ.relabelRegStratumIicOrientationSheafIso k f hf I s

/-- `relabelNormalIso` is the composite of its steps: inside the twist by `k ⊗ o_s`, the
restriction to `Y'_I^s` of the inverse of `regLocusRelabelOrientationIso` and the identification
of the pullbacks around the square `ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel`;
the move of the twist into the pullback along `relabelRegStratumIicHomeomorph f hf I s`; the
pullback of `o.normalIso (I.map f) s`; and `relabelRegStratumIicOrientationSheafIso`. -/
theorem relabelNormalIso_hom :
    letI := (𝒜.relabel f hf).regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace (I.map f)
    (o.relabelNormalIso f hf I s).hom =
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
          ((Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic I s)))).map
              (𝒜.regLocusRelabelOrientationIso f hf k I).inv ≫
            (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
              (σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf I s)).hom.app
              (orientationSheaf k (𝒜.regLocus (I.map f))
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f))))) ≫
        (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (isoOfHomeo (X := of _) (Y := of _)
              (σ.relabelRegStratumIicHomeomorph f hf I s)).hom).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _)
              (σ.relabelRegStratumIicHomeomorph f hf I s)).hom).map
            (o.normalIso (I.map f) s).hom ≫
        (σ.relabelRegStratumIicOrientationSheafIso k f hf I s).hom :=
  (rfl)

/-- **The isomorphisms of condition 3 of a relabelled stratification are equivariant.**
`o.relabelNormalIso f hf I s` is `∏_(α ∈ I) Γ_(f α)`-equivariant, as the field `normalIso_isHom`
asks of orientation data of `σ.relabel f hf`: from the restriction to `Y'_I^s` of the equivariant
structure of the orientation sheaf of the regular locus of `𝒜.relabel f hf` at `I`, twisted by
`k ⊗ o_s` with the trivial action, to the equivariant structure of the orientation sheaf of
`Y'_I^s`. -/
theorem isHom_relabelNormalIso_hom :
    letI := ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic I s).chartedSpace
    EquivariantStructure.IsHom
      ((((𝒜.relabel f hf).regLocusOrientationSheafEquivariantStructure k I).restrict
          ((σ.relabel f hf).regStratumIic I s)
          ((σ.relabel f hf).mapsTo_regLocusAct_regStratumIic I s)).twist
        (Representation.trivial k ((α : I) → Γ (f α)) (k ⊗[ℤ] o.line s)))
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of ((𝒜.relabel f hf).regLocus I))
          ((𝒜.relabel f hf).regLocusAct I) ((σ.relabel f hf).regStratumIic I s)
          ((σ.relabel f hf).mapsTo_regLocusAct_regStratumIic I s)))
      ((o.relabelNormalIso f hf I s).hom ≫
        eqToHom (((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def
          k)) := by
  let := (𝒜.relabel f hf).regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace (I.map f)
  rw [IsManifoldBoundaryPair.isHom_comp_eqToHom_orientationSheaf_def_iff]
  have hY' := (σ.relabel f hf).mapsTo_regLocusAct_regStratumIic I s
  have hY := σ.mapsTo_regLocusAct_regStratumIic (I.map f) s
  have hφ := σ.relabelRegStratumIicHomeomorph_restrictAction f hf I s
  set eX := 𝒜.regLocusOrientationSheafEquivariantStructure k (I.map f)
  set π := (MulEquiv.piFinsetMap Γ f I).toMonoidHom
  set τ := Representation.trivial k ((α : I) → Γ (f α)) (k ⊗[ℤ] o.line s)
  -- the inverse of the comparison of the regular loci, restricted to `Y'_I^s`
  have h1 := ((IsHom.inv (φ := 𝒜.regLocusRelabelOrientationIso f hf k I)
    (𝒜.isHom_regLocusRelabelOrientationIso_hom f hf k I)).restrict _ hY').twist τ
  -- the identification of the pullbacks around the square of the closed strata
  have h2 := (IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm (π := π)
    (𝒜.setCongr_regLocus_relabel_regLocusAct f hf I) eX hY' hY
    (σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf I s)).twist τ
  -- the move of the twist into the pullback along `φ`
  have h3 := IsHom.pullbackSheafComposeIso_inv_app_twist ((eX.restrict _ hY).comap π) τ
    (f := (isoOfHomeo (X := of _) (Y := of _) (σ.relabelRegStratumIicHomeomorph f hf I s)).hom)
    hφ
  -- the pullback along `φ` of `o.normalIso (I.map f) s`, with the trivial action on `k ⊗ o_s`
  have h4 := (((IsManifoldBoundaryPair.isHom_comp_eqToHom_orientationSheaf_def_iff k _ _).1
    (o.normalIso_isHom (I.map f) s)).comap π).pullback
    (isoOfHomeo (X := of _) (Y := of _) (σ.relabelRegStratumIicHomeomorph f hf I s)).hom hφ
  rw [comap_twist, Representation.trivial_comp] at h4
  have key := (h1.comp h2).comp
    (h3.comp (h4.comp (σ.isHom_relabelRegStratumIicOrientationSheafIso_hom k f hf I s)))
  rw [← Functor.map_comp] at key
  rw [relabelNormalIso_hom]
  exact key

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
