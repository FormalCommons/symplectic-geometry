/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.RegStratumComap
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pullback
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Equivariant

/-!
# The isomorphisms of condition 3 of a cell-like stratification with its poset changed

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a poset `S`, `o`
orientation data of `σ` over `k` (`CellLikeStratification.Orientation`), `e : S' ≃o S` an order
isomorphism, and `σ.comap e hdim hbdS` the stratification of the same atlas by `S'`
(`CellLike/Comap.lean`). For a finite `I ⊆ A` and `s' : S'`, write `Y'_I^s'` for the closed
stratum of `s'` of `σ.comap e hdim hbdS` in the regular locus `X_I^reg`; it is the closed stratum
`Y_I^(e s')` of `σ`, but only as an equality of subsets of `X_I^reg`
(`regStratumIic_comap`). This file builds, from `o.normalIso I (e s')`, the isomorphism of
condition 3 of the orientation data of `σ.comap e hdim hbdS` with lines `o.line ∘ e`:

* `CellLikeStratification.Orientation.comapNormalIso o e hdim hbdS I s'`: the isomorphism
  `Hom(k ⊗ o_(e s'), j'^* o_(X_I^reg)) ≅ o_(Y'_I^s')`, for the inclusion `j' : Y'_I^s' → X_I^reg`.
  Write `φ : Y'_I^s' ≃ₜ Y_I^(e s')` for `comapRegStratumIicHomeomorph e hdim hbdS I s'` and `j` for
  the inclusion of `Y_I^(e s')`, so that `φ ≫ j = j'`
  (`isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal`); every pullback along `φ`
  below is along the morphism `(TopCat.isoOfHomeo φ).hom`. It is, inside the twist by
  `k ⊗ o_(e s')`, the identification `j'^* ≅ φ^* j^*` of Tau Ceti's
  `TopCat.Sheaf.pullbackCompIsoOfEq`; the move of the twist into the pullback along `φ`
  (`TopCat.Sheaf.pullbackSheafComposeIso`); `φ^*` of `o.normalIso I (e s')`; and last the
  comparison `comapRegStratumIicOrientationSheafIso e hdim hbdS I k s'` of the orientation sheaves
  of the closed strata (`comapNormalIso_hom`).
* `isHom_comapNormalIso_hom`: `comapNormalIso` is `∏_(α ∈ I) Γ_α`-equivariant, as the field
  `normalIso_isHom` asks of orientation data of `σ.comap e hdim hbdS`. Each step is equivariant:
  the first by `SymplecticGeometry.EquivariantStructure.IsHom.pullbackCompIsoOfEq_inv_app_of_eq`,
  the second by
  `SymplecticGeometry.EquivariantStructure.IsHom.pullbackSheafComposeIso_inv_app_twist`, the third
  by `normalIso_isHom` of `o` at `e s'`, and the last by
  `isHom_comapRegStratumIicOrientationSheafIso_hom`.

The construction and its proof follow `Orientation.relabelNormalIso` and
`Orientation.isHom_relabelNormalIso_hom` (`CellLike/Orientation/Relabel/NormalIso.lean`) for the
relabelled stratification. Since the atlas does not change, the comparison of the orientation
sheaves of the regular loci drops out, and the square of the inclusions there becomes the equality
`φ ≫ j = j'`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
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
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S S' : Type*} [Preorder S] [Preorder S']
  {dim : S → ℤ} {dim' : S' → ℤ} {bdS : LowerSet S} {bdS' : LowerSet S'}
  {σ : 𝒜.CellLikeStratification S dim bdS} {k : Type u} [CommRing k]
  (e : S' ≃o S) (hdim : ∀ s', dim (e s') = dim' s') (hbdS : e ⁻¹' (bdS : Set S) = bdS')

namespace Orientation

variable (o : σ.Orientation k) (I : Finset A) (s' : S')

/-- **The isomorphisms of condition 3 of a stratification with its poset changed.** For
orientation data `o` of `σ`, the isomorphism `Hom(k ⊗ o_(e s'), j'^* o_(X_I^reg)) ≅ o_(Y'_I^s')`
on the closed stratum `Y'_I^s'` of `s'` of `σ.comap e hdim hbdS` at `I`, for the inclusion `j'` of
`Y'_I^s'` in the regular locus `X_I^reg`: the pullback along
`φ = comapRegStratumIicHomeomorph e hdim hbdS I s' : Y'_I^s' ≃ₜ Y_I^(e s')` of
`o.normalIso I (e s')`, composed on the source with the identification `j'^* ≅ φ^* j^*`, for the
inclusion `j` of `Y_I^(e s')`, moved past the twist, and on the target with the comparison
`comapRegStratumIicOrientationSheafIso e hdim hbdS I k s'` of the orientation sheaves of the
closed strata. -/
def comapNormalIso :
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line (e s'))))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal ((σ.comap e hdim hbdS).regStratumIic I s')))).obj
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≅
      ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic I s').orientationSheaf k :=
  letI := 𝒜.regLocusChartedSpace I
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line (e s'))))).mapIso
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS I
            s')).symm.app
        (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≪≫
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line (e s'))))
        (isoOfHomeo (X := of _) (Y := of _)
          (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom).symm.app _ ≪≫
    (Sheaf.pullback (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _)
          (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom).mapIso
        (o.normalIso I (e s')) ≪≫
    σ.comapRegStratumIicOrientationSheafIso e hdim hbdS I k s'

/-- `comapNormalIso` is the composite of its steps: inside the twist by `k ⊗ o_(e s')`, the
inverse of the identification `TopCat.Sheaf.pullbackCompIsoOfEq` of the pullbacks along the two
sides of `isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal`; the move of the
twist into the pullback along `comapRegStratumIicHomeomorph e hdim hbdS I s'`; the pullback of
`o.normalIso I (e s')`; and `comapRegStratumIicOrientationSheafIso`. -/
theorem comapNormalIso_hom :
    letI := 𝒜.regLocusChartedSpace I
    (o.comapNormalIso e hdim hbdS I s').hom =
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line (e s'))))).map
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS I
                s')).inv.app
            (orientationSheaf k (𝒜.regLocus I)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≫
        (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line (e s'))))
            (isoOfHomeo (X := of _) (Y := of _)
              (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _)
              (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom).map
            (o.normalIso I (e s')).hom ≫
        (σ.comapRegStratumIicOrientationSheafIso e hdim hbdS I k s').hom :=
  (rfl)

/-- **The isomorphisms of condition 3 of a stratification with its poset changed are
equivariant.** `o.comapNormalIso e hdim hbdS I s'` is `∏_(α ∈ I) Γ_α`-equivariant, as the field
`normalIso_isHom` asks of orientation data of `σ.comap e hdim hbdS`: from the restriction to
`Y'_I^s'` of the equivariant structure of the orientation sheaf of the regular locus `X_I^reg`,
twisted by `k ⊗ o_(e s')` with the trivial action, to the equivariant structure of the orientation
sheaf of `Y'_I^s'`. -/
theorem isHom_comapNormalIso_hom :
    letI := ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic I s').chartedSpace
    EquivariantStructure.IsHom
      (((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict
          ((σ.comap e hdim hbdS).regStratumIic I s')
          ((σ.comap e hdim hbdS).mapsTo_regLocusAct_regStratumIic I s')).twist
        (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line (e s'))))
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
          ((σ.comap e hdim hbdS).regStratumIic I s')
          ((σ.comap e hdim hbdS).mapsTo_regLocusAct_regStratumIic I s')))
      ((o.comapNormalIso e hdim hbdS I s').hom ≫
        eqToHom (((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic I
          s').orientationSheaf_def k)) := by
  let := 𝒜.regLocusChartedSpace I
  rw [IsManifoldBoundaryPair.isHom_comp_eqToHom_orientationSheaf_def_iff]
  have hY' := (σ.comap e hdim hbdS).mapsTo_regLocusAct_regStratumIic I s'
  have hY := σ.mapsTo_regLocusAct_regStratumIic I (e s')
  have hφ := σ.comapRegStratumIicHomeomorph_restrictAction e hdim hbdS I s'
  set eX := 𝒜.regLocusOrientationSheafEquivariantStructure k I
  set τ := Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line (e s'))
  -- the identification `j'^* ≅ φ^* j^*` of the pullbacks along the two sides of `φ ≫ j = j'`,
  -- with the identity group homs
  have h1 := (IsHom.pullbackCompIsoOfEq_inv_app_of_eq (π := MonoidHom.id _)
    (π' := MonoidHom.id _) (e'' := eX) hφ
    (ofHom_subtypeVal_restrictAction (Y := of (𝒜.regLocus I)) (𝒜.regLocusAct I) _ hY)
    (ofHom_subtypeVal_restrictAction (Y := of (𝒜.regLocus I)) (𝒜.regLocusAct I) _ hY')
    (σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS I
      s')).twist τ
  simp only [MonoidHom.id_comp, comap_id] at h1
  -- the move of the twist into the pullback along `φ`
  have h2 := IsHom.pullbackSheafComposeIso_inv_app_twist (eX.restrict _ hY) τ
    (f := (isoOfHomeo (X := of _) (Y := of _)
      (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom) hφ
  -- the pullback along `φ` of `o.normalIso I (e s')`
  have h3 := ((IsManifoldBoundaryPair.isHom_comp_eqToHom_orientationSheaf_def_iff k _ _).1
    (o.normalIso_isHom I (e s'))).pullback
    (isoOfHomeo (X := of _) (Y := of _) (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom hφ
  have h234 :=
    h2.comp (h3.comp (σ.isHom_comapRegStratumIicOrientationSheafIso_hom e hdim hbdS I k s'))
  -- `h1` has the restrictions in the form of `EquivariantStructure.restrict_def`
  rw [EquivariantStructure.restrict_def] at h234
  rw [comapNormalIso_hom, EquivariantStructure.restrict_def]
  exact h1.comp h234

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
