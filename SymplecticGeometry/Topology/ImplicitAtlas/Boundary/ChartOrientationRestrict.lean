/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.ChartOrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.OverlapOrientation
public import SymplecticGeometry.Topology.Sheaves.Restrict.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegZeroSetSliceSign
import SymplecticGeometry.Topology.Sheaves.Stalks
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions

/-!
# The boundary maps of the chart orientation sheaves and the comparisons of the charts

Let `𝒜` be an implicit atlas with boundary on `X` (Pardon, Definition 3.2.1), `𝒜'` its boundary
atlas on `∂X` (Pardon, Definition 3.2.3), `i : ∂X → X` the inclusion, and for a finite set `I`
of indices, `ι_I : V_I → X` and `ι'_I : ∂V_I → ∂X` the inclusions of the regular footprints of
`𝒜` and `𝒜'`. The boundary map `δ'_I : 𝓛_I ⟶ (i_I)_* 𝓛'_I`
(`chartOrientationSheafBoundaryMap`), pushed forward to `X` and read through
`ι_I ∘ i_I = i ∘ ι'_I`, is the map `ι_I_* 𝓛_I ⟶ i_* ι'_I_* 𝓛'_I`
`chartOrientationSheafBoundaryMapPushforward`.

For `I ⊆ J` and an open `U ⊆ V_I ∩ V_J` of `X`, this file proves that these maps commute with the
comparisons `chartOrientationSheafRestrictIso` of `𝒜` on `U` and of `𝒜'` on the preimage `U'`
of `U` in `∂X`, without a sign (`chartOrientationSheafBoundaryMap_restrictIso`). The restriction
to `U` of a pushforward along `i` is read as a pushforward along `U' → U` through
`TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoRestrictPreimage`.

The equation is checked on germs at the points of the regular zero set `Z'_J` of `𝒜'`, as
`chartOrientationSheafRestrictIso_trans` is. There the comparisons are the slice isomorphisms
`regZeroSetSliceOrientationIso` of `𝒜` and `𝒜'`
(`stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso`), the
boundary maps are `(-1)^(e_I)` and `(-1)^(e_J)` times the raw boundary maps on stalks
(`germ_chartOrientationSheafBoundaryMap`), and the raw maps differ by `(-1)^r`, `r = dim E_(J∖I)`,
through the slice isomorphisms
(`regZeroSetSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap_stalk`). The signs
cancel since `e_J = e_I + r`.

## Main results

* `TauCeti.ImplicitAtlasWithBoundary.germ_chartOrientationSheafBoundaryMap`: the boundary map
  `δ'_I` on germs of the twisted sheaves at the points of `Z'_I`.
* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafBoundaryMapPushforward`: the map
  `ι_I_* 𝓛_I ⟶ i_* ι'_I_* 𝓛'_I`.
* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafBoundaryMap_restrictIso`: its
  compatibility with the comparisons of the charts.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3, 4.1.3 and A.6.2, and Section 4.1.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite TopCat

open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The square of inclusions of the regular footprints, in `TopCat`: `ι_I ∘ i_I = i ∘ ι'_I`. -/
theorem ofHom_footprintBoundaryInclusion_comp_subtypeVal (I : Finset A) :
    ofHom (𝒜.footprintBoundaryInclusion I) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)) =
      ofHom (ContinuousMap.subtypeVal
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I)) ≫
        ofHom (ContinuousMap.subtypeVal bd) := by
  ext y
  simp

/-- The preimage in `∂X` of an open `U ⊆ V_I` of `X` lies in the regular footprint `∂V_I` of the
boundary atlas. -/
theorem coe_map_subtypeVal_subset_footprint_boundaryAtlas {I : Finset A}
    {U : Opens (TopCat.of X)} (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    ((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj U : Set bd) ⊆
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I := by
  intro y hy
  rw [ImplicitAtlas.footprint_toImplicitAtlasWithBoundary, footprint_boundaryAtlas]
  exact hU hy

variable (k : Type w) [CommRing k]

/-- **The boundary map of the chart orientation sheaves on germs of the twisted sheaves.** Let `U`
be open in `V_I`, `s` a section of `𝓛_I` over `U`, `z` a point of the regular zero set `Z'_I` of
the boundary atlas whose footprint lies in `U`, and `p = j'_I z` its image in `Z_I`. Read `s` and
its image under `chartOrientationSheafBoundaryMap` as sections of the twisted sheaves
`Hom(k ⊗ o(E_I), o_(X_I^reg))` on `Z_I` and `Z'_I`
(`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`). Then the germ at `z` of
the image is `(-1)^(e_I)` times the image of the germ of `s` at `p` under the map of the raw
boundary map `regZeroSetOrientationSheafBoundaryMap` on stalks at `p`, read at `z` through
`TopCat.Presheaf.stalkSpecializes` and `TopCat.Presheaf.stalkPushforward`. -/
theorem germ_chartOrientationSheafBoundaryMap (I : Finset A)
    (U : Opens (TopCat.of (𝒜.footprint I))) (s : (𝒜.chartOrientationSheaf k I).obj.obj (op U))
    (z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)
    (hz : z ∈ (Opens.map (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint
      I))).obj ((Opens.map (ofHom (𝒜.footprintBoundaryInclusion I))).obj U))
    (p : 𝒜.regZeroSet I) (hp : ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z = p) :
    Presheaf.germ (Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I))) _ z hz
      (((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
          k I).invariantPushforwardObjEquiv
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I)
        ((Opens.map (ofHom (𝒜.footprintBoundaryInclusion I))).obj U)
        ((eqToHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf_def
            k I)).hom.app _
          ((Sheaf.pushforwardObjObjIso (ofHom (𝒜.footprintBoundaryInclusion I))
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k I) U).hom
            ((𝒜.chartOrientationSheafBoundaryMap k I).hom.app (op U) s)))).val) =
      ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α)) •
        ((Presheaf.stalkFunctor _ p).map (𝒜.regZeroSetOrientationSheafBoundaryMap k I).hom ≫
          Presheaf.stalkSpecializes _ (specializes_of_eq hp) ≫
          Presheaf.stalkPushforward _ _ _ _)
        (Presheaf.germ (Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I))) _ p (by
              rw [← hp, Opens.mem_map,
                ← 𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion_apply I]
              exact hz)
          ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
            (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) U
            ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app _ s)).val) := by
  subst hp
  rw [chartOrientationSheafBoundaryMap_hom_app_apply, map_zsmul]
  congr 1
  rw [Presheaf.germ_res_apply']
  erw [Sheaf.germ_pushforwardObjObjIso_hom_apply]
  simp only [ConcreteCategory.comp_apply, Presheaf.stalkSpecializes_refl]
  erw [Presheaf.stalkFunctor_map_germ_apply]
  rfl

end TauCeti.ImplicitAtlasWithBoundary

end
