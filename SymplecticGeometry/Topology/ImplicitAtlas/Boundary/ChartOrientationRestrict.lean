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
import TauCeti.CategoryTheory.ConcreteCategory.Basic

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
/-- **The boundary map of the chart orientation sheaves, pushed forward to `X`**: the map
`ι_I_* 𝓛_I ⟶ i_* ι'_I_* 𝓛'_I` that is `ι_I_*` of `chartOrientationSheafBoundaryMap`, read through
the square `ι_I ∘ i_I = i ∘ ι'_I` of inclusions of the regular footprints
(`TopCat.Sheaf.pushforwardCompPushforwardIso`). -/
def chartOrientationSheafBoundaryMapPushforward (I : Finset A) :
    (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I) ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal bd))).obj
        ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I)))).obj
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k I)) :=
  (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).map
      (𝒜.chartOrientationSheafBoundaryMap k I) ≫
    (Sheaf.pushforwardCompPushforwardIso _
      (𝒜.ofHom_footprintBoundaryInclusion_comp_subtypeVal I)).hom.app _

theorem chartOrientationSheafBoundaryMapPushforward_def (I : Finset A) :
    𝒜.chartOrientationSheafBoundaryMapPushforward k I =
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).map
          (𝒜.chartOrientationSheafBoundaryMap k I) ≫
        (Sheaf.pushforwardCompPushforwardIso _
          (𝒜.ofHom_footprintBoundaryInclusion_comp_subtypeVal I)).hom.app _ :=
  (rfl)

/-- The germ of a section of `𝓛_I`, read as a section of the twisted sheaf on `Z_I`, does not
change under the restriction along an equality of opens of `V_I`. -/
private theorem germ_invariantPushforwardObjEquiv_map_eqToHom (I : Finset A)
    {V V' : Opens (TopCat.of (𝒜.footprint I))} (e : V = V')
    (t : (𝒜.chartOrientationSheaf k I).obj.obj (op V')) (z : 𝒜.regZeroSet I)
    (hz : z ∈ (Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj V) :
    Presheaf.germ (Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))) _ z hz
      ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
        (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) V
        ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app _
          ((𝒜.chartOrientationSheaf k I).obj.map (eqToHom e).op t))).val =
      Presheaf.germ (Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I))) _ z (e ▸ hz)
        ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
          (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) V'
          ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app _ t)).val := by
  subst e
  simp

/-- For an open `D` of an open `U` of `X`, the preimage in `∂V_I` of the image of the preimage of
`D` in `∂X` is the preimage under `i_I` of the preimage of the image of `D` in `V_I`. -/
private theorem map_functor_obj_map_eq_map_map_functor_obj (I : Finset A)
    (U : Opens (TopCat.of X)) (D : Opens U) :
    (Opens.map (ofHom (ContinuousMap.subtypeVal
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I)))).obj
      (((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj
          U).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
        ((Opens.map (U.ofHomRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd)))).obj D)) =
      (Opens.map (ofHom (𝒜.footprintBoundaryInclusion I))).obj
        ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)) := by
  ext v
  constructor
  · rintro ⟨a, ha, hav⟩
    exact ⟨_, ha,
      (congrArg Subtype.val hav).trans (𝒜.coe_footprintBoundaryInclusion_apply I v).symm⟩
  · rintro ⟨⟨b, hbU⟩, hb, hbv⟩
    have hbv' : b = ((v : bd) : X) := hbv.trans (𝒜.coe_footprintBoundaryInclusion_apply I v)
    subst hbv'
    exact ⟨⟨(v : bd), hbU⟩, hb, rfl⟩

/-- The restriction to `U` of `chartOrientationSheafBoundaryMapPushforward`, read through
`TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoRestrictPreimage`, on a section over an
open `D` of `U`: it is the image of the section under `chartOrientationSheafBoundaryMap`,
restricted along `map_functor_obj_map_eq_map_map_functor_obj`. -/
private theorem pushforwardCompSheafRestrictIsoRestrictPreimage_sheafRestrict_map_apply
    (I : Finset A) (U : Opens (TopCat.of X)) (D : Opens U)
    (s : (U.sheafRestrict.obj ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
      (𝒜.footprint I)))).obj (𝒜.chartOrientationSheaf k I))).obj.obj (op D)) :
    eqToHom (Sheaf.pushforward_obj_obj_obj (ofHom (ContinuousMap.subtypeVal
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I)))
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k I) _)
      (eqToHom (((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj
          U).sheafRestrict_obj_obj_obj' ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I)))).obj
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k I))
          ((Opens.map (U.ofHomRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd)))).obj D))
        (((Opens.pushforwardCompSheafRestrictIsoRestrictPreimage
          (ofHom (ContinuousMap.subtypeVal bd)) U (ModuleCat.{w} k)).hom.app _).hom.app (op D)
          ((U.sheafRestrict.map (𝒜.chartOrientationSheafBoundaryMapPushforward k I)).hom.app
            (op D) s))) =
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k I).obj.map
        (eqToHom (𝒜.map_functor_obj_map_eq_map_map_functor_obj I U D)).op
        ((Sheaf.pushforwardObjObjIso (ofHom (𝒜.footprintBoundaryInclusion I))
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k I) _).hom
          ((𝒜.chartOrientationSheafBoundaryMap k I).hom.app _
            (eqToHom (Sheaf.pushforward_obj_obj_obj
                (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
                (𝒜.chartOrientationSheaf k I) (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D))
              (eqToHom (U.sheafRestrict_obj_obj_obj' ((Sheaf.pushforward _
                (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
                  (𝒜.chartOrientationSheaf k I)) D) s)))) := by
  rw [Opens.pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app,
    chartOrientationSheafBoundaryMapPushforward_def, Functor.map_comp]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Sheaf.pushforwardCompPushforwardIso_hom_app, eqToHom_map,
    Sheaf.pushforwardObjObjIso_hom_def, ObjectProperty.eqToHom_hom,
    eqToHom_app]
  have hE : ((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj
      U).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
        ((Opens.map (U.ofHomRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd)))).obj D) =
      (Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj
        (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D) := by
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ha, rfl⟩
    · rintro ⟨⟨b, hbU⟩, hb, hbv⟩
      change b = (v : X) at hbv
      subst hbv
      exact ⟨⟨v, hbU⟩, hb, rfl⟩
  rw [show (homOfLE _ : _ ⟶ _) = eqToHom hE from Subsingleton.elim _ _, eqToHom_op, eqToHom_op,
    eqToHom_map, eqToHom_map]
  -- the remaining maps are transports along equalities of the sections of `𝓛'_I` over equal opens
  apply eq_of_heq
  refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
  refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
  refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
  refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
  refine HEq.trans ?_ (TauCeti.eqToHom_apply_heq _ _).symm
  exact heq_of_eq (ConcreteCategory.id_apply _).symm

/-- **The boundary maps of the chart orientation sheaves commute with the comparisons of the
charts.** Let `I ⊆ J`, `U` an open of `X` inside `V_I ∩ V_J`, and `U'` its preimage in `∂X`, which
lies in `∂V_I ∩ ∂V_J`. On `U`, the restriction of the boundary map
`chartOrientationSheafBoundaryMapPushforward` at `I`, read as a map into the pushforward along
`U' → U` of the restriction to `U'` of `ι'_I_* 𝓛'_I`
(`TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoRestrictPreimage`), followed by the
pushforward of the comparison `chartOrientationSheafRestrictIso` of the boundary atlas on `U'`,
is the comparison `chartOrientationSheafRestrictIso` of `𝒜` on `U` followed by the restriction of
the boundary map at `J`, read in the same way. There is no sign: the signs `(-1)^(e_I)` and
`(-1)^(e_J)` in `chartOrientationSheafBoundaryMap` make up for the sign `(-1)^r`,
`r = dim E_(J∖I)`, by which the raw boundary maps differ. -/
@[reassoc]
theorem chartOrientationSheafBoundaryMap_restrictIso {I J : Finset A} (h : I ⊆ J)
    (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) :
    U.sheafRestrict.map (𝒜.chartOrientationSheafBoundaryMapPushforward k I) ≫
        ((Opens.pushforwardCompSheafRestrictIsoRestrictPreimage
          (ofHom (ContinuousMap.subtypeVal bd)) U _).hom.app _) ≫
        (Sheaf.pushforward _ (U.ofHomRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd)))).map
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheafRestrictIso k h
            ((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj U)
            (𝒜.coe_map_subtypeVal_subset_footprint_boundaryAtlas hUI)
            (𝒜.coe_map_subtypeVal_subset_footprint_boundaryAtlas hUJ)).hom =
      (𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom ≫
        U.sheafRestrict.map (𝒜.chartOrientationSheafBoundaryMapPushforward k J) ≫
        ((Opens.pushforwardCompSheafRestrictIsoRestrictPreimage
          (ofHom (ContinuousMap.subtypeVal bd)) U _).hom.app _) := by
  ext D : 3
  induction D using Opposite.rec with | op D => ?_
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  -- the sections of the target, over `D`, as `Γ'_J`-invariant sections of the twisted sheaf of
  -- the boundary atlas on the regular zero set `Z'_J`, which are determined by their germs
  apply (ConcreteCategory.bijective_of_isIso (eqToHom (Sheaf.pushforward_obj_obj_obj
    (U.ofHomRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd)))
    (((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj U).sheafRestrict.obj
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint J)))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k J)))
    D))).1
  apply (ConcreteCategory.bijective_of_isIso (eqToHom
    (((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj U).sheafRestrict_obj_obj_obj'
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint J)))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k J))
      ((Opens.map (U.ofHomRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd)))).obj D)))).1
  apply (ConcreteCategory.bijective_of_isIso (eqToHom (Sheaf.pushforward_obj_obj_obj
    (ofHom (ContinuousMap.subtypeVal (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint J)))
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k J)
    (((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj
        U).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
      ((Opens.map (U.ofHomRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd)))).obj D))))).1
  apply (ConcreteCategory.bijective_of_isIso
    ((eqToHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf_def
      k J)).hom.app _)).1
  apply ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
      k J).invariantPushforwardObjEquiv
    (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint J))
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction J)
    _).injective
  apply Subtype.ext
  refine TopCat.Presheaf.section_ext _ _ _ _ fun y hy ↦ ?_
  have hyU : ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint J y : bd) : X) ∈
      U := by
    obtain ⟨a, -, ha⟩ := hy
    exact (congrArg (fun b : bd ↦ (b : X) ∈ U) ha).mp a.property
  have hIJ : y ∈ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h :=
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mem_regZeroSetSlice_iff_footprint_mem _ y).2
      (𝒜.coe_map_subtypeVal_subset_footprint_boundaryAtlas hUI hyU)
  let z' : TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h) := ⟨y, hIJ⟩
  apply (ConcreteCategory.bijective_of_isIso (Sheaf.stalkPullbackIso _
    (ofHom (ContinuousMap.subtypeVal
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h)))
    ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k J)) z').hom).1
  apply (ConcreteCategory.bijective_of_isIso ((Presheaf.stalkFunctor _ z').map
    ((sheafToPresheaf _ _).map
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceOrientationIso k h).hom))).1
  apply (ConcreteCategory.bijective_of_isIso (Sheaf.stalkPullbackIso _
    (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceFootprint h))
    ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)) z').inv).1
  -- the comparison of the boundary atlas on germs at `z'`
  erw [stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary
    k h _ (𝒜.coe_map_subtypeVal_subset_footprint_boundaryAtlas hUI)
    (𝒜.coe_map_subtypeVal_subset_footprint_boundaryAtlas hUJ) _ _ z' hy]
  erw [Iso.hom_inv_id_apply]
  -- the side through `I`: the boundary map at `I` on germs at `ψ' z'`
  rw [𝒜.pushforwardCompSheafRestrictIsoRestrictPreimage_sheafRestrict_map_apply k I U D s,
    germ_invariantPushforwardObjEquiv_map_eqToHom,
    𝒜.germ_chartOrientationSheafBoundaryMap k I _ _ _ _
      (ofHom (𝒜.regZeroSetSliceFootprint h) (ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) z'))
      (𝒜.ofHom_regZeroSetSliceFootprint_comp_regZeroSetBoundaryAtlasInclusion_apply h z')]
  -- the side through `J`: the boundary map at `J` on germs at `w' z'`
  erw [𝒜.pushforwardCompSheafRestrictIsoRestrictPreimage_sheafRestrict_map_apply k J U D]
  erw [germ_invariantPushforwardObjEquiv_map_eqToHom]
  erw [𝒜.germ_chartOrientationSheafBoundaryMap k J _ _ _ _
      (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h))
        (ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) z'))
      (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetBoundaryAtlasInclusion_apply h z')]
  -- the comparison of `𝒜` at `x = ι_W z'`, and the square of the raw boundary maps on stalks
  have hx : ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h))
      (ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) z') ∈
      (Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
        ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)) := by
    rw [← 𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetBoundaryAtlasInclusion_apply h z',
      Opens.mem_map, ← 𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion_apply J]
    obtain ⟨a, ha, hav⟩ := hy
    refine ⟨U.ofHomRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd)) a, ha, ?_⟩
    exact (congrArg Subtype.val hav).trans
      (𝒜.coe_footprintBoundaryInclusion_apply J _).symm
  have hR :=
    𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso
    k h U hUI hUJ D s (ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) z') hx
  have hS := ConcreteCategory.congr_hom
    (𝒜.regZeroSetSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap_stalk k h z')
    ((Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k J))
      (ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) z')).hom
      (Presheaf.germ (Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k J))) _ _ hx
        ((𝒜.regZeroSetOrientationEquivariantStructure k J).invariantPushforwardObjEquiv
          (ofHom (𝒜.regZeroSetFootprint J)) (𝒜.regZeroSetFootprint_restrictAction J) _
          ((eqToHom (𝒜.chartOrientationSheaf_def k J)).hom.app _
            (eqToHom (Sheaf.pushforward_obj_obj_obj
              (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))
              (𝒜.chartOrientationSheaf k J) (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D))
            (eqToHom (U.sheafRestrict_obj_obj_obj' ((Sheaf.pushforward _
              (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj
                (𝒜.chartOrientationSheaf k J)) D)
              ((𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom.hom.app (op D) s))))).val))
  simp only [ConcreteCategory.comp_apply] at hS
  have hsm : ∀ {M N : ModuleCat.{w} k} (n : ℤ) (f : M ⟶ N) (a : M), (n • f) a = n • f a :=
    fun _ _ _ ↦ rfl
  rw [hsm] at hS
  simp only [ConcreteCategory.comp_apply] at hS
  erw [hR, Iso.hom_inv_id_apply, Iso.hom_inv_id_apply] at hS
  -- the signs: `(-1)^(e_I) (-1)^r = (-1)^(e_J)`
  erw [hS]
  rw [map_zsmul, map_zsmul, map_zsmul, smul_smul, ← pow_add,
    ← Module.finrank_pi_finset_eq_add_sdiff (R := ℝ) (M := E) h]
  congr 1

end TauCeti.ImplicitAtlasWithBoundary

end
