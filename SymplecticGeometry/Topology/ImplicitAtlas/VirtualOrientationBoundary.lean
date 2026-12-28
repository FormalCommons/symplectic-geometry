/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.ChartOrientationRestrict
public import Mathlib.Topology.Sheaves.Functors

/-!
# The virtual orientation sheaf relative to the boundary

Let `𝒜` be an implicit atlas with boundary on `X`, and `𝔬_X = virtualOrientationSheaf 𝒜 k` its
virtual orientation sheaf. This file defines the virtual orientation sheaf relative to the
boundary `∂X` and its map to `𝔬_X`, and the boundary map from `𝔬_X` to the virtual orientation
sheaf of the boundary atlas.

## Main results

* `virtualOrientationRelBoundary 𝒜 k`: the virtual orientation sheaf relative to the boundary,
  `j_! j^* 𝔬_X` for the inclusion `j` of the interior `X ∖ ∂X` (`baseInteriorOpens`, open since
  `∂X` is closed by Tau Ceti's `isClosed_baseBoundary`), built with
  `TopCat.Sheaf.extendByZeroRestrictFunctor` as for a manifold in
  `SymplecticGeometry.orientationRelBoundarySheafIso`. The counit of the adjunction between
  extension by zero and restriction is the monomorphism `virtualOrientationRelBoundaryι` into
  `𝔬_X`, an isomorphism on stalks off `∂X`
  (`isIso_stalkFunctor_map_virtualOrientationRelBoundaryι`), and the stalks of
  `virtualOrientationRelBoundary 𝒜 k` vanish on `∂X`
  (`isZero_stalk_virtualOrientationRelBoundary`).
* `virtualOrientationSheafBoundaryMap 𝒜 k`: the boundary map `𝔬_X ⟶ i_* 𝔬_∂X`, for the inclusion
  `i : ∂X → X` and `𝔬_∂X` the virtual orientation sheaf of the boundary atlas, glued from the
  boundary maps `chartOrientationSheafBoundaryMapPushforward` of the charts
  (`virtualOrientationSheafBoundaryMap_π`) and determined by them
  (`eq_virtualOrientationSheafBoundaryMap`). The adjunction `i^* ⊣ i_*`
  (`TopCat.Sheaf.pullbackPushforwardAdjunction`) turns the components into maps `i^* 𝔬_X ⟶
  ι'_I_* 𝓛'_I`, which are compatible
  (`isCompatibleOrientationFamily_homEquiv_symm_virtualOrientationSheafπ_comp`) because the
  boundary maps of the charts commute with the comparisons
  (`chartOrientationSheafBoundaryMap_restrictIso`); the boundary map is the transpose of their
  lift `i^* 𝔬_X ⟶ 𝔬_∂X`. It needs neither local orientability nor the invertibility of the orders
  of the groups.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (where the virtual orientation sheaf relative to the boundary is defined as `j_! j^* 𝔬_X`) and
  Definition A.6.2 (the manifold case: the relative orientation sheaf of a manifold with boundary,
  built from its orientation sheaf by extension by zero, which the docstring of
  `virtualOrientationRelBoundary` compares with); Definition 3.2.3 (the boundary atlas).
-/

public section

open CategoryTheory Limits TopCat TopologicalSpace

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

variable (k : Type w) [CommRing k]

/-- The interior `X ∖ ∂X` of the base of an implicit atlas with boundary, an open set of `X` since
the boundary `∂X` is closed (`isClosed_baseBoundary`). -/
def baseInteriorOpens : Opens (TopCat.of X) :=
  ⟨bdᶜ, 𝒜.isClosed_baseBoundary.isOpen_compl⟩

@[simp]
theorem coe_baseInteriorOpens : (𝒜.baseInteriorOpens : Set X) = bdᶜ :=
  (rfl)

@[simp]
theorem mem_baseInteriorOpens {x : X} : x ∈ 𝒜.baseInteriorOpens ↔ x ∉ bd :=
  Iff.rfl

/-- **The virtual orientation sheaf relative to the boundary** `𝔬_(X rel ∂X) = j_! j^* 𝔬_X`, for
`𝔬_X = virtualOrientationSheaf 𝒜 k` and `j` the inclusion of the interior `X ∖ ∂X`
(`baseInteriorOpens`): the extension by zero of the restriction of `𝔬_X` to `X ∖ ∂X`. For a
manifold with boundary, the relative orientation sheaf is the sheaf so built from the
orientation sheaf (`SymplecticGeometry.orientationRelBoundarySheafIso`).

Milestone: *Virtual orientation sheaf* (`2JTFD`, `TRYF2@1`): the sheaf relative to the
boundary. -/
@[expose] noncomputable def virtualOrientationRelBoundary :
    TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X) :=
  (Sheaf.extendByZeroRestrictFunctor (𝒜.virtualOrientationSheaf k)).obj 𝒜.baseInteriorOpens

theorem virtualOrientationRelBoundary_def :
    𝒜.virtualOrientationRelBoundary k =
      (𝒜.baseInteriorOpens.extendByZero (ModuleCat.{w} k)).obj
        (𝒜.baseInteriorOpens.sheafRestrict.obj (𝒜.virtualOrientationSheaf k)) :=
  (rfl)

/-- The morphism `j_! j^* 𝔬_X ⟶ 𝔬_X` from the virtual orientation sheaf relative to the boundary
to the virtual orientation sheaf: the counit of the adjunction between extension by zero and
restriction along the inclusion `j` of `X ∖ ∂X`. -/
noncomputable def virtualOrientationRelBoundaryι :
    𝒜.virtualOrientationRelBoundary k ⟶ 𝒜.virtualOrientationSheaf k :=
  (𝒜.baseInteriorOpens.extendByZeroAdjunction (ModuleCat.{w} k)).counit.app
    (𝒜.virtualOrientationSheaf k)

theorem virtualOrientationRelBoundaryι_def :
    𝒜.virtualOrientationRelBoundaryι k =
      (𝒜.baseInteriorOpens.extendByZeroAdjunction (ModuleCat.{w} k)).counit.app
        (𝒜.virtualOrientationSheaf k) :=
  (rfl)

/-- The virtual orientation sheaf relative to the boundary is a subsheaf of the virtual
orientation sheaf: `virtualOrientationRelBoundaryι` is a monomorphism. -/
instance mono_virtualOrientationRelBoundaryι : Mono (𝒜.virtualOrientationRelBoundaryι k) := by
  rw [virtualOrientationRelBoundaryι_def]
  -- the source of the morphism is still `virtualOrientationRelBoundary 𝒜 k`, which instance
  -- search does not unfold, so the instance is applied by name
  exact Opens.mono_extendByZeroAdjunction_counit_app _ _

/-- The restriction of `virtualOrientationRelBoundaryι` to `X ∖ ∂X` is an isomorphism. -/
instance isIso_sheafRestrict_map_virtualOrientationRelBoundaryι :
    IsIso (𝒜.baseInteriorOpens.sheafRestrict.map (𝒜.virtualOrientationRelBoundaryι k)) := by
  rw [virtualOrientationRelBoundaryι_def]
  -- applied by name, as in `mono_virtualOrientationRelBoundaryι`
  exact Opens.isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app_self _ _

/-- At a point off the boundary, `virtualOrientationRelBoundaryι` is an isomorphism on stalks. -/
theorem isIso_stalkFunctor_map_virtualOrientationRelBoundaryι {x : X} (hx : x ∉ bd) :
    IsIso ((Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
      (𝒜.virtualOrientationRelBoundaryι k).hom) :=
  Opens.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map _ _ (𝒜.mem_baseInteriorOpens.2 hx)

/-- At a point of the boundary, the stalk of the virtual orientation sheaf relative to the
boundary is zero. -/
theorem isZero_stalk_virtualOrientationRelBoundary {x : X} (hx : x ∈ bd) :
    IsZero ((𝒜.virtualOrientationRelBoundary k).presheaf.stalk x) := by
  rw [virtualOrientationRelBoundary_def]
  exact Opens.isZero_stalk_extendByZero_obj _ _ fun h ↦ (𝒜.mem_baseInteriorOpens.1 h) hx


/-! ### The boundary map -/

/-- An open `U'` of the boundary `∂X` inside `∂V_I ∩ ∂V_J`, the regular footprints of the boundary
atlas, is the preimage in `∂X` of an open `U` of `X` inside `V_I ∩ V_J`: for an open `W` of `X`
with preimage `U'`, take `U = W ∩ V_I ∩ V_J`, since `∂V_I` is the preimage of `V_I`
(`footprint_boundaryAtlas`). -/
theorem exists_map_subtypeVal_obj_eq {I J : Finset A} {U' : Opens (TopCat.of bd)}
    (hU'I : (U' : Set bd) ⊆ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I)
    (hU'J : (U' : Set bd) ⊆ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint J) :
    ∃ U : Opens (TopCat.of X), (U : Set X) ⊆ 𝒜.footprint I ∧ (U : Set X) ⊆ 𝒜.footprint J ∧
      (Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj U = U' := by
  obtain ⟨W, hW, hWU'⟩ := isOpen_induced_iff.1 U'.isOpen
  refine ⟨⟨W ∩ 𝒜.footprint I ∩ 𝒜.footprint J,
    (hW.inter (𝒜.isOpen_footprint I)).inter (𝒜.isOpen_footprint J)⟩,
    fun _ hx ↦ hx.1.2, fun _ hx ↦ hx.2, ?_⟩
  rw [ImplicitAtlas.footprint_toImplicitAtlasWithBoundary, footprint_boundaryAtlas] at hU'I hU'J
  ext x
  -- membership in the preimage is membership of `x : X`
  change (x : X) ∈ W ∩ 𝒜.footprint I ∩ 𝒜.footprint J ↔ x ∈ (U' : Set bd)
  rw [← hWU']
  exact ⟨fun hx ↦ hx.1.1, fun hx ↦ ⟨⟨hx, hU'I (hWU' ▸ hx)⟩, hU'J (hWU' ▸ hx)⟩⟩

/-- The components of the virtual orientation sheaf `𝔬_X`, followed by the boundary maps of the
charts and transposed along the adjunction `i^* ⊣ i_*` for the inclusion `i : ∂X → X`, form a
compatible family of maps `i^* 𝔬_X ⟶ ι'_I_* 𝓛'_I` for the boundary atlas: the maps
`virtualOrientationSheafπ 𝒜 k I ≫ chartOrientationSheafBoundaryMapPushforward 𝒜 k I` commute
with the comparisons of the charts by `chartOrientationSheafBoundaryMap_restrictIso`. Every open
`U'` of `∂X` inside `∂V_I ∩ ∂V_J` is the preimage of an open `U` of `X` inside `V_I ∩ V_J`
(`exists_map_subtypeVal_obj_eq`), and the condition on `U'` is carried through the adjunction
between restriction to an open and pushforward along its inclusion
(`TopologicalSpace.Opens.pushforward_map_sheafRestrictPushforwardAdjunction_unit_app`). -/
theorem isCompatibleOrientationFamily_homEquiv_symm_virtualOrientationSheafπ_comp :
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.IsCompatibleOrientationFamily k
      (fun I ↦ ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal bd))).homEquiv _ _).symm
          (𝒜.virtualOrientationSheafπ k I ≫
            𝒜.chartOrientationSheafBoundaryMapPushforward k I)) := by
  refine (isCompatibleOrientationFamily_def _ _ _).2 fun I J h U' hU'I hU'J ↦ ?_
  obtain ⟨U, hUI, hUJ, rfl⟩ := 𝒜.exists_map_subtypeVal_obj_eq hU'I hU'J
  dsimp only
  -- by the adjunction for `U'`, the condition is an equation of maps to pushforwards along
  -- `U' → ∂X`, and by `i^* ⊣ i_*` one of maps from `𝔬_X`
  apply ((((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj
    U).sheafRestrictPushforwardAdjunction (ModuleCat.{w} k)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
    Adjunction.unit_naturality_assoc, Adjunction.unit_naturality]
  apply ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
    (ofHom (ContinuousMap.subtypeVal bd))).homEquiv _ _).injective
  -- the pushforward along `∂X → X` of a pushforward along `U' → ∂X` is the pushforward along
  -- `U → X` of the pushforward along `U' → U`, by definition, since both maps are `Subtype.val`
  have e : (Sheaf.pushforward (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal bd))).map
      (((((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj
        U).sheafRestrictPushforwardAdjunction (ModuleCat.{w} k)).unit.app _) ≫
      (Sheaf.pushforward _ ((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj U).ofHomVal).map
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheafRestrictIso k h
          ((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj U) hU'I hU'J).hom) =
    (U.sheafRestrictPushforwardAdjunction (ModuleCat.{w} k)).unit.app _ ≫
    (Sheaf.pushforward _ U.ofHomVal).map
      ((Opens.pushforwardCompSheafRestrictIsoRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd))
          U (ModuleCat.{w} k)).hom.app _ ≫
        (Sheaf.pushforward _ (U.ofHomRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd)))).map
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheafRestrictIso k h
          ((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj U) hU'I hU'J).hom) := by
    rw [Functor.map_comp, Opens.pushforward_map_sheafRestrictPushforwardAdjunction_unit_app,
      Functor.map_comp]
    exact Category.assoc _ _ _
  -- the equation of `chartOrientationSheafBoundaryMap_restrictIso` on `U`, transposed along the
  -- adjunction for `U`
  have key := congrArg ((U.sheafRestrictPushforwardAdjunction (ModuleCat.{w} k)).homEquiv _ _)
    (show U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I ≫
        𝒜.chartOrientationSheafBoundaryMapPushforward k I) ≫
        (Opens.pushforwardCompSheafRestrictIsoRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd))
          U (ModuleCat.{w} k)).hom.app _ ≫
        (Sheaf.pushforward _ (U.ofHomRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd)))).map
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheafRestrictIso k h
            ((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj U) hU'I hU'J).hom =
      U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k J ≫
        𝒜.chartOrientationSheafBoundaryMapPushforward k J) ≫
        (Opens.pushforwardCompSheafRestrictIsoRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd))
          U (ModuleCat.{w} k)).hom.app _ by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
        𝒜.chartOrientationSheafBoundaryMap_restrictIso k h U hUI hUJ,
        sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafRestrictIso_hom_assoc])
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_unit, Adjunction.homEquiv_unit] at key
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, e,
    Opens.pushforward_map_sheafRestrictPushforwardAdjunction_unit_app]
  -- `key` is the goal, up to the identification of the two pushforwards, which holds by definition
  exact key

/-- **The boundary map of the virtual orientation sheaf** `𝔬_X ⟶ i_* 𝔬_∂X`, for `i : ∂X → X` the
inclusion and `𝔬_∂X` the virtual orientation sheaf of the boundary atlas. It is the map whose
components, followed by `i_*` of the projections of `𝔬_∂X`, are the projections of `𝔬_X` followed
by the boundary maps `chartOrientationSheafBoundaryMapPushforward` of the charts
(`virtualOrientationSheafBoundaryMap_π`, `eq_virtualOrientationSheafBoundaryMap`). It is built as
the map that the adjunction `i^* ⊣ i_*` attaches to the lift into `𝔬_∂X` of the compatible family
of transposed components
(`isCompatibleOrientationFamily_homEquiv_symm_virtualOrientationSheafπ_comp`). -/
noncomputable def virtualOrientationSheafBoundaryMap :
    𝒜.virtualOrientationSheaf k ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal bd))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.virtualOrientationSheaf k) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
    (ofHom (ContinuousMap.subtypeVal bd))).homEquiv _ _
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.virtualOrientationSheafLift k _
        (𝒜.isCompatibleOrientationFamily_homEquiv_symm_virtualOrientationSheafπ_comp k))

theorem virtualOrientationSheafBoundaryMap_def :
    𝒜.virtualOrientationSheafBoundaryMap k =
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal bd))).homEquiv _ _
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.virtualOrientationSheafLift k _
            (𝒜.isCompatibleOrientationFamily_homEquiv_symm_virtualOrientationSheafπ_comp k)) :=
  (rfl)

/-- **The components of the boundary map.** The boundary map of the virtual orientation sheaf,
followed by `i_*` of the projection of `𝔬_∂X` at `I`, is the projection of `𝔬_X` at `I` followed
by the boundary map `chartOrientationSheafBoundaryMapPushforward 𝒜 k I` of the chart. -/
@[reassoc (attr := simp)]
theorem virtualOrientationSheafBoundaryMap_π (I : Finset A) :
    𝒜.virtualOrientationSheafBoundaryMap k ≫
        (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal bd))).map
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.virtualOrientationSheafπ k I) =
      𝒜.virtualOrientationSheafπ k I ≫ 𝒜.chartOrientationSheafBoundaryMapPushforward k I := by
  rw [virtualOrientationSheafBoundaryMap_def, ← Adjunction.homEquiv_naturality_right,
    virtualOrientationSheafLift_π, Equiv.apply_symm_apply]

/-- **The boundary map is determined by its components.** A map `𝔬_X ⟶ i_* 𝔬_∂X` whose
composite with `i_*` of the projection of `𝔬_∂X` at every `I` is the projection of `𝔬_X` at `I`
followed by `chartOrientationSheafBoundaryMapPushforward 𝒜 k I` is the boundary map
`virtualOrientationSheafBoundaryMap 𝒜 k`. -/
theorem eq_virtualOrientationSheafBoundaryMap
    {f : 𝒜.virtualOrientationSheaf k ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal bd))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.virtualOrientationSheaf k)}
    (hf : ∀ I, f ≫ (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal bd))).map
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.virtualOrientationSheafπ k I) =
      𝒜.virtualOrientationSheafπ k I ≫ 𝒜.chartOrientationSheafBoundaryMapPushforward k I) :
    f = 𝒜.virtualOrientationSheafBoundaryMap k := by
  apply ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
    (ofHom (ContinuousMap.subtypeVal bd))).homEquiv _ _).symm.injective
  refine virtualOrientationSheaf_hom_ext _ _ fun I ↦ ?_
  rw [← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_right_symm,
    hf, virtualOrientationSheafBoundaryMap_π]

end TauCeti.ImplicitAtlasWithBoundary

end
