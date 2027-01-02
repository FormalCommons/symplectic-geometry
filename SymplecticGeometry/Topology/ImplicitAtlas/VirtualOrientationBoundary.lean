/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart.OrientationRestrict
public import Mathlib.Topology.Sheaves.Functors

/-!
# The virtual orientation sheaf relative to the boundary

Let `𝒜` be an implicit atlas with boundary on `X`, and `𝔬_X = virtualOrientationSheaf 𝒜 k` its
virtual orientation sheaf. This file defines the virtual orientation sheaf relative to the
boundary `∂X` and its map to `𝔬_X`, and the boundary map from `𝔬_X` to the virtual orientation
sheaf of the boundary atlas, and proves that they form a short exact sequence.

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
  of the groups. On the chart at `I` it is `(-1)^(e_I)` times the connecting map, for
  `e_I = dim E_I` (`chartOrientationSheafBoundaryMap`), so `(-1)^(e_I)` times the map of Pardon's
  Remark 4.4.1 with his line `𝔬_ℝ` dropped; the two agree for `I = ∅`. `ERRATA.md`, *Signs of the
  boundary maps of the virtual orientation sheaf on the charts*, gives the reason.
* `virtualOrientationSheaf_shortExact`: the sequence `0 ⟶ j_! j^* 𝔬_X ⟶ 𝔬_X ⟶ i_* 𝔬_∂X ⟶ 0` of
  `virtualOrientationRelBoundaryι` and the boundary map is short exact, with neither local
  orientability nor a condition on the orders of the groups. It is checked on stalks, as
  `chartOrientationSheaf_shortExact` is on a footprint: at a point `x` of `∂X` in the footprint
  `V_I`, the boundary map is an isomorphism on stalks
  (`isIso_stalkFunctor_map_virtualOrientationSheafBoundaryMap`) since the projections of `𝔬_X`
  and `𝔬_∂X` at `I` are (`isIso_stalkFunctor_map_virtualOrientationSheafπ`) and so is the boundary
  map of the chart pushed forward to `X`
  (`isIso_stalkFunctor_map_chartOrientationSheafBoundaryMapPushforward`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (where the virtual orientation sheaf relative to the boundary is defined as `j_! j^* 𝔬_X`) and
  Definition A.6.2 (the manifold case: the relative orientation sheaf of a manifold with boundary,
  built from its orientation sheaf by extension by zero, which the docstring of
  `virtualOrientationRelBoundary` compares with); Definition 3.2.3 (the boundary atlas);
  Remark 4.4.1 (the boundary map `𝔬_X → i_* 𝔬_∂X`, which `virtualOrientationSheafBoundaryMap`
  follows up to the sign `(-1)^(dim E_I)` on the chart at `I`).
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

/-- On an open `V` of the interior `X ∖ ∂X`, the restriction of `virtualOrientationRelBoundaryι`
to `V` is an isomorphism. -/
theorem isIso_sheafRestrict_map_virtualOrientationRelBoundaryι_of_le {V : Opens (TopCat.of X)}
    (hV : V ≤ 𝒜.baseInteriorOpens) :
    IsIso (V.sheafRestrict.map (𝒜.virtualOrientationRelBoundaryι k)) := by
  rw [virtualOrientationRelBoundaryι_def]
  exact Opens.isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app hV _

/-- On an open `V` of the interior `X ∖ ∂X`, the isomorphism from the restriction to `V` of the
virtual orientation sheaf relative to the boundary to that of the virtual orientation sheaf, whose
hom is the restriction to `V` of `virtualOrientationRelBoundaryι`
(`sheafRestrictVirtualOrientationRelBoundaryIso_hom`). -/
noncomputable def sheafRestrictVirtualOrientationRelBoundaryIso {V : Opens (TopCat.of X)}
    (hV : V ≤ 𝒜.baseInteriorOpens) :
    V.sheafRestrict.obj (𝒜.virtualOrientationRelBoundary k) ≅
      V.sheafRestrict.obj (𝒜.virtualOrientationSheaf k) :=
  haveI := 𝒜.isIso_sheafRestrict_map_virtualOrientationRelBoundaryι_of_le k hV
  asIso (V.sheafRestrict.map (𝒜.virtualOrientationRelBoundaryι k))

@[simp]
theorem sheafRestrictVirtualOrientationRelBoundaryIso_hom {V : Opens (TopCat.of X)}
    (hV : V ≤ 𝒜.baseInteriorOpens) :
    (𝒜.sheafRestrictVirtualOrientationRelBoundaryIso k hV).hom =
      V.sheafRestrict.map (𝒜.virtualOrientationRelBoundaryι k) :=
  (rfl)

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

/-- The components of the virtual orientation sheaf `𝔬_X`, followed by the boundary maps of the
charts and transposed along the adjunction `i^* ⊣ i_*` for the inclusion `i : ∂X → X`, form a
compatible family of maps `i^* 𝔬_X ⟶ ι'_I_* 𝓛'_I` for the boundary atlas: the maps
`virtualOrientationSheafπ 𝒜 k I ≫ chartOrientationSheafBoundaryMapPushforward 𝒜 k I` commute
with the comparisons of the charts by `chartOrientationSheafBoundaryMap_restrictIso`. Every open
`U'` of `∂X` inside `∂V_I ∩ ∂V_J` is the preimage of an open `U` of `X` inside `V_I ∩ V_J`
(`exists_map_subtypeVal_obj_eq_of_subset_footprint_boundaryAtlas`), and the condition on `U'`
is carried through the adjunction between restriction to an open and pushforward along its
inclusion
(`TopologicalSpace.Opens.pushforward_map_sheafRestrictPushforwardAdjunction_unit_app`). -/
theorem isCompatibleOrientationFamily_homEquiv_symm_virtualOrientationSheafπ_comp :
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.IsCompatibleOrientationFamily k
      (fun I ↦ ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal bd))).homEquiv _ _).symm
          (𝒜.virtualOrientationSheafπ k I ≫
            𝒜.chartOrientationSheafBoundaryMapPushforward k I)) := by
  refine (isCompatibleOrientationFamily_def _ _ _).2 fun I J h U' hU'I hU'J ↦ ?_
  obtain ⟨U, hUI, hUJ, rfl⟩ := 
    𝒜.exists_map_subtypeVal_obj_eq_of_subset_footprint_boundaryAtlas hU'I hU'J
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
(`isCompatibleOrientationFamily_homEquiv_symm_virtualOrientationSheafπ_comp`).

Sign convention: on the chart at `I` the map is `(-1)^(e_I)` times the connecting map of
`(X_I^reg, ∂X_I^reg)`, for `e_I = dim E_I`, so `(-1)^(e_I)` times Pardon's boundary map
(Remark 4.4.1) with his line `𝔬_ℝ` dropped; the two agree for `I = ∅`. This sign makes the maps of
the charts compatible; see the entry *Signs of the boundary maps of the virtual orientation sheaf
on the charts* in `ERRATA.md`. -/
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

/-- **The boundary map over a footprint.** For an open `U` of `X` inside the footprint `V_I`, whose
preimage `U'` in `∂X` lies in the footprint `∂V_I` of the boundary atlas
(`coe_map_subtypeVal_subset_footprint_boundaryAtlas`), the restriction to `U` of the boundary map
`virtualOrientationSheafBoundaryMap 𝒜 k`, preceded by the inverse of
`virtualOrientationSheafFootprintIso 𝒜 k I U`, is the restriction to `U` of the boundary map
`chartOrientationSheafBoundaryMapPushforward 𝒜 k I` of the chart, followed by the pushforward along
`U' → U` of the inverse of `virtualOrientationSheafFootprintIso` of the boundary atlas at `I` and
`U'`. The restriction to `U` of a pushforward along `∂X → X` and the pushforward along `U' → U` of
the restriction to `U'` are identified by
`TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoRestrictPreimage`. No sign appears here:
the sign `(-1)^(dim E_I)` is part of the boundary map of the chart. -/
@[reassoc]
theorem
  virtualOrientationSheafFootprintIso_inv_comp_sheafRestrict_map_virtualOrientationSheafBoundaryMap
    (I : Finset A) (U : Opens (TopCat.of X)) (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    (𝒜.virtualOrientationSheafFootprintIso k I U hU).inv ≫
        U.sheafRestrict.map (𝒜.virtualOrientationSheafBoundaryMap k) =
      U.sheafRestrict.map (𝒜.chartOrientationSheafBoundaryMapPushforward k I) ≫
        (Opens.pushforwardCompSheafRestrictIsoRestrictPreimage
          (ofHom (ContinuousMap.subtypeVal bd)) U _).hom.app _ ≫
        (Sheaf.pushforward _ (U.ofHomRestrictPreimage (ofHom (ContinuousMap.subtypeVal bd)))).map
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.virtualOrientationSheafFootprintIso k I
            ((Opens.map (ofHom (ContinuousMap.subtypeVal bd))).obj U)
            (𝒜.coe_map_subtypeVal_subset_footprint_boundaryAtlas hU)).inv ≫
        (Opens.pushforwardCompSheafRestrictIsoRestrictPreimage
          (ofHom (ContinuousMap.subtypeVal bd)) U _).inv.app _ := by
  rw [← Iso.app_inv, ← Functor.mapIso_inv]
  simp only [← Category.assoc]
  rw [Iso.eq_comp_inv, Iso.eq_comp_inv, Functor.mapIso_hom, Iso.app_hom, Category.assoc,
    Category.assoc, Iso.inv_comp_eq, virtualOrientationSheafFootprintIso_hom,
    virtualOrientationSheafFootprintIso_hom]
  -- the comparison between restriction and pushforward is natural in the sheaf
  have := (Opens.pushforwardCompSheafRestrictIsoRestrictPreimage
    (ofHom (ContinuousMap.subtypeVal bd)) U (ModuleCat.{w} k)).hom.naturality
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.virtualOrientationSheafπ k I)
  dsimp only [Functor.comp_map] at this
  rw [← this, ← Functor.map_comp_assoc, virtualOrientationSheafBoundaryMap_π, Functor.map_comp,
    Category.assoc]

/-! ### The short exact sequence -/

/-- **The boundary map of the virtual orientation sheaf is an isomorphism on stalks at the
boundary.** At a point `x` of `∂X`, `virtualOrientationSheafBoundaryMap 𝒜 k : 𝔬_X ⟶ i_* 𝔬_∂X`
induces an isomorphism on stalks. For a footprint `V_I` containing `x`, the boundary map followed
by `i_*` of the projection of `𝔬_∂X` at `I` is the projection of `𝔬_X` at `I` followed by the
boundary map of the chart (`virtualOrientationSheafBoundaryMap_π`), and the two projections and
the boundary map of the chart are isomorphisms on stalks at `x`
(`isIso_stalkFunctor_map_virtualOrientationSheafπ`,
`isIso_stalkFunctor_map_chartOrientationSheafBoundaryMapPushforward`). -/
theorem isIso_stalkFunctor_map_virtualOrientationSheafBoundaryMap {x : X} (hx : x ∈ bd) :
    IsIso ((Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
      (𝒜.virtualOrientationSheafBoundaryMap k).hom) := by
  obtain ⟨I, hI⟩ := Set.mem_iUnion.1 (𝒜.iUnion_footprint.symm ▸ Set.mem_univ x)
  -- the point `x` of the boundary footprint `∂V_I`
  have hy : (⟨x, hx⟩ : bd) ∈ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I := by
    rw [ImplicitAtlas.footprint_toImplicitAtlasWithBoundary, footprint_boundaryAtlas]
    exact hI
  -- `i_*` of the projection of `𝔬_∂X` at `I` is an isomorphism on stalks at `x = i ⟨x, hx⟩`
  have h₁ : IsIso ((Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal bd))).map
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.virtualOrientationSheafπ k I)).hom) :=
    (Presheaf.isIso_stalkFunctor_map_pushforward_map_iff
      (f := ofHom (ContinuousMap.subtypeVal bd)) Topology.IsInducing.subtypeVal _
        (x := (⟨x, hx⟩ : bd))).2
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isIso_stalkFunctor_map_virtualOrientationSheafπ
        k I hy)
  have h₃ : IsIso ((Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
      ((𝒜.virtualOrientationSheafBoundaryMap k ≫
        (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal bd))).map
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.virtualOrientationSheafπ k I)).hom)) := by
    rw [virtualOrientationSheafBoundaryMap_π, ObjectProperty.FullSubcategory.comp_hom,
      Functor.map_comp]
    have := 𝒜.isIso_stalkFunctor_map_virtualOrientationSheafπ k I hI
    have := 𝒜.isIso_stalkFunctor_map_chartOrientationSheafBoundaryMapPushforward k I hx hI
    infer_instance
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at h₃
  exact IsIso.of_isIso_comp_right _ ((Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
    ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal bd))).map
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.virtualOrientationSheafπ k I)).hom)

/-- **The composite of the two maps of the short exact sequence of virtual orientation sheaves is
zero.** The inclusion `virtualOrientationRelBoundaryι` of `j_! j^* 𝔬_X` into `𝔬_X`, followed by
the boundary map `virtualOrientationSheafBoundaryMap : 𝔬_X ⟶ i_* 𝔬_∂X`, is zero: at a point of
`∂X` the stalk of the source vanishes, and at a point off `∂X` that of the target does. -/
@[reassoc (attr := simp)]
theorem virtualOrientationRelBoundaryι_comp_virtualOrientationSheafBoundaryMap :
    𝒜.virtualOrientationRelBoundaryι k ≫ 𝒜.virtualOrientationSheafBoundaryMap k = 0 :=
  TopCat.Sheaf.comp_eq_zero_of_isZero_stalk _ _ fun x ↦ by
    by_cases hx : x ∈ bd
    · exact .inl (𝒜.isZero_stalk_virtualOrientationRelBoundary k hx)
    · exact .inr (TopCat.Sheaf.isZero_stalk_pushforward_subtypeVal_of_isClosed
        𝒜.isClosed_baseBoundary _ hx)

/-- **The short exact sequence of virtual orientation sheaves.** For the virtual orientation sheaf
`𝔬_X = virtualOrientationSheaf 𝒜 k`, the virtual orientation sheaf `𝔬_∂X` of the boundary atlas
and the inclusion `i : ∂X → X`, the sequence of sheaves of `k`-modules on `X`
`0 ⟶ 𝔬_(X rel ∂X) ⟶ 𝔬_X ⟶ i_* 𝔬_∂X ⟶ 0` is short exact. The first map is the inclusion
`virtualOrientationRelBoundaryι` of `𝔬_(X rel ∂X) = j_! j^* 𝔬_X`, the second the boundary map
`virtualOrientationSheafBoundaryMap`. Neither local orientability nor a condition on the orders of
the groups `Γ_α` in `k` is needed.

It is checked on stalks (`TopCat.Sheaf.shortExact_of_isZero_stalk_of_isIso_stalkFunctor_map`), as
`chartOrientationSheaf_shortExact` is on a footprint: off `∂X` the first map is an isomorphism on
stalks and the stalk of `i_* 𝔬_∂X` vanishes; at a point of `∂X` the stalk of `𝔬_(X rel ∂X)`
vanishes and the boundary map is an isomorphism on stalks
(`isIso_stalkFunctor_map_virtualOrientationSheafBoundaryMap`). -/
theorem virtualOrientationSheaf_shortExact :
    (ShortComplex.mk _ _
      (𝒜.virtualOrientationRelBoundaryι_comp_virtualOrientationSheafBoundaryMap k)).ShortExact :=
  TopCat.Sheaf.shortExact_of_isZero_stalk_of_isIso_stalkFunctor_map _ bd
    (fun _ hx ↦ 𝒜.isZero_stalk_virtualOrientationRelBoundary k hx)
    (fun _ hx ↦ 𝒜.isIso_stalkFunctor_map_virtualOrientationSheafBoundaryMap k hx)
    (fun _ hx ↦ TopCat.Sheaf.isZero_stalk_pushforward_subtypeVal_of_isClosed
        𝒜.isClosed_baseBoundary _ hx)
    (fun _ hx ↦ 𝒜.isIso_stalkFunctor_map_virtualOrientationRelBoundaryι k hx)

end TauCeti.ImplicitAtlasWithBoundary

end
