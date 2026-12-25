/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ChartOrientationPullback
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Descent
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
import SymplecticGeometry.Topology.Sheaves.Restrict.Basic
import SymplecticGeometry.Topology.Sheaves.Restrict.IsOpen

/-!
# The virtual orientation sheaf on the charts

Let `𝒜` be an implicit atlas with boundary on `X`, `k` a commutative ring and `I` a finite set of
indices, with regular footprint `V_I`, regular zero set `Z_I` and footprint map
`p : Z_I → V_I`. Pulled back along `ψ_I = regZeroSetToBase 𝒜 I : Z_I → X`, the map `p` followed
by the inclusion `ι_I : V_I → X`, the virtual orientation sheaf
`𝔬_X = virtualOrientationSheaf 𝒜 k` of a locally orientable atlas is the sheaf
`𝓕_I = o_(X_I^reg) ⊗ o_(E_I)^∨` of `regZeroSetOrientationEquivariantStructure 𝒜 k I` on `Z_I`,
by an isomorphism that commutes with the action of `Γ_I`.

The isomorphism is a composite of four:

* `ψ_I^* 𝔬_X ≅ p^* ι_I^* 𝔬_X`, Tau Ceti's `TopCat.Sheaf.pullbackCompIsoOfEq`;
* `ι_I^* 𝔬_X ≅ 𝓛_I`, with `𝓛_I = chartOrientationSheaf 𝒜 k I`
  (`virtualOrientationSheafFootprintPullbackIso`): Tau Ceti's
  `CategoryTheory.Adjunction.sheafPullbackIso` for the adjunction `IsOpenMap.adjunction` of the
  open inclusion takes the pullback along it to the restriction to `V_I`,
  `virtualOrientationSheafFootprintIso` compares the restrictions of `𝔬_X` and of `ι_I_* 𝓛_I`, and
  `IsOpen.sheafRestrictPushforwardIso` the latter with `𝓛_I`. Built so, its forward map is the
  adjoint of the projection `virtualOrientationSheafπ 𝒜 k I`
  (`virtualOrientationSheafFootprintPullbackIso_hom`), by the lemma
  `pullbackPushforwardAdjunction_homEquiv_symm_eq_sheafPullbackIso_hom_app_comp` of
  `TopologicalSpace.Opens`;
* its pullback along `p`;
* `p^* 𝓛_I ≅ 𝓕_I`, `chartOrientationSheafPullbackIso`, the one step that uses local
  orientability.

For the equivariance, `Γ_I` acts trivially on `V_I` and on `X`, and `ψ_I^* 𝔬_X` carries the
structure `SymplecticGeometry.EquivariantStructure.pullbackTrivial`. The first map is equivariant
by `SymplecticGeometry.EquivariantStructure.isHom_pullbackCompIsoOfEq_inv_app_pullback_trivial`,
the pullback along `p` of any morphism of sheaves on `V_I` by
`SymplecticGeometry.EquivariantStructure.isHom_trivial` and `IsHom.pullback`, and the last by
`isHom_chartOrientationSheafPullbackIso_hom`.

On germs, each of the four steps is described through `TopCat.Sheaf.stalkPullbackIso`: the first
is the identity on stalks
(`TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq`),
the second and third send the germ of a section of `𝔬_X` to the germ of its `I`-th component,
and the last is `stalkFunctor_map_chartOrientationSheafPullbackIso_hom_stalkPullbackIso_hom_germ`.

For `I ⊆ J`, with `W_IJ = regZeroSetSlice h ⊆ Z_J` and `ψ_IJ : W_IJ → Z_I`, the isomorphisms for
`I` and `J`, pulled back to `W_IJ`, differ by `regZeroSetSliceOrientationIso`. This is checked on
the stalks at a point `z` of `W_IJ`, on the germ of a section `σ` of `𝔬_X` over an open inside
`V_I ∩ V_J`: by the germ description above, the isomorphism for `J` takes it to the germ of the
`J`-th component of `σ`, which is the `I`-th one followed by `chartOrientationSheafRestrictIso`
(`sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafRestrictIso_hom`); then
`regZeroSetSliceOrientationIso` takes it to the germ of the `I`-th component
(`stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso`), which
is where the isomorphism for `I` takes the germ of `σ`.

Conversely, any sheaf `F` on `X` with an isomorphism `φ : ψ_I^* F ≅ 𝓕_I` that commutes with the
action of `Γ_I` gives an isomorphism `ι_I^* F ≅ 𝓛_I` on `V_I`, without local orientability: the
footprint map `p` is open and onto, and its fibres are the `Γ_I`-orbits, so `φ` descends along `p`
to an isomorphism of `ι_I^* F` with the sheaf of `Γ_I`-invariant sections of `p_* 𝓕_I`, that is
with `𝓛_I`. This is the general descent
`SymplecticGeometry.EquivariantStructure.invariantPushforwardIsoOfPullbackIso` of
`Topology/Sheaves/Equivariant/PullbackInvariantPushforward`, for the map `p`. For a locally
orientable atlas, its pullback along `p` gives back `φ`, and it is the only isomorphism
`ι_I^* F ≅ 𝓛_I` that does so, since the general descent has both properties
(`pullback_map_invariantPushforwardIsoOfPullbackIso_hom_comp_fromPullbackInvariantPushforward`,
`invariantPushforwardIsoOfPullbackIso_eq_iff`); so `virtualOrientationSheafChartIso` descends to
`virtualOrientationSheafFootprintPullbackIso`.

A family of such isomorphisms `φ I`, over all finite `I`, that is moreover compatible with the
slice maps as the chart isomorphisms are (`IsCompatibleChartIsoFamily`) gives a morphism
`F ⟶ 𝔬_X`: the descended isomorphisms give, by the adjunction of pullback and pushforward along
`ι_I`, morphisms `F ⟶ ι_I_* 𝓛_I`, and these form a compatible family in the sense of
`IsCompatibleOrientationFamily`, so that `virtualOrientationSheafLift` applies. The compatibility
is checked on germs at the points of `Z_J` over an open `U ⊆ V_I ∩ V_J`, which all lie in
`W_IJ`, by the same steps as for `virtualOrientationSheafChartIso_footprint` in the other
direction. For a locally orientable atlas, the pullback of this morphism along `ψ_I`, followed by
`virtualOrientationSheafChartIso`, is `φ I`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafFootprintPullbackIso`: the pullback of
  `𝔬_X` to the regular footprint `V_I` is `chartOrientationSheaf 𝒜 k I`, for every atlas; on
  germs it takes the `I`-th component
  (`stalkFunctor_map_virtualOrientationSheafFootprintPullbackIso_hom_stalkPullbackIso_hom_germ`).
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafChartIso`: for a locally orientable
  atlas, the isomorphism `ψ_I^* 𝔬_X ≅ o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I`.
* `stalkFunctor_map_virtualOrientationSheafChartIso_hom_stalkPullbackIso_hom_germ`: on germs, it
  sends the germ of a section of `𝔬_X` to the germ of its `I`-th component, read as a
  `Γ_I`-invariant section of `o_(X_I^reg) ⊗ o_(E_I)^∨`; and
  `stalkFunctor_map_pullback_map_virtualOrientationSheafChartIso_hom_stalkPullbackIso_hom_germ`,
  the same for its pullback along any continuous map into `Z_I`.
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafChartIso_equivariant`: it commutes
  with the action of `Γ_I`.
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafChartIso_footprint`: for `I ⊆ J`, the
  isomorphisms for `I` and `J` are compatible with `ψ_IJ` through
  `regZeroSetSliceOrientationIso`.
* `TauCeti.ImplicitAtlasWithBoundary.footprintPullbackIsoOfChartIso`: the isomorphism
  `ι_I^* F ≅ 𝓛_I` that an equivariant isomorphism `φ : ψ_I^* F ≅ 𝓕_I` descends to, described on
  germs by `stalkFunctor_map_footprintPullbackIsoOfChartIso_hom_stalkPullbackIso_hom_germ` and on
  sections by `coe_invariantPushforwardObjEquiv_footprintPullbackIsoOfChartIso_hom_app_apply`. For a
  locally orientable atlas, its pullback gives back `φ`
  (`pullbackCompIsoOfEq_symm_app_trans_footprintPullbackIsoOfChartIso`), it is the only
  isomorphism that does (`footprintPullbackIsoOfChartIso_eq_iff`), and for
  `virtualOrientationSheafChartIso` it is `virtualOrientationSheafFootprintPullbackIso`
  (`footprintPullbackIsoOfChartIso_virtualOrientationSheafChartIso`).
* `TauCeti.ImplicitAtlasWithBoundary.IsCompatibleChartIsoFamily`: the compatibility of a family
  of isomorphisms `ψ_I^* F ≅ 𝓕_I` with the slice maps, which the chart isomorphisms of `𝔬_X` have
  (`isCompatibleChartIsoFamily_virtualOrientationSheafChartIso`).
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafHomOfChartIso`: the morphism
  `F ⟶ 𝔬_X` given by a compatible family of equivariant isomorphisms `φ I`, with components the
  adjoints of their descended isomorphisms
  (`isCompatibleOrientationFamily_homEquiv_footprintPullbackIsoOfChartIso`,
  `virtualOrientationSheafHomOfChartIso_π`); for a locally orientable atlas, its pullback along
  `ψ_I` followed by `virtualOrientationSheafChartIso` is `φ I`
  (`pullback_map_virtualOrientationSheafHomOfChartIso_comp_virtualOrientationSheafChartIso_hom`),
  and it is the only morphism `F ⟶ 𝔬_X` with this property
  (`eq_virtualOrientationSheafHomOfChartIso_iff`).
* `TauCeti.ImplicitAtlasWithBoundary.hom_ext_of_pullback_regZeroSetToBase_map` and
  `TauCeti.ImplicitAtlasWithBoundary.isIso_of_isIso_pullback_regZeroSetToBase_map`: a
  morphism of sheaves of `k`-modules on `X` is determined by its pullbacks along the maps
  `ψ_I : Z_I → X`, and is an isomorphism once they all are. These maps cover `X`
  (`exists_regZeroSetToBase_eq`), so this is the case of
  `TopCat.Sheaf.jointlyFaithful_pullback` and `TopCat.Sheaf.jointlyReflectIsomorphisms_pullback`.
* `TauCeti.ImplicitAtlasWithBoundary.existsUnique_virtualOrientationSheafIso`: for a locally
  orientable atlas, a sheaf `F` with a compatible family of equivariant isomorphisms
  `ψ_I^* F ≅ 𝓕_I` is isomorphic to `𝔬_X` by exactly one isomorphism that carries them to the
  chart isomorphisms. That isomorphism is
  `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafIsoOfChartIso`, the morphism
  `virtualOrientationSheafHomOfChartIso`, an isomorphism by the second criterion above
  (`isIso_virtualOrientationSheafHomOfChartIso`); the uniqueness is the first criterion, through
  `eq_virtualOrientationSheafHomOfChartIso_iff`.

Neither the invertibility of the orders of the groups `Γ_α` nor any hypothesis on `X` is used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  (implicit atlases with boundary), 4.1.1 (the orientation line of a real vector space), 4.1.2
  (locally orientable implicit atlases) and 4.1.3 (the virtual orientation sheaf and its
  `Γ_I`-equivariant isomorphisms with `o_(X_I^reg) ⊗ o_(E_I)^∨` over the regular zeros of `s_I`),
  and Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

open CategoryTheory Opposite TopCat TopologicalSpace SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

/-- **The virtual orientation sheaf on a regular footprint.** The pullback of the virtual
orientation sheaf `virtualOrientationSheaf 𝒜 k` along the inclusion of the regular footprint `V_I`
into `X` is the chart orientation sheaf `chartOrientationSheaf 𝒜 k I`: the pullback along the open
inclusion is the restriction to `V_I` (Tau Ceti's `CategoryTheory.Adjunction.sheafPullbackIso` for
the adjunction `IsOpenMap.adjunction` of the inclusion), which
`virtualOrientationSheafFootprintIso` identifies with the restriction of the pushforward of
`chartOrientationSheaf 𝒜 k I` to `X`, that is with `chartOrientationSheaf 𝒜 k I`
(`IsOpen.sheafRestrictPushforwardIso`). -/
noncomputable def virtualOrientationSheafFootprintPullbackIso (I : Finset A) :
    (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.virtualOrientationSheaf k) ≅ 𝒜.chartOrientationSheaf k I :=
  ((⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X)).isOpenEmbedding_ofHomVal
      |>.isOpenMap.adjunction.sheafPullbackIso (ModuleCat.{w} k)
        (Opens.grothendieckTopology (TopCat.of (⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ :
          Opens (TopCat.of X)))) (Opens.grothendieckTopology (TopCat.of X))).app
      (𝒜.virtualOrientationSheaf k) ≪≫
    𝒜.virtualOrientationSheafFootprintIso k I ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ subset_rfl ≪≫
    (𝒜.isOpen_footprint I).sheafRestrictPushforwardIso _

/-- `virtualOrientationSheafFootprintPullbackIso` is `CategoryTheory.Adjunction.sheafPullbackIso`
for `IsOpenMap.adjunction`, followed by `virtualOrientationSheafFootprintIso` and
`IsOpen.sheafRestrictPushforwardIso`. -/
theorem virtualOrientationSheafFootprintPullbackIso_def (I : Finset A) :
    𝒜.virtualOrientationSheafFootprintPullbackIso k I =
      ((⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X)).isOpenEmbedding_ofHomVal
          |>.isOpenMap.adjunction.sheafPullbackIso (ModuleCat.{w} k)
        (Opens.grothendieckTopology (TopCat.of (⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ :
          Opens (TopCat.of X)))) (Opens.grothendieckTopology (TopCat.of X))).app
          (𝒜.virtualOrientationSheaf k) ≪≫
        𝒜.virtualOrientationSheafFootprintIso k I ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩
          subset_rfl ≪≫
        (𝒜.isOpen_footprint I).sheafRestrictPushforwardIso _ :=
  (rfl)

/-- The forward map of `virtualOrientationSheafFootprintPullbackIso` is the morphism that the
adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` of the inclusion of `V_I` attaches to the
projection `virtualOrientationSheafπ 𝒜 k I` of the virtual orientation sheaf to the pushforward of
`chartOrientationSheaf 𝒜 k I`. -/
theorem virtualOrientationSheafFootprintPullbackIso_hom (I : Finset A) :
    (𝒜.virtualOrientationSheafFootprintPullbackIso k I).hom =
      ((Sheaf.pullbackPushforwardAdjunction _
        (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).homEquiv _ _).symm
          (𝒜.virtualOrientationSheafπ k I) := by
  set V : Opens (TopCat.of X) := ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩
  rw [virtualOrientationSheafFootprintPullbackIso_def, IsOpen.sheafRestrictPushforwardIso_def]
  -- `exact`: `rw` cannot reach the composite, whose middle factor is typed through
  -- `Opens.sheafRestrict` and its first through the pullback along the open inclusion
  exact ((Iso.trans_hom _ _).trans <| congrArg (_ ≫ ·) <| (Iso.trans_hom _ _).trans <|
    congrArg (· ≫ _) (𝒜.virtualOrientationSheafFootprintIso_hom k I V subset_rfl)).trans
      (V.pullbackPushforwardAdjunction_homEquiv_symm_eq_sheafPullbackIso_hom_app_comp
        (𝒜.virtualOrientationSheafπ k I)).symm

/-- **The virtual orientation sheaf on a regular footprint, on germs.** Through
`TopCat.Sheaf.stalkPullbackIso` along the inclusion `ι_I` of `V_I` into `X`, the map of
`virtualOrientationSheafFootprintPullbackIso` on the stalks at a point `x` of `V_I` sends the germ
at `x` of a section `σ` of `virtualOrientationSheaf 𝒜 k` over an open `U` of `X` to the germ at
`x` of its `I`-th component `virtualOrientationSheafπ 𝒜 k I`, a section of
`chartOrientationSheaf 𝒜 k I` over `ι_I⁻¹ U`. -/
theorem stalkFunctor_map_virtualOrientationSheafFootprintPullbackIso_hom_stalkPullbackIso_hom_germ
    {I : Finset A} (U : Opens (TopCat.of X)) (x : TopCat.of (𝒜.footprint I))
    (hx : ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)) x ∈ U)
    (σ : (𝒜.virtualOrientationSheaf k).obj.obj (op U)) :
    (Presheaf.stalkFunctor _ x).map (𝒜.virtualOrientationSheafFootprintPullbackIso k I).hom.hom
        ((Sheaf.stalkPullbackIso (ModuleCat k) (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
          (𝒜.virtualOrientationSheaf k) x).hom
            ((𝒜.virtualOrientationSheaf k).presheaf.germ U _ hx σ)) =
      (𝒜.chartOrientationSheaf k I).presheaf.germ
        ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U) x
        (Opens.mem_map.2 hx) ((𝒜.virtualOrientationSheafπ k I).hom.app (op U) σ) := by
  rw [virtualOrientationSheafFootprintPullbackIso_hom,
    Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm_apply]

/-- **The virtual orientation sheaf on a chart.** For a locally orientable atlas with boundary
`𝒜`, the pullback of the virtual orientation sheaf `virtualOrientationSheaf 𝒜 k` along the map
`Z_I → X` from the regular zero set, the footprint map `Z_I → V_I` followed by the inclusion of
`V_I`, is isomorphic to the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of
`regZeroSetOrientationEquivariantStructure 𝒜 k I` on `Z_I`. It commutes with the action of `Γ_I`
(`virtualOrientationSheafChartIso_equivariant`), and for `I ⊆ J` the isomorphisms for `I` and `J`
are compatible with the footprint map `ψ_IJ` through `regZeroSetSliceOrientationIso`
(`virtualOrientationSheafChartIso_footprint`).

Milestone: *Virtual orientation sheaf* (`2JTFD`, `TRYF2@1`), the equivariant isomorphisms of the
virtual orientation sheaf with the sheaves on the charts, compatible with the maps between the
charts. -/
noncomputable def virtualOrientationSheafChartIso (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj (𝒜.virtualOrientationSheaf k) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I) :=
  (Sheaf.pullbackCompIsoOfEq _ (𝒜.regZeroSetToBase_def I).symm).symm.app
    (𝒜.virtualOrientationSheaf k) ≪≫
    (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).mapIso
      (𝒜.virtualOrientationSheafFootprintPullbackIso k I) ≪≫
    𝒜.chartOrientationSheafPullbackIso k h I

/-- `virtualOrientationSheafChartIso` is the inverse of `TopCat.Sheaf.pullbackCompIsoOfEq`,
followed by the pullback along the footprint map of
`virtualOrientationSheafFootprintPullbackIso` and by `chartOrientationSheafPullbackIso`. -/
theorem virtualOrientationSheafChartIso_def (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    𝒜.virtualOrientationSheafChartIso k h I =
      (Sheaf.pullbackCompIsoOfEq _ (𝒜.regZeroSetToBase_def I).symm).symm.app
        (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).mapIso
          (𝒜.virtualOrientationSheafFootprintPullbackIso k I) ≪≫
        𝒜.chartOrientationSheafPullbackIso k h I :=
  (rfl)

open EquivariantStructure in
/-- **The virtual orientation sheaf on a chart, on germs.** Write `q : Z_I → X` for the footprint
map followed by the inclusion of `V_I`. Through `TopCat.Sheaf.stalkPullbackIso` along `q`, the map
of `virtualOrientationSheafChartIso` on the stalks at a point `y` of `Z_I` sends the germ at `q y`
of a section `σ` of `virtualOrientationSheaf 𝒜 k` over an open `U` of `X` to the germ at `y` of
the `I`-th component `virtualOrientationSheafπ 𝒜 k I` of `σ`, a section of
`chartOrientationSheaf 𝒜 k I` over `V_I ∩ U`, read (`chartOrientationSheaf_def`,
`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`) as a `Γ_I`-invariant
section of `o_(X_I^reg) ⊗ o_(E_I)^∨` over `q⁻¹ U`. -/
theorem stalkFunctor_map_virtualOrientationSheafChartIso_hom_stalkPullbackIso_hom_germ
    (h : 𝒜.IsLocallyOrientable) {I : Finset A} (U : Opens (TopCat.of X))
    (y : TopCat.of (𝒜.regZeroSet I))
    (hy : 𝒜.regZeroSetToBase I y ∈ U)
    (σ : (𝒜.virtualOrientationSheaf k).obj.obj (op U)) :
    (Presheaf.stalkFunctor _ y).map (𝒜.virtualOrientationSheafChartIso k h I).hom.hom
        ((Sheaf.stalkPullbackIso (ModuleCat k) (𝒜.regZeroSetToBase I)
          (𝒜.virtualOrientationSheaf k) y).hom
            ((𝒜.virtualOrientationSheaf k).presheaf.germ U _ hy σ)) =
      (TopCat.Sheaf.presheaf ((sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I))).germ
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
          ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U)) y
          ((𝒜.map_regZeroSetToBase_obj I U).le hy)
        ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv _
          (𝒜.regZeroSetFootprint_restrictAction I)
            ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U)
            ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app (op _)
              ((𝒜.virtualOrientationSheafπ k I).hom.app (op U) σ)) :
          ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
              (𝒜.regZeroSetOrientationSheaf k I)).obj.obj
            (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
              ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U)))) := by
  -- on stalks, `pullbackCompIsoOfEq` is the identification of the stalks at the equal points
  -- `q y` and `ι (p y)`, read through `stalkPullbackIso`
  have h₁ := ConcreteCategory.congr_hom
    (Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq
      (ofHom (𝒜.regZeroSetFootprint I)) (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
      (𝒜.regZeroSetToBase_def I).symm (𝒜.virtualOrientationSheaf k) y)
    ((𝒜.virtualOrientationSheaf k).presheaf.germ U _ hy σ)
  have hy' :
      ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)) (ofHom (𝒜.regZeroSetFootprint I) y) ∈ U :=
    (𝒜.map_regZeroSetToBase_obj I U).le hy
  -- and the pullback of a morphism acts on stalks as the morphism does
  have h₂ := ConcreteCategory.congr_hom
    (Sheaf.stalkPullbackIso_hom_naturality (ofHom (𝒜.regZeroSetFootprint I))
      (𝒜.virtualOrientationSheafFootprintPullbackIso k I).hom y)
      ((Sheaf.stalkPullbackIso (ModuleCat k) (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
        (𝒜.virtualOrientationSheaf k) _).hom
          ((𝒜.virtualOrientationSheaf k).presheaf.germ U _ hy' σ))
  simp only [ConcreteCategory.comp_apply] at h₁ h₂
  have e : 𝒜.regZeroSetToBase I y =
      ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)) (ofHom (𝒜.regZeroSetFootprint I) y) := by
    rw [ImplicitAtlas.Core.regZeroSetToBase_def, ConcreteCategory.comp_apply]
  rw [Presheaf.germ_comp_eqToHom_stalk_apply _ e] at h₁
  rw [virtualOrientationSheafChartIso_def, Iso.trans_hom, Iso.trans_hom,
    Sheaf.stalkFunctor_map_comp_hom_apply, Iso.app_hom, Iso.symm_hom, h₁,
    Sheaf.stalkFunctor_map_comp_hom_apply, Functor.mapIso_hom, ← h₂]
  -- `erw`: the point `(p ≫ ι) y` of the germ is `ι (p y)` only by unfolding the composite
  erw [
    stalkFunctor_map_virtualOrientationSheafFootprintPullbackIso_hom_stalkPullbackIso_hom_germ,
    stalkFunctor_map_chartOrientationSheafPullbackIso_hom_stalkPullbackIso_hom_germ]

open EquivariantStructure in
/-- **The pulled back chart isomorphism, on germs.** Write `q : Z_I → X` for the footprint map
followed by the inclusion of `V_I`, and let `f : W → Z_I` be a continuous map. Through
`TopCat.Sheaf.stalkPullbackIso` along `f` and along `q`, the map of the pullback along `f` of
`virtualOrientationSheafChartIso` on the stalks at a point `z` of `W` sends the germ at `q (f z)`
of a section `σ` of `virtualOrientationSheaf 𝒜 k` over an open `U` of `X` to the germ at `f z` that
`stalkFunctor_map_virtualOrientationSheafChartIso_hom_stalkPullbackIso_hom_germ` gives, read
through `TopCat.Sheaf.stalkPullbackIso` along `f`. -/
theorem stalkFunctor_map_pullback_map_virtualOrientationSheafChartIso_hom_stalkPullbackIso_hom_germ
    (h : 𝒜.IsLocallyOrientable) {I : Finset A} {W : TopCat.{w}}
    (f : W ⟶ TopCat.of (𝒜.regZeroSet I)) (U : Opens (TopCat.of X)) (z : W)
    (hy : 𝒜.regZeroSetToBase I (f z) ∈ U)
    (σ : (𝒜.virtualOrientationSheaf k).obj.obj (op U)) :
    (Presheaf.stalkFunctor _ z).map ((Sheaf.pullback _ f).map
        (𝒜.virtualOrientationSheafChartIso k h I).hom).hom
        ((Sheaf.stalkPullbackIso (ModuleCat k) f _ z).hom
          ((Sheaf.stalkPullbackIso (ModuleCat k) (𝒜.regZeroSetToBase I)
            (𝒜.virtualOrientationSheaf k) (f z)).hom
            ((𝒜.virtualOrientationSheaf k).presheaf.germ U _ hy σ))) =
      (Sheaf.stalkPullbackIso (ModuleCat k) f _ z).hom
        ((TopCat.Sheaf.presheaf ((sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I))).germ
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
            ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U)) (f z)
            ((𝒜.map_regZeroSetToBase_obj I U).le hy)
          ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv _
            (𝒜.regZeroSetFootprint_restrictAction I)
              ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U)
              ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app (op _)
                ((𝒜.virtualOrientationSheafπ k I).hom.app (op U) σ)) :
            ((sheafCompose _
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
                (𝒜.regZeroSetOrientationSheaf k I)).obj.obj
              (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
                ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U))))) := by
  -- the pullback of a morphism acts on stalks as the morphism does
  have h₁ := ConcreteCategory.congr_hom (Sheaf.stalkPullbackIso_hom_naturality f
    (𝒜.virtualOrientationSheafChartIso k h I).hom z)
    ((Sheaf.stalkPullbackIso _ (𝒜.regZeroSetToBase I) (𝒜.virtualOrientationSheaf k) _).hom
      ((𝒜.virtualOrientationSheaf k).presheaf.germ U _ hy σ))
  simp only [ConcreteCategory.comp_apply] at h₁
  rw [← h₁, stalkFunctor_map_virtualOrientationSheafChartIso_hom_stalkPullbackIso_hom_germ]

/-- **The chart isomorphisms are equivariant.** The forward map of
`virtualOrientationSheafChartIso` commutes with the action of `Γ_I`, for the equivariant structure
`SymplecticGeometry.EquivariantStructure.pullbackTrivial` on the pullback of
`virtualOrientationSheaf 𝒜 k`, which comes from the trivial action on `X`, and
`regZeroSetOrientationEquivariantStructure 𝒜 k I` on `Z_I`. The inverse is equivariant by
`SymplecticGeometry.EquivariantStructure.IsHom.inv`. -/
theorem virtualOrientationSheafChartIso_equivariant (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial (𝒜.virtualOrientationSheaf k) _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I)
      (𝒜.virtualOrientationSheafChartIso k h I).hom := by
  rw [virtualOrientationSheafChartIso_def, Iso.trans_hom, Iso.trans_hom]
  exact (EquivariantStructure.isHom_pullbackCompIsoOfEq_inv_app_pullback_trivial _ _
    (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.regZeroSetToBase_def I).symm).comp
      (((EquivariantStructure.isHom_trivial _ _).pullback _ _).comp
        (𝒜.isHom_chartOrientationSheafPullbackIso_hom k h I))

/-- **The chart isomorphisms are compatible with the slice maps.** For `I ⊆ J`, write
`W_IJ = regZeroSetSlice h ⊆ Z_J`, `w : W_IJ → Z_J` for its inclusion and
`ψ = regZeroSetSliceFootprint h : W_IJ → Z_I`. The pullback along `w` of
`virtualOrientationSheafChartIso` for `J`, followed by `regZeroSetSliceOrientationIso 𝒜 k h`, is
the pullback along `ψ` of `virtualOrientationSheafChartIso` for `I`, once the two pullbacks of
`virtualOrientationSheaf 𝒜 k` to `W_IJ`, along the equal maps `W_IJ → Z_J → X` and
`W_IJ → Z_I → X` (`ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetToBase`), are
identified by `TopCat.Sheaf.pullbackCompIsoOfComm`. -/
theorem virtualOrientationSheafChartIso_footprint (hA : 𝒜.IsLocallyOrientable) {I J : Finset A}
    (h : I ⊆ J) :
    (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).mapIso
        (𝒜.virtualOrientationSheafChartIso k hA J) ≪≫ 𝒜.regZeroSetSliceOrientationIso k h =
      (Sheaf.pullbackCompIsoOfComm _
          (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetToBase h)).app
          (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (𝒜.regZeroSetSliceFootprint h))).mapIso
          (𝒜.virtualOrientationSheafChartIso k hA I) := by
  -- compare the two maps on the stalks at a point `z` of `W_IJ`, on the germ of a section `σ` of
  -- `𝔬_X` over an open `U` around the image `x` of `z` in `X`
  refine Iso.ext (Sheaf.hom_ext_of_stalkFunctor_map fun z ↦ ?_)
  rw [← cancel_epi ((Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal
      (𝒜.regZeroSetSlice h))) _ z).hom),
    ← cancel_epi ((Sheaf.stalkPullbackIso _ (𝒜.regZeroSetToBase J)
      (𝒜.virtualOrientationSheaf k) _).hom)]
  refine Presheaf.stalk_hom_ext _ fun U hU ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  have e : 𝒜.regZeroSetToBase J (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z) =
        𝒜.regZeroSetToBase I (ofHom (𝒜.regZeroSetSliceFootprint h) z) :=
    ConcreteCategory.congr_hom
      (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetToBase h) z
  -- `x` lies in `W = V_I ∩ V_J`, so `σ` may be restricted to the image of an open `D` of `W`
  set W : Opens (TopCat.of X) :=
    ⟨𝒜.footprint I ∩ 𝒜.footprint J, (𝒜.isOpen_footprint I).inter (𝒜.isOpen_footprint J)⟩
  have hWI : (W : Set X) ⊆ 𝒜.footprint I := Set.inter_subset_left
  have hWJ : (W : Set X) ⊆ 𝒜.footprint J := Set.inter_subset_right
  set D : Opens W := (Opens.map W.ofHomVal).obj U
  have hDU : W.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D ≤ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have hzD : 𝒜.regZeroSetToBase J (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z) ∈
        W.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D :=
    ⟨⟨_, 𝒜.coe_regZeroSetFootprint_regZeroSetSliceFootprint h z ▸
      (𝒜.regZeroSetFootprint I (𝒜.regZeroSetSliceFootprint h z)).property,
      (𝒜.regZeroSetFootprint J z).property⟩,
      by rwa [ImplicitAtlas.Core.regZeroSetToBase_apply] at hU,
      (ImplicitAtlas.Core.regZeroSetToBase_apply _ _ _).symm⟩
  simp only [ConcreteCategory.comp_apply]
  rw [← Presheaf.germ_res_apply _ (homOfLE hDU) _ hzD]
  -- the slice comparison on the germ of the `J`-th component of `σ`, written as the `I`-th one
  -- followed by `chartOrientationSheafRestrictIso`
  have h₁ :=
    𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso
      k h W hWI hWJ D ((W.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I)).hom.app (op D)
        ((𝒜.virtualOrientationSheaf k).presheaf.map (homOfLE hDU).op σ)) z
        ((𝒜.map_regZeroSetToBase_obj J _).le hzD)
  have hIJ := ConcreteCategory.congr_hom (congrArg (fun f ↦ f.hom.app (op D))
    (𝒜.sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafRestrictIso_hom k h W
      hWI hWJ)) ((𝒜.virtualOrientationSheaf k).presheaf.map (homOfLE hDU).op σ)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at hIJ
  -- `erw`: the section is one of `𝔬_X` over the image of `D`, while the composite is typed through
  -- the sections of the restriction of `𝔬_X` to `W` over `D` (`Opens.sheafRestrict_obj_obj_obj'`)
  erw [ConcreteCategory.comp_apply] at hIJ
  rw [hIJ] at h₁
  -- the left side: the pullback along `w` of the chart isomorphism for `J` acts on stalks as that
  -- isomorphism does at `w z`, where it takes the germ of the `J`-th component of `σ`
  rw [Iso.trans_hom, Iso.trans_hom, Sheaf.stalkFunctor_map_comp_hom_apply,
    Sheaf.stalkFunctor_map_comp_hom_apply, Functor.mapIso_hom, Iso.app_hom, Functor.mapIso_hom]
  rw [stalkFunctor_map_pullback_map_virtualOrientationSheafChartIso_hom_stalkPullbackIso_hom_germ]
  -- `rfl`: the components of `Opens.sheafRestrict.map` are those of the morphism, and the
  -- `eqToHom`s of `Opens.sheafRestrict_obj_obj_obj'` and `TopCat.Sheaf.pushforward_obj_obj_obj`
  -- in `h₁` are identities
  refine Eq.trans (by rfl) (h₁.trans ?_)
  -- the right side: on stalks, `pullbackCompIsoOfComm` identifies the stalks of `𝔬_X` at the
  -- two equal images of `z` in `X`
  have h₃ := ConcreteCategory.congr_hom
    (Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfComm_hom_app
      (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetToBase h)
      (𝒜.virtualOrientationSheaf k) z)
    ((𝒜.virtualOrientationSheaf k).presheaf.germ _ _ hzD
      ((𝒜.virtualOrientationSheaf k).presheaf.map (homOfLE hDU).op σ))
  simp only [ConcreteCategory.comp_apply] at h₃
  rw [h₃, Presheaf.germ_comp_eqToHom_stalk_apply _ e]
  -- then the pullback along `ψ` of the chart isomorphism for `I` takes the germ of the `I`-th
  -- component of `σ`
  rw [stalkFunctor_map_pullback_map_virtualOrientationSheafChartIso_hom_stalkPullbackIso_hom_germ]
  -- `rfl`: as above, the two sides differ by the components of `Opens.sheafRestrict.map` and
  -- identity `eqToHom`s
  rfl

/-- **A chart isomorphism descended to the regular footprint.** Let `F` be a sheaf of `k`-modules
on `X`, write `q : Z_I → X` for the footprint map `p : Z_I → V_I` followed by the inclusion `ι` of
`V_I`, and let `φ : q^* F ≅ o_(X_I^reg) ⊗ o_(E_I)^∨` be an isomorphism on `Z_I` that commutes with
the action of `Γ_I`, for the structure `SymplecticGeometry.EquivariantStructure.pullbackTrivial`
on `q^* F` and `regZeroSetOrientationEquivariantStructure 𝒜 k I`. Then `ι^* F` is isomorphic to
`chartOrientationSheaf 𝒜 k I`: the map `p` is open and onto, with the `Γ_I`-orbits as fibres, so
`φ`, after `TopCat.Sheaf.pullbackCompIsoOfEq`, descends along `p` to an isomorphism of `ι^* F`
with the sheaf of `Γ_I`-invariant sections of the pushforward of `o_(X_I^reg) ⊗ o_(E_I)^∨`
(`SymplecticGeometry.EquivariantStructure.invariantPushforwardIsoOfPullbackIso`), which is
`chartOrientationSheaf 𝒜 k I`. Pulled back along `p`, it gives back `φ` when the atlas is locally
orientable (`pullbackCompIsoOfEq_symm_app_trans_footprintPullbackIsoOfChartIso`), and then, for
the virtual orientation sheaf and `virtualOrientationSheafChartIso`, it is
`virtualOrientationSheafFootprintPullbackIso`
(`footprintPullbackIsoOfChartIso_virtualOrientationSheafChartIso`). -/
noncomputable def footprintPullbackIsoOfChartIso {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    {I : Finset A}
    (φ : (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) φ.hom) :
    (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj F ≅
      𝒜.chartOrientationSheaf k I :=
  (𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardIsoOfPullbackIso _
      (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.isOpenMap_regZeroSetFootprint I)
      (𝒜.surjective_regZeroSetFootprint I)
      (fun _ _ hyz ↦ 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq hyz)
      ((Sheaf.pullbackCompIsoOfEq _ (𝒜.regZeroSetToBase_def I).symm).app F ≪≫ φ)
      ((EquivariantStructure.isHom_pullbackCompIsoOfEq_hom_app_pullback_trivial F _
        (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.regZeroSetToBase_def I).symm).comp hφ) ≪≫
    eqToIso (𝒜.chartOrientationSheaf_def k I).symm

/-- `footprintPullbackIsoOfChartIso` is
`SymplecticGeometry.EquivariantStructure.invariantPushforwardIsoOfPullbackIso` for the footprint
map, of `TopCat.Sheaf.pullbackCompIsoOfEq` followed by `φ`, followed by
`chartOrientationSheaf_def`. -/
theorem footprintPullbackIsoOfChartIso_def {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    {I : Finset A}
    (φ : (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) φ.hom) :
    𝒜.footprintPullbackIsoOfChartIso k φ hφ =
      (𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardIsoOfPullbackIso _
          (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.isOpenMap_regZeroSetFootprint I)
          (𝒜.surjective_regZeroSetFootprint I)
          (fun _ _ hyz ↦ 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq hyz)
          ((Sheaf.pullbackCompIsoOfEq _ (𝒜.regZeroSetToBase_def I).symm).app F ≪≫ φ)
          ((EquivariantStructure.isHom_pullbackCompIsoOfEq_hom_app_pullback_trivial F _
            (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.regZeroSetToBase_def I).symm).comp hφ) ≪≫
        eqToIso (𝒜.chartOrientationSheaf_def k I).symm :=
  (rfl)

open EquivariantStructure in
/-- **A descended chart isomorphism, on sections.** Write `q : Z_I → X` for the footprint map
followed by the inclusion `ι` of `V_I`. For a section `σ` of `F` over an open `U` of `X`, the
section of `chartOrientationSheaf 𝒜 k I` over `ι⁻¹ U` that `footprintPullbackIsoOfChartIso` sends
the pullback of `σ` along `ι` to is, read (`chartOrientationSheaf_def`,
`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`) as a `Γ_I`-invariant
section of `o_(X_I^reg) ⊗ o_(E_I)^∨` over `p⁻¹ (ι⁻¹ U)`, the image under `φ` of the pullback of `σ`
along `q`, restricted from `q⁻¹ U` to the equal open set `p⁻¹ (ι⁻¹ U)`. -/
theorem coe_invariantPushforwardObjEquiv_footprintPullbackIsoOfChartIso_hom_app_apply
    {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)} {I : Finset A}
    (φ : (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) φ.hom)
    (U : Opens (TopCat.of X)) (σ : F.obj.obj (op U)) :
    ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv _
        (𝒜.regZeroSetFootprint_restrictAction I) _
          ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app (op _)
            ((𝒜.footprintPullbackIsoOfChartIso k φ hφ).hom.hom.app _
              ((Sheaf.pullbackPushforwardUnit (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
                F).app (op U) σ))) :
        ((sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I)).obj.obj
          (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
            ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U)))) =
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I)).obj.map
        (homOfLE (𝒜.map_regZeroSetToBase_obj I U).ge).op
        (φ.hom.hom.app (op ((Opens.map (𝒜.regZeroSetToBase I)).obj U))
          ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetToBase I) F).app (op U) σ)) := by
  rw [footprintPullbackIsoOfChartIso_def]
  -- `chartOrientationSheaf 𝒜 k I` is the sheaf of invariant sections only through
  -- `chartOrientationSheaf_def`, so generalize it to substitute the equation
  generalize 𝒜.chartOrientationSheaf_def k I = e
  revert e
  generalize 𝒜.chartOrientationSheaf k I = L
  rintro rfl
  -- the statement uses `q` only through `q = p ≫ ι` and its `Γ_I`-invariance, so generalize it
  revert φ hφ
  generalize 𝒜.regZeroSetToBase_restrictAction I = hr
  generalize 𝒜.map_regZeroSetToBase_obj I U = hU
  generalize 𝒜.regZeroSetToBase_def I = hq
  revert hr hU hq
  generalize 𝒜.regZeroSetToBase I = q
  rintro hr hU rfl φ hφ
  have e := Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app_apply _ _
    (Eq.refl (ofHom (𝒜.regZeroSetFootprint I) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.footprint I))))
    F U σ
  rw [eqToHom_refl, CategoryTheory.Functor.map_id] at e
  -- the restriction from `q⁻¹ U` to the equal open set `p⁻¹ (ι⁻¹ U)` is the identity
  rw [show (homOfLE hU.ge).op = 𝟙 (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
      ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U))) from rfl]
  refine Eq.trans ?_ ((ConcreteCategory.id_apply _).symm.trans
    (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id _ _).symm _))
  rw [eqToHom_refl, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app,
    ConcreteCategory.id_apply, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id,
    coe_invariantPushforwardObjEquiv_invariantPushforwardIsoOfPullbackIso_hom_app_apply,
    Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ← e.trans (ConcreteCategory.id_apply _)]
  -- `pullbackCompIsoOfEq` followed by its inverse is the identity
  exact congrArg _ (((sheafToPresheaf _ _).mapIso
    ((Sheaf.pullbackCompIsoOfEq (ModuleCat k) (Eq.refl (ofHom (𝒜.regZeroSetFootprint I) ≫
      ofHom (ContinuousMap.subtypeVal (𝒜.footprint I))))).app F)).inv_hom_id_app_apply _ _)

open EquivariantStructure in
/-- **A descended chart isomorphism, on sections, through the adjunction.** Write `q : Z_I → X`
for the footprint map followed by the inclusion `ι` of `V_I`. For a section `σ` of `F` over an
open `U` of `X`, the morphism `F ⟶ ι_* (chartOrientationSheaf 𝒜 k I)` that
`TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to `footprintPullbackIsoOfChartIso` sends `σ`
to the section that, read (`TopCat.Sheaf.pushforward_obj_obj_obj`, `chartOrientationSheaf_def`,
`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`) as a `Γ_I`-invariant
section of `o_(X_I^reg) ⊗ o_(E_I)^∨` over `p⁻¹ (ι⁻¹ U)`, is the image under `φ` of the pullback
of `σ` along `q`, restricted from `q⁻¹ U` to the equal open set `p⁻¹ (ι⁻¹ U)`. -/
theorem coe_invariantPushforwardObjEquiv_homEquiv_footprintPullbackIsoOfChartIso_hom_app_apply
    {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)} {I : Finset A}
    (φ : (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) φ.hom)
    (U : Opens (TopCat.of X)) (σ : F.obj.obj (op U)) :
    ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
        (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) _
        ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app _
          (eqToHom (Sheaf.pushforward_obj_obj_obj
            (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I))) (𝒜.chartOrientationSheaf k I) U)
            ((((Sheaf.pullbackPushforwardAdjunction _
              (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).homEquiv _ _)
                (𝒜.footprintPullbackIsoOfChartIso k φ hφ).hom).hom.app (op U) σ))) :
        ((sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I)).obj.obj
          (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
            ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U)))) =
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I)).obj.map
        (homOfLE (𝒜.map_regZeroSetToBase_obj I U).ge).op
        (φ.hom.hom.app (op ((Opens.map (𝒜.regZeroSetToBase I)).obj U))
          ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetToBase I) F).app (op U) σ)) := by
  rw [← 𝒜.coe_invariantPushforwardObjEquiv_footprintPullbackIsoOfChartIso_hom_app_apply k φ hφ]
  congr 3
  -- the adjoint is the unit followed by the pushforward, whose components are those of the map
  rw [Adjunction.homEquiv_unit, Sheaf.pullbackPushforwardUnit_def]
  rfl

open EquivariantStructure in
/-- Reading a section of `chartOrientationSheaf 𝒜 k I` (`chartOrientationSheaf_def`,
`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`) as a `Γ_I`-invariant
section of `o_(X_I^reg) ⊗ o_(E_I)^∨` is injective. -/
theorem injective_coe_invariantPushforwardObjEquiv_chartOrientationSheaf (I : Finset A)
    (V : Opens (TopCat.of (𝒜.footprint I))) :
    Function.Injective fun t : (𝒜.chartOrientationSheaf k I).obj.obj (op V) ↦
      ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
          (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) V
          ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app (op V) t) :
        ((sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I)).obj.obj
          (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj V))) := by
  intro a b hab
  have := (EquivariantStructure.invariantPushforwardObjEquiv _ _ _ _).injective (Subtype.ext hab)
  simp only [ObjectProperty.eqToHom_hom, eqToHom_app] at this
  exact (ConcreteCategory.bijective_of_isIso _).1 this

open EquivariantStructure in
/-- **A descended chart isomorphism, on germs.** Write `q : Z_I → X` for the footprint map
followed by the inclusion `ι` of `V_I`. Through `TopCat.Sheaf.stalkPullbackIso` along `ι`, the map
of `footprintPullbackIsoOfChartIso` on the stalks at a point `x` of `V_I` sends the germ at `x` of
a section `σ` of `F` over an open `U` of `X` to the germ at `x` of the section `t` of
`chartOrientationSheaf 𝒜 k I` over `ι⁻¹ U` that is, read (`chartOrientationSheaf_def`,
`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`) as a `Γ_I`-invariant
section of `o_(X_I^reg) ⊗ o_(E_I)^∨` over `p⁻¹ (ι⁻¹ U)`, the image under `φ` of the pullback of
`σ`, restricted from `q⁻¹ U` to the equal open set `p⁻¹ (ι⁻¹ U)`. -/
theorem stalkFunctor_map_footprintPullbackIsoOfChartIso_hom_stalkPullbackIso_hom_germ
    {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)} {I : Finset A}
    (φ : (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) φ.hom)
    (U : Opens (TopCat.of X)) (x : TopCat.of (𝒜.footprint I))
    (hx : ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)) x ∈ U) (σ : F.obj.obj (op U))
    (t : (𝒜.chartOrientationSheaf k I).obj.obj
      (op ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U)))
    (ht : ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv _
        (𝒜.regZeroSetFootprint_restrictAction I) _
          ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app (op _) t) :
        ((sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I)).obj.obj
          (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
            ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U)))) =
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I)).obj.map
        (homOfLE (𝒜.map_regZeroSetToBase_obj I U).ge).op
        (φ.hom.hom.app (op ((Opens.map (𝒜.regZeroSetToBase I)).obj U))
          ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetToBase I) F).app (op U) σ))) :
    (Presheaf.stalkFunctor _ x).map (𝒜.footprintPullbackIsoOfChartIso k φ hφ).hom.hom
        ((Sheaf.stalkPullbackIso (ModuleCat k) (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
          F x).hom (F.presheaf.germ U _ hx σ)) =
      (𝒜.chartOrientationSheaf k I).presheaf.germ
        ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U) x
        (Opens.mem_map.2 hx) t := by
  rw [Sheaf.germ_stalkPullbackIso_hom_apply, Presheaf.stalkFunctor_map_germ_apply]
  congr 1
  exact (𝒜.injective_coe_invariantPushforwardObjEquiv_chartOrientationSheaf k I _ (ht.trans
    (𝒜.coe_invariantPushforwardObjEquiv_footprintPullbackIsoOfChartIso_hom_app_apply k φ hφ U
      σ).symm)).symm

open EquivariantStructure in
/-- **A descended chart isomorphism gives back the chart isomorphism.** For a locally orientable
atlas, the pullback along the footprint map `p : Z_I → V_I` of `footprintPullbackIsoOfChartIso`,
preceded by `TopCat.Sheaf.pullbackCompIsoOfEq` and followed by `chartOrientationSheafPullbackIso`,
is `φ`. -/
theorem pullbackCompIsoOfEq_symm_app_trans_footprintPullbackIsoOfChartIso
    (h : 𝒜.IsLocallyOrientable) {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)} {I : Finset A}
    (φ : (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) φ.hom) :
    (Sheaf.pullbackCompIsoOfEq _ (𝒜.regZeroSetToBase_def I).symm).symm.app F ≪≫
        (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).mapIso
          (𝒜.footprintPullbackIsoOfChartIso k φ hφ) ≪≫
        𝒜.chartOrientationSheafPullbackIso k h I = φ := by
  refine Iso.ext ?_
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, footprintPullbackIsoOfChartIso_def,
    chartOrientationSheafPullbackIso_hom, Iso.trans_hom, Functor.map_comp, Category.assoc,
    eqToIso.hom, eqToHom_map, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    pullback_map_invariantPushforwardIsoOfPullbackIso_hom_comp_fromPullbackInvariantPushforward,
    Iso.trans_hom, Iso.app_hom, Iso.app_hom, Iso.symm_hom, Iso.inv_hom_id_app_assoc]

/-- **A descended chart isomorphism is characterized by its pullback.** For a locally orientable
atlas, `footprintPullbackIsoOfChartIso` of `φ` is an isomorphism
`ψ : ι^* F ≅ chartOrientationSheaf 𝒜 k I` on `V_I` exactly when the pullback of `ψ` along the
footprint map, preceded by `TopCat.Sheaf.pullbackCompIsoOfEq` and followed by
`chartOrientationSheafPullbackIso`, is `φ`. -/
theorem footprintPullbackIsoOfChartIso_eq_iff (h : 𝒜.IsLocallyOrientable)
    {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)} {I : Finset A}
    (φ : (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) φ.hom)
    (ψ : (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj F ≅
      𝒜.chartOrientationSheaf k I) :
    𝒜.footprintPullbackIsoOfChartIso k φ hφ = ψ ↔
      (Sheaf.pullbackCompIsoOfEq _ (𝒜.regZeroSetToBase_def I).symm).symm.app F ≪≫
        (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).mapIso ψ ≪≫
        𝒜.chartOrientationSheafPullbackIso k h I = φ := by
  refine ⟨?_, fun hψ ↦ ?_⟩
  · rintro rfl
    exact 𝒜.pullbackCompIsoOfEq_symm_app_trans_footprintPullbackIsoOfChartIso k h φ hφ
  -- the descent along the footprint map is the only isomorphism with the pullback of `φ`
  rw [footprintPullbackIsoOfChartIso_def,
    (EquivariantStructure.invariantPushforwardIsoOfPullbackIso_eq_iff _ _ _ _ _ _ _ _
      (ψ ≪≫ eqToIso (𝒜.chartOrientationSheaf_def k I))).2 ?_, Iso.trans_assoc, eqToIso_trans,
    eqToIso_refl, Iso.trans_refl]
  rw [← hψ, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom,
    Iso.symm_hom, Iso.hom_inv_id_app_assoc, Functor.mapIso_hom,
    chartOrientationSheafPullbackIso_hom, eqToIso.hom, Functor.map_comp, Category.assoc]

/-- **The descended chart isomorphism of the virtual orientation sheaf.** For a locally orientable
atlas, `footprintPullbackIsoOfChartIso` of `virtualOrientationSheafChartIso` is
`virtualOrientationSheafFootprintPullbackIso`. -/
theorem footprintPullbackIsoOfChartIso_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    𝒜.footprintPullbackIsoOfChartIso k (𝒜.virtualOrientationSheafChartIso k h I)
        (𝒜.virtualOrientationSheafChartIso_equivariant k h I) =
      𝒜.virtualOrientationSheafFootprintPullbackIso k I :=
  (𝒜.footprintPullbackIsoOfChartIso_eq_iff k h _ _ _).2
    (𝒜.virtualOrientationSheafChartIso_def k h I).symm

/-! ### The morphism to the virtual orientation sheaf from a family of chart isomorphisms -/

/-- A family of isomorphisms `φ I : ψ_I^* F ≅ o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zero sets
`Z_I`, over all finite `I`, from the pullbacks of a sheaf `F` on `X` along the maps
`ψ_I : Z_I → X`, is compatible with the slice maps when, for `I ⊆ J`, with
`W_IJ = regZeroSetSlice h ⊆ Z_J`, `w : W_IJ → Z_J` its inclusion and
`ψ_IJ = regZeroSetSliceFootprint h : W_IJ → Z_I`, the pullback along `w` of `φ J` followed by
`regZeroSetSliceOrientationIso 𝒜 k h` is the pullback along `ψ_IJ` of `φ I`, once the two pullbacks
of `F` to `W_IJ` are identified by `TopCat.Sheaf.pullbackCompIsoOfComm`. The chart isomorphisms
of the virtual orientation sheaf are such a family
(`isCompatibleChartIsoFamily_virtualOrientationSheafChartIso`), and every such family of
equivariant isomorphisms defines a morphism to it (`virtualOrientationSheafHomOfChartIso`). -/
def IsCompatibleChartIsoFamily {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I)) : Prop :=
  ∀ ⦃I J : Finset A⦄ (h : I ⊆ J),
    (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).mapIso (φ J) ≪≫
        𝒜.regZeroSetSliceOrientationIso k h =
      (Sheaf.pullbackCompIsoOfComm _
          (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetToBase h)).app F ≪≫
        (Sheaf.pullback _ (ofHom (𝒜.regZeroSetSliceFootprint h))).mapIso (φ I)

theorem isCompatibleChartIsoFamily_def {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I)) :
    𝒜.IsCompatibleChartIsoFamily k φ ↔ ∀ ⦃I J : Finset A⦄ (h : I ⊆ J),
      (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).mapIso (φ J) ≪≫
          𝒜.regZeroSetSliceOrientationIso k h =
        (Sheaf.pullbackCompIsoOfComm _
            (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetToBase h)).app F ≪≫
          (Sheaf.pullback _ (ofHom (𝒜.regZeroSetSliceFootprint h))).mapIso (φ I) :=
  Iff.rfl

/-- The chart isomorphisms `virtualOrientationSheafChartIso` of the virtual orientation sheaf of a
locally orientable atlas are compatible with the slice maps
(`virtualOrientationSheafChartIso_footprint`). -/
theorem isCompatibleChartIsoFamily_virtualOrientationSheafChartIso (h : 𝒜.IsLocallyOrientable) :
    𝒜.IsCompatibleChartIsoFamily k (𝒜.virtualOrientationSheafChartIso k h) :=
  (𝒜.isCompatibleChartIsoFamily_def k _).2 fun _ _ hIJ ↦
    𝒜.virtualOrientationSheafChartIso_footprint k h hIJ

/-- **Descended chart isomorphisms form a compatible family.** Let `φ I : ψ_I^* F ≅ 𝓕_I` be
isomorphisms that commute with the action of `Γ_I` and are compatible with the slice maps
(`IsCompatibleChartIsoFamily`). Then the morphisms `F ⟶ ι_I_* 𝓛_I` that the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` of the inclusion `ι_I` of `V_I` attaches to the
descended isomorphisms `footprintPullbackIsoOfChartIso` form a compatible family
(`IsCompatibleOrientationFamily`). This is checked on germs at the points of `Z_J` over an open
`U ⊆ V_I ∩ V_J`, which lie in `W_IJ` (`mem_regZeroSetSlice_iff_footprint_mem`), where
`stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso` turns
`chartOrientationSheafRestrictIso` into `regZeroSetSliceOrientationIso`. -/
theorem isCompatibleOrientationFamily_homEquiv_footprintPullbackIsoOfChartIso
    {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : ∀ I, EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) (φ I).hom)
    (hc : 𝒜.IsCompatibleChartIsoFamily k φ) :
    𝒜.IsCompatibleOrientationFamily k (fun I ↦ ((Sheaf.pullbackPushforwardAdjunction _
      (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).homEquiv _ _)
        (𝒜.footprintPullbackIsoOfChartIso k (φ I) (hφ I)).hom) := by
  refine (𝒜.isCompatibleOrientationFamily_def k _).2 fun I J h U hUI hUJ ↦ ?_
  ext ⟨D⟩ σ
  -- the section of the restriction of `ι_K_* 𝓛_K` to `U` that `σ` is sent to is, read as an
  -- invariant section of `𝓕_K`, the image under `φ K` of the pullback of `σ`
  have hK := fun K : Finset A ↦
    𝒜.coe_invariantPushforwardObjEquiv_homEquiv_footprintPullbackIsoOfChartIso_hom_app_apply k
      (φ K) (hφ K) (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)
      (eqToHom (U.sheafRestrict_obj_obj_obj' F D) σ)
  -- read a section of the restriction of `ι_J_* 𝓛_J` to `U` over `D` as a section of `𝓕_J`
  apply (ConcreteCategory.bijective_of_isIso (eqToHom (U.sheafRestrict_obj_obj_obj'
    ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj
      (𝒜.chartOrientationSheaf k J)) D))).1
  apply (ConcreteCategory.bijective_of_isIso (eqToHom (Sheaf.pushforward_obj_obj_obj
    (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J))) (𝒜.chartOrientationSheaf k J)
    (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)))).1
  apply 𝒜.injective_coe_invariantPushforwardObjEquiv_chartOrientationSheaf k J
  beta_reduce
  refine Presheaf.section_ext _ _ _ _ fun y hy ↦ ?_
  obtain ⟨z, rfl⟩ : ∃ z : 𝒜.regZeroSetSlice h,
      ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z = y :=
    ⟨⟨y, (𝒜.mem_regZeroSetSlice_iff_footprint_mem h y).2
      (hUI (U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D hy))⟩, rfl⟩
  have : IsIso (𝒜.regZeroSetSliceOrientationIso k h).hom.hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).mapIso (𝒜.regZeroSetSliceOrientationIso k h)).hom)
  apply (ConcreteCategory.bijective_of_isIso (Sheaf.stalkPullbackIso _
    (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h))) _ z).hom).1
  apply (ConcreteCategory.bijective_of_isIso ((Presheaf.stalkFunctor _ z).map
    (𝒜.regZeroSetSliceOrientationIso k h).hom.hom)).1
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso,
    Opens.eqToHom_sheafRestrict_obj_obj_obj'_sheafRestrict_map_hom_app_apply,
    Opens.eqToHom_sheafRestrict_obj_obj_obj'_sheafRestrict_map_hom_app_apply, hK I, hK J]
  -- on germs, `φ K` of the pullback of `σ` is `φ K` on the stalks, after `stalkPullbackIso`
  have hg : ∀ (K : Finset A) (y : TopCat.of (𝒜.regZeroSet K))
      (hy : y ∈ (Opens.map (ofHom (𝒜.regZeroSetFootprint K))).obj
        ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint K)))).obj
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D))),
      (TopCat.Sheaf.presheaf ((sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : K) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k K))).germ _ y hy
        (((sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : K) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k K)).obj.map
          (homOfLE (𝒜.map_regZeroSetToBase_obj K
            (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)).ge).op
          ((φ K).hom.hom.app (op ((Opens.map (𝒜.regZeroSetToBase K)).obj
              (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)))
            ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetToBase K) F).app _
              (eqToHom (U.sheafRestrict_obj_obj_obj' F D) σ)))) =
      (Presheaf.stalkFunctor _ y).map (φ K).hom.hom
        ((Sheaf.stalkPullbackIso _ (𝒜.regZeroSetToBase K) F y).hom
          (F.presheaf.germ _ _ ((𝒜.map_regZeroSetToBase_obj K _).ge hy)
            (eqToHom (U.sheafRestrict_obj_obj_obj' F D) σ))) := by
    intro K y hy
    rw [Presheaf.germ_res_apply]
    -- `erw`: the open of the germ is the preimage under `q` written as `(Opens.map q).op.obj`
    erw [Sheaf.germ_stalkPullbackIso_hom_apply, Presheaf.stalkFunctor_map_germ_apply]
  rw [hg I, hg J]
  -- the pullbacks of `φ I` and `φ J` act on stalks as `φ I` and `φ J` do
  have h₁ := ConcreteCategory.congr_hom (Sheaf.stalkPullbackIso_hom_naturality
    (ofHom (𝒜.regZeroSetSliceFootprint h)) (φ I).hom z)
    ((Sheaf.stalkPullbackIso _ (𝒜.regZeroSetToBase I) F
        (ofHom (𝒜.regZeroSetSliceFootprint h) z)).hom
        (F.presheaf.germ _ ((𝒜.regZeroSetToBase I)
            (ofHom (𝒜.regZeroSetSliceFootprint h) z))
          ((𝒜.map_regZeroSetToBase_obj I _).ge
            (𝒜.ofHom_regZeroSetSliceFootprint_apply_mem_map_map h hy))
          (eqToHom (U.sheafRestrict_obj_obj_obj' F D) σ)))
  have h₂ := ConcreteCategory.congr_hom (Sheaf.stalkPullbackIso_hom_naturality
    (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h))) (φ J).hom z)
    ((Sheaf.stalkPullbackIso _ (𝒜.regZeroSetToBase J) F
        (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z)).hom
        (F.presheaf.germ _ ((𝒜.regZeroSetToBase J)
            (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z))
          ((𝒜.map_regZeroSetToBase_obj J _).ge hy)
          (eqToHom (U.sheafRestrict_obj_obj_obj' F D) σ)))
  simp only [ConcreteCategory.comp_apply] at h₁ h₂
  rw [h₁, h₂, ← Sheaf.stalkFunctor_map_comp_hom_apply]
  -- the compatibility of `φ` with the slice maps
  have hIJ := congrArg Iso.hom (hc h)
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, Iso.app_hom] at hIJ
  rw [hIJ, Sheaf.stalkFunctor_map_comp_hom_apply]
  -- on stalks, `pullbackCompIsoOfComm` identifies the stalks of `F` at the two equal images of
  -- `z` in `X`
  have h₃ := ConcreteCategory.congr_hom
    (Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfComm_hom_app
      (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetToBase h) F z)
    (F.presheaf.germ _ ((𝒜.regZeroSetToBase J)
            (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z))
      ((𝒜.map_regZeroSetToBase_obj J _).ge hy) (eqToHom (U.sheafRestrict_obj_obj_obj' F D) σ))
  simp only [ConcreteCategory.comp_apply] at h₃
  rw [h₃]
  -- `erw`: the point of the germ is the image of `z` under the composite only up to unfolding
  erw [Presheaf.germ_comp_eqToHom_stalk_apply]
  · rfl
  · exact ConcreteCategory.congr_hom
      (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetToBase h) z

/-- **The morphism to the virtual orientation sheaf from a family of chart isomorphisms.** Let
`F` be a sheaf of `k`-modules on `X` and `φ I : ψ_I^* F ≅ o_(X_I^reg) ⊗ o_(E_I)^∨`, over all
finite `I`, isomorphisms on the regular zero sets that commute with the action of `Γ_I` and are
compatible with the slice maps (`IsCompatibleChartIsoFamily`). The morphism `F ⟶ 𝔬_X` whose
`I`-th component is the adjoint of the descended isomorphism `footprintPullbackIsoOfChartIso` of
`φ I` (`virtualOrientationSheafHomOfChartIso_π`), through `virtualOrientationSheafLift`. For a
locally orientable atlas, its pullback along `ψ_I` followed by `virtualOrientationSheafChartIso` is
`φ I`
(`pullback_map_virtualOrientationSheafHomOfChartIso_comp_virtualOrientationSheafChartIso_hom`). -/
noncomputable def virtualOrientationSheafHomOfChartIso {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : ∀ I, EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) (φ I).hom)
    (hc : 𝒜.IsCompatibleChartIsoFamily k φ) :
    F ⟶ 𝒜.virtualOrientationSheaf k :=
  𝒜.virtualOrientationSheafLift k _
    (𝒜.isCompatibleOrientationFamily_homEquiv_footprintPullbackIsoOfChartIso k φ hφ hc)

theorem virtualOrientationSheafHomOfChartIso_def {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : ∀ I, EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) (φ I).hom)
    (hc : 𝒜.IsCompatibleChartIsoFamily k φ) :
    𝒜.virtualOrientationSheafHomOfChartIso k φ hφ hc = 𝒜.virtualOrientationSheafLift k _
      (𝒜.isCompatibleOrientationFamily_homEquiv_footprintPullbackIsoOfChartIso k φ hφ hc) :=
  (rfl)

/-- The `I`-th component of `virtualOrientationSheafHomOfChartIso` is the morphism
`F ⟶ ι_I_* 𝓛_I` that `TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to
`footprintPullbackIsoOfChartIso` of `φ I`. -/
@[reassoc (attr := simp)]
theorem virtualOrientationSheafHomOfChartIso_π {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : ∀ I, EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) (φ I).hom)
    (hc : 𝒜.IsCompatibleChartIsoFamily k φ) (I : Finset A) :
    𝒜.virtualOrientationSheafHomOfChartIso k φ hφ hc ≫ 𝒜.virtualOrientationSheafπ k I =
      ((Sheaf.pullbackPushforwardAdjunction _
        (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).homEquiv _ _)
          (𝒜.footprintPullbackIsoOfChartIso k (φ I) (hφ I)).hom :=
  𝒜.virtualOrientationSheafLift_π k _ _ I

/-- **The morphism from a family of chart isomorphisms, on the charts.** For a locally orientable
atlas, the pullback of `virtualOrientationSheafHomOfChartIso` along `ψ_I : Z_I → X`, followed by
`virtualOrientationSheafChartIso`, is `φ I`. -/
theorem pullback_map_virtualOrientationSheafHomOfChartIso_comp_virtualOrientationSheafChartIso_hom
    (h : 𝒜.IsLocallyOrientable) {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : ∀ I, EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) (φ I).hom)
    (hc : 𝒜.IsCompatibleChartIsoFamily k φ) (I : Finset A) :
    (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).map
          (𝒜.virtualOrientationSheafHomOfChartIso k φ hφ hc) ≫
        (𝒜.virtualOrientationSheafChartIso k h I).hom = (φ I).hom := by
  -- the pullback to `V_I` of the morphism, followed by
  -- `virtualOrientationSheafFootprintPullbackIso`, is the descended isomorphism of `φ I`
  have hV : (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).map
        (𝒜.virtualOrientationSheafHomOfChartIso k φ hφ hc) ≫
          (𝒜.virtualOrientationSheafFootprintPullbackIso k I).hom =
        (𝒜.footprintPullbackIsoOfChartIso k (φ I) (hφ I)).hom := by
    rw [virtualOrientationSheafFootprintPullbackIso_hom, ← Adjunction.homEquiv_naturality_left_symm,
      virtualOrientationSheafHomOfChartIso_π, Equiv.symm_apply_apply]
  have hφI := congrArg Iso.hom
    (𝒜.pullbackCompIsoOfEq_symm_app_trans_footprintPullbackIsoOfChartIso k h (φ I) (hφ I))
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, ← hV, Functor.map_comp] at hφI
  have hn :=
    (Sheaf.pullbackCompIsoOfEq (ModuleCat k) (𝒜.regZeroSetToBase_def I).symm).inv.naturality
      (𝒜.virtualOrientationSheafHomOfChartIso k φ hφ hc)
  rw [← hφI, virtualOrientationSheafChartIso_def, Iso.trans_hom, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, Functor.mapIso_hom, ← Category.assoc, ← Category.assoc, hn, Functor.comp_map,
    Iso.app_hom, Iso.symm_hom, Category.assoc, Category.assoc, Category.assoc]

/-- **Morphisms are determined on the charts.** Two morphisms `f g : F ⟶ G` of sheaves of
`k`-modules on `X` are equal if their pullbacks along the maps `regZeroSetToBase 𝒜 I : Z_I → X`,
the footprint map followed by the inclusion of `V_I`, are equal for every finite set of indices `I`
(`TopCat.Sheaf.jointlyFaithful_pullback`, since these maps cover `X`). -/
theorem hom_ext_of_pullback_regZeroSetToBase_map
    {F G : (TopCat.of X).Sheaf (ModuleCat.{w} k)} {f g : F ⟶ G}
    (h : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).map f =
      (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).map g) :
    f = g :=
  (Sheaf.jointlyFaithful_pullback _ 𝒜.exists_regZeroSetToBase_eq).map_injective h

/-- **Isomorphisms are detected on the charts.** A morphism `f : F ⟶ G` of sheaves of `k`-modules
on `X` is an isomorphism if its pullback along the map `regZeroSetToBase 𝒜 I : Z_I → X`, the
footprint map followed by the inclusion of `V_I`, is one for every finite set of indices `I`
(`TopCat.Sheaf.jointlyReflectIsomorphisms_pullback`, since these maps cover `X`). -/
theorem isIso_of_isIso_pullback_regZeroSetToBase_map
    {F G : (TopCat.of X).Sheaf (ModuleCat.{w} k)} (f : F ⟶ G)
    (h : ∀ I : Finset A, IsIso ((Sheaf.pullback _ (𝒜.regZeroSetToBase I)).map f)) :
    IsIso f :=
  (Sheaf.jointlyReflectIsomorphisms_pullback _ 𝒜.exists_regZeroSetToBase_eq).isIso_iff f |>.2 h

/-- **The morphism from a family of chart isomorphisms is an isomorphism.** For a locally
orientable atlas, `virtualOrientationSheafHomOfChartIso` is an isomorphism: its pullback along each
`ψ_I : Z_I → X` is `φ I` followed by the inverse of `virtualOrientationSheafChartIso`
(`pullback_map_virtualOrientationSheafHomOfChartIso_comp_virtualOrientationSheafChartIso_hom`), and
these pullbacks detect isomorphisms (`isIso_of_isIso_pullback_regZeroSetToBase_map`). -/
theorem isIso_virtualOrientationSheafHomOfChartIso (h : 𝒜.IsLocallyOrientable)
    {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : ∀ I, EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) (φ I).hom)
    (hc : 𝒜.IsCompatibleChartIsoFamily k φ) :
    IsIso (𝒜.virtualOrientationSheafHomOfChartIso k φ hφ hc) :=
  𝒜.isIso_of_isIso_pullback_regZeroSetToBase_map k _ fun I ↦ by
    rw [(Iso.eq_comp_inv _).2
      (𝒜.pullback_map_virtualOrientationSheafHomOfChartIso_comp_virtualOrientationSheafChartIso_hom
        k h φ hφ hc I)]
    infer_instance

/-- **The morphism from a family of chart isomorphisms is characterized on the charts.** For a
locally orientable atlas, a morphism `f : F ⟶ 𝔬_X` is `virtualOrientationSheafHomOfChartIso` if
and only if, for every finite set of indices `I`, its pullback along `ψ_I : Z_I → X` followed by
`virtualOrientationSheafChartIso` is `φ I`. The forward direction is
`pullback_map_virtualOrientationSheafHomOfChartIso_comp_virtualOrientationSheafChartIso_hom`, and
the converse holds since these pullbacks determine a morphism
(`hom_ext_of_pullback_regZeroSetToBase_map`). -/
theorem eq_virtualOrientationSheafHomOfChartIso_iff (h : 𝒜.IsLocallyOrientable)
    {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : ∀ I, EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) (φ I).hom)
    (hc : 𝒜.IsCompatibleChartIsoFamily k φ) {f : F ⟶ 𝒜.virtualOrientationSheaf k} :
    f = 𝒜.virtualOrientationSheafHomOfChartIso k φ hφ hc ↔ ∀ I : Finset A,
      (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).map f ≫
        (𝒜.virtualOrientationSheafChartIso k h I).hom = (φ I).hom := by
  refine ⟨?_, fun hf ↦ 𝒜.hom_ext_of_pullback_regZeroSetToBase_map k fun I ↦ ?_⟩
  · rintro rfl
    exact
      𝒜.pullback_map_virtualOrientationSheafHomOfChartIso_comp_virtualOrientationSheafChartIso_hom
        k h φ hφ hc
  · rw [← cancel_mono (𝒜.virtualOrientationSheafChartIso k h I).hom, hf I,
      𝒜.pullback_map_virtualOrientationSheafHomOfChartIso_comp_virtualOrientationSheafChartIso_hom
        k h φ hφ hc I]

/-- **The isomorphism to the virtual orientation sheaf from a family of chart isomorphisms.** For a
locally orientable atlas, `virtualOrientationSheafHomOfChartIso` as an isomorphism
`F ≅ 𝔬_X` (`isIso_virtualOrientationSheafHomOfChartIso`). Its pullback along each
`ψ_I : Z_I → X`, followed by `virtualOrientationSheafChartIso`, is `φ I`
(`pullback_mapIso_virtualOrientationSheafIsoOfChartIso_trans_virtualOrientationSheafChartIso`),
and it is the only isomorphism with this property (`existsUnique_virtualOrientationSheafIso`). -/
noncomputable def virtualOrientationSheafIsoOfChartIso (h : 𝒜.IsLocallyOrientable)
    {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : ∀ I, EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) (φ I).hom)
    (hc : 𝒜.IsCompatibleChartIsoFamily k φ) :
    F ≅ 𝒜.virtualOrientationSheaf k :=
  have := 𝒜.isIso_virtualOrientationSheafHomOfChartIso k h φ hφ hc
  asIso (𝒜.virtualOrientationSheafHomOfChartIso k φ hφ hc)

/-- The forward map of `virtualOrientationSheafIsoOfChartIso` is
`virtualOrientationSheafHomOfChartIso`. -/
@[simp]
theorem virtualOrientationSheafIsoOfChartIso_hom (h : 𝒜.IsLocallyOrientable)
    {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : ∀ I, EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) (φ I).hom)
    (hc : 𝒜.IsCompatibleChartIsoFamily k φ) :
    (𝒜.virtualOrientationSheafIsoOfChartIso k h φ hφ hc).hom =
      𝒜.virtualOrientationSheafHomOfChartIso k φ hφ hc :=
  (rfl)

/-- **The isomorphism from a family of chart isomorphisms, on the charts.** For a locally orientable
atlas, the pullback of `virtualOrientationSheafIsoOfChartIso` along `ψ_I : Z_I → X`, followed by
`virtualOrientationSheafChartIso`, is `φ I`. -/
theorem pullback_mapIso_virtualOrientationSheafIsoOfChartIso_trans_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : ∀ I, EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) (φ I).hom)
    (hc : 𝒜.IsCompatibleChartIsoFamily k φ) (I : Finset A) :
    (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).mapIso
        (𝒜.virtualOrientationSheafIsoOfChartIso k h φ hφ hc) ≪≫
      𝒜.virtualOrientationSheafChartIso k h I = φ I :=
  Iso.ext <| by
    rw [Iso.trans_hom, Functor.mapIso_hom, virtualOrientationSheafIsoOfChartIso_hom,
      𝒜.pullback_map_virtualOrientationSheafHomOfChartIso_comp_virtualOrientationSheafChartIso_hom
        k h φ hφ hc I]

/-- **Uniqueness of the virtual orientation sheaf.** Let `𝒜` be a locally orientable atlas with
boundary on `X`, and `F` a sheaf of `k`-modules on `X` with isomorphisms
`φ I : ψ_I^* F ≅ o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zero sets `Z_I`, over all finite `I`,
that commute with the action of `Γ_I` and are compatible with the slice maps
(`IsCompatibleChartIsoFamily`). Then there is exactly one isomorphism
`e : F ≅ virtualOrientationSheaf 𝒜 k` whose pullback along each `ψ_I`, followed by
`virtualOrientationSheafChartIso`, is `φ I`, namely `virtualOrientationSheafIsoOfChartIso`.

Unlike [Pardon2016], Definition 4.1.3, this asks neither that the orders of the groups `Γ_α` be
invertible in `k` nor anything of `X`.

Milestone: *Virtual orientation sheaf* (`2JTFD`, `TRYF2@1`), the uniqueness of the virtual
orientation sheaf up to unique isomorphism. -/
theorem existsUnique_virtualOrientationSheafIso (h : 𝒜.IsLocallyOrientable)
    {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    (φ : ∀ I : Finset A, (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : ∀ I, EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (𝒜.regZeroSetToBase_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) (φ I).hom)
    (hc : 𝒜.IsCompatibleChartIsoFamily k φ) :
    ∃! e : F ≅ 𝒜.virtualOrientationSheaf k, ∀ I : Finset A,
      (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).mapIso e ≪≫
        𝒜.virtualOrientationSheafChartIso k h I = φ I :=
  ⟨_, 𝒜.pullback_mapIso_virtualOrientationSheafIsoOfChartIso_trans_virtualOrientationSheafChartIso
      k h φ hφ hc,
    fun e he ↦ Iso.ext <| (𝒜.eq_virtualOrientationSheafHomOfChartIso_iff k h φ hφ hc).2 fun I ↦ by
      rw [← Functor.mapIso_hom, ← Iso.trans_hom, he I]⟩

end TauCeti.ImplicitAtlasWithBoundary

end
