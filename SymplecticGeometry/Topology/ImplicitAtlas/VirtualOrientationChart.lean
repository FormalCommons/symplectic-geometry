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
`p : Z_I → V_I`. Pulled back along `ψ_I : Z_I → X`, the map `p` followed by the inclusion
`ι_I : V_I → X`, the virtual orientation sheaf `𝔬_X = virtualOrientationSheaf 𝒜 k` of a locally
orientable atlas is the sheaf `𝓕_I = o_(X_I^reg) ⊗ o_(E_I)^∨` of
`regZeroSetOrientationEquivariantStructure 𝒜 k I` on `Z_I`, by an isomorphism that commutes with
the action of `Γ_I`.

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
(`TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app`), the
second and third send the germ of a section of `𝔬_X` to the germ of its `I`-th component, and the
last is `stalkFunctor_map_chartOrientationSheafPullbackIso_hom_stalkPullbackIso_hom_germ`.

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
footprint map `p` is open and onto, and its fibres are the `Γ_I`-orbits, so `ι_I^* F` is the sheaf
of `Γ_I`-invariant sections of `p_* p^* ι_I^* F`
(`SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackIso`), which `φ` identifies
with those of `p_* 𝓕_I`, that is with `𝓛_I`. For a locally orientable atlas, its pullback along
`p` gives back `φ`, by the triangle identities of `toInvariantPushforwardPullback` and
`fromPullbackInvariantPushforward` (in `Topology/Sheaves/Equivariant/PullbackInvariantPushforward`);
and it is the only isomorphism `ι_I^* F ≅ 𝓛_I` that does so, since pullback along the onto map
`p` is faithful (`TopCat.Sheaf.jointlyFaithful_pullback` for the one map `p`), so that
`virtualOrientationSheafChartIso` descends to `virtualOrientationSheafFootprintPullbackIso`.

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
  germs by `stalkFunctor_map_footprintPullbackIsoOfChartIso_hom_stalkPullbackIso_hom_germ`. For a
  locally orientable atlas, its pullback gives back `φ`
  (`pullbackCompIsoOfEq_symm_app_trans_footprintPullbackIsoOfChartIso`), it is the only
  isomorphism that does (`footprintPullbackIsoOfChartIso_eq_iff`), and for
  `virtualOrientationSheafChartIso` it is `virtualOrientationSheafFootprintPullbackIso`
  (`footprintPullbackIsoOfChartIso_virtualOrientationSheafChartIso`).
* `TauCeti.ImplicitAtlasWithBoundary.hom_ext_of_pullback_regZeroSetFootprint_map` and
  `TauCeti.ImplicitAtlasWithBoundary.isIso_of_isIso_pullback_regZeroSetFootprint_map`: a
  morphism of sheaves of `k`-modules on `X` is determined by its pullbacks along the maps
  `ψ_I : Z_I → X`, and is an isomorphism once they all are. These maps cover `X`
  (`exists_regZeroSetFootprint_eq`), so this is the case of
  `TopCat.Sheaf.jointlyFaithful_pullback` and `TopCat.Sheaf.jointlyReflectIsomorphisms_pullback`.

Neither the invertibility of the orders of the groups `Γ_α` nor any hypothesis on `X` is used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions
  4.1.1–4.1.3 and A.6.2.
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
    (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj (𝒜.virtualOrientationSheaf k) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I) :=
  (Sheaf.pullbackCompIsoOfEq _ rfl).symm.app (𝒜.virtualOrientationSheaf k) ≪≫
    (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).mapIso
      (𝒜.virtualOrientationSheafFootprintPullbackIso k I) ≪≫
    𝒜.chartOrientationSheafPullbackIso k h I

/-- `virtualOrientationSheafChartIso` is the inverse of `TopCat.Sheaf.pullbackCompIsoOfEq`,
followed by the pullback along the footprint map of
`virtualOrientationSheafFootprintPullbackIso` and by `chartOrientationSheafPullbackIso`. -/
theorem virtualOrientationSheafChartIso_def (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    𝒜.virtualOrientationSheafChartIso k h I =
      (Sheaf.pullbackCompIsoOfEq _ rfl).symm.app (𝒜.virtualOrientationSheaf k) ≪≫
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
    (hy : (ofHom (𝒜.regZeroSetFootprint I) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.footprint I))) y ∈
      U)
    (σ : (𝒜.virtualOrientationSheaf k).obj.obj (op U)) :
    (Presheaf.stalkFunctor _ y).map (𝒜.virtualOrientationSheafChartIso k h I).hom.hom
        ((Sheaf.stalkPullbackIso (ModuleCat k) (ofHom (𝒜.regZeroSetFootprint I) ≫
          ofHom (ContinuousMap.subtypeVal (𝒜.footprint I))) (𝒜.virtualOrientationSheaf k) y).hom
            ((𝒜.virtualOrientationSheaf k).presheaf.germ U _ hy σ)) =
      (TopCat.Sheaf.presheaf ((sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I))).germ
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
          ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U)) y hy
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
  -- on stalks, `pullbackCompIsoOfEq` is the identity, read through `stalkPullbackIso`
  have h₁ := ConcreteCategory.congr_hom
    (Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app
      (ofHom (𝒜.regZeroSetFootprint I)) (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
      (𝒜.virtualOrientationSheaf k) y) ((𝒜.virtualOrientationSheaf k).presheaf.germ U _ hy σ)
  -- and the pullback of a morphism acts on stalks as the morphism does
  have h₂ := ConcreteCategory.congr_hom
    (Sheaf.stalkPullbackIso_hom_naturality (ofHom (𝒜.regZeroSetFootprint I))
      (𝒜.virtualOrientationSheafFootprintPullbackIso k I).hom y)
      ((Sheaf.stalkPullbackIso (ModuleCat k) (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
        (𝒜.virtualOrientationSheaf k) _).hom
          ((𝒜.virtualOrientationSheaf k).presheaf.germ U _ hy σ))
  simp only [ConcreteCategory.comp_apply] at h₁ h₂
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
    (hy : (ofHom (𝒜.regZeroSetFootprint I) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
      (f z) ∈ U)
    (σ : (𝒜.virtualOrientationSheaf k).obj.obj (op U)) :
    (Presheaf.stalkFunctor _ z).map ((Sheaf.pullback _ f).map
        (𝒜.virtualOrientationSheafChartIso k h I).hom).hom
        ((Sheaf.stalkPullbackIso (ModuleCat k) f _ z).hom
          ((Sheaf.stalkPullbackIso (ModuleCat k) (ofHom (𝒜.regZeroSetFootprint I) ≫
            ofHom (ContinuousMap.subtypeVal (𝒜.footprint I))) (𝒜.virtualOrientationSheaf k)
              (f z)).hom ((𝒜.virtualOrientationSheaf k).presheaf.germ U _ hy σ))) =
      (Sheaf.stalkPullbackIso (ModuleCat k) f _ z).hom
        ((TopCat.Sheaf.presheaf ((sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I))).germ
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
            ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U)) (f z) hy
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
    ((Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetFootprint I) ≫
      ofHom (ContinuousMap.subtypeVal (𝒜.footprint I))) (𝒜.virtualOrientationSheaf k) _).hom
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
        (TopCat.comp_apply_eq_of_apply_eq (𝒜.regZeroSetFootprint_restrictAction I) _))
      (𝒜.regZeroSetOrientationEquivariantStructure k I)
      (𝒜.virtualOrientationSheafChartIso k h I).hom := by
  rw [virtualOrientationSheafChartIso_def, Iso.trans_hom, Iso.trans_hom]
  exact (EquivariantStructure.isHom_pullbackCompIsoOfEq_inv_app_pullback_trivial _ _
    (𝒜.regZeroSetFootprint_restrictAction I)).comp
      (((EquivariantStructure.isHom_trivial _ _).pullback _ _).comp
        (𝒜.isHom_chartOrientationSheafPullbackIso_hom k h I))

/-- **The chart isomorphisms are compatible with the slice maps.** For `I ⊆ J`, write
`W_IJ = regZeroSetSlice h ⊆ Z_J`, `w : W_IJ → Z_J` for its inclusion and
`ψ = regZeroSetSliceFootprint h : W_IJ → Z_I`. The pullback along `w` of
`virtualOrientationSheafChartIso` for `J`, followed by `regZeroSetSliceOrientationIso 𝒜 k h`, is
the pullback along `ψ` of `virtualOrientationSheafChartIso` for `I`, once the two pullbacks of
`virtualOrientationSheaf 𝒜 k` to `W_IJ`, along the equal maps `W_IJ → Z_J → X` and
`W_IJ → Z_I → X` (`ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetFootprint_comp`), are
identified by `TopCat.Sheaf.pullbackCompIsoOfComm`. -/
theorem virtualOrientationSheafChartIso_footprint (hA : 𝒜.IsLocallyOrientable) {I J : Finset A}
    (h : I ⊆ J) :
    (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).mapIso
        (𝒜.virtualOrientationSheafChartIso k hA J) ≪≫ 𝒜.regZeroSetSliceOrientationIso k h =
      (Sheaf.pullbackCompIsoOfComm _
          (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetFootprint_comp h)).app
          (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (𝒜.regZeroSetSliceFootprint h))).mapIso
          (𝒜.virtualOrientationSheafChartIso k hA I) := by
  -- compare the two maps on the stalks at a point `z` of `W_IJ`, on the germ of a section `σ` of
  -- `𝔬_X` over an open `U` around the image `x` of `z` in `X`
  refine Iso.ext (Sheaf.hom_ext_of_stalkFunctor_map fun z ↦ ?_)
  rw [← cancel_epi ((Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal
      (𝒜.regZeroSetSlice h))) _ z).hom),
    ← cancel_epi ((Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetFootprint J) ≫
      ofHom (ContinuousMap.subtypeVal (𝒜.footprint J))) (𝒜.virtualOrientationSheaf k) _).hom)]
  refine Presheaf.stalk_hom_ext _ fun U hU ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  have e : (ofHom (𝒜.regZeroSetFootprint J) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))
      (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z) =
        (ofHom (𝒜.regZeroSetFootprint I) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
          (ofHom (𝒜.regZeroSetSliceFootprint h) z) :=
    ConcreteCategory.congr_hom
      (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetFootprint_comp h) z
  -- `x` lies in `W = V_I ∩ V_J`, so `σ` may be restricted to the image of an open `D` of `W`
  set W : Opens (TopCat.of X) :=
    ⟨𝒜.footprint I ∩ 𝒜.footprint J, (𝒜.isOpen_footprint I).inter (𝒜.isOpen_footprint J)⟩
  have hWI : (W : Set X) ⊆ 𝒜.footprint I := Set.inter_subset_left
  have hWJ : (W : Set X) ⊆ 𝒜.footprint J := Set.inter_subset_right
  set D : Opens W := (Opens.map W.ofHomVal).obj U
  have hDU : W.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D ≤ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have hzD : (ofHom (𝒜.regZeroSetFootprint J) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))
      (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z) ∈
        W.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D :=
    ⟨⟨_, 𝒜.coe_regZeroSetFootprint_regZeroSetSliceFootprint h z ▸
      (𝒜.regZeroSetFootprint I (𝒜.regZeroSetSliceFootprint h z)).property,
      (𝒜.regZeroSetFootprint J z).property⟩, hU, rfl⟩
  simp only [ConcreteCategory.comp_apply]
  rw [← Presheaf.germ_res_apply _ (homOfLE hDU) _ hzD]
  -- the slice comparison on the germ of the `J`-th component of `σ`, written as the `I`-th one
  -- followed by `chartOrientationSheafRestrictIso`
  have h₁ :=
    𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso
      k h W hWI hWJ D ((W.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I)).hom.app (op D)
        ((𝒜.virtualOrientationSheaf k).presheaf.map (homOfLE hDU).op σ)) z hzD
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
      (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetFootprint_comp h)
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
`ι^* F` is the sheaf of `Γ_I`-invariant sections of the pushforward along `p` of `p^* ι^* F`
(`SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackIso`), and `φ`, after
`TopCat.Sheaf.pullbackCompIsoOfEq`, identifies these with the invariant sections that make up
`chartOrientationSheaf 𝒜 k I`
(`SymplecticGeometry.EquivariantStructure.invariantPushforwardMapIso`). Pulled back along `p`, it
gives back `φ` when the atlas is locally orientable
(`pullbackCompIsoOfEq_symm_app_trans_footprintPullbackIsoOfChartIso`), and then, for the virtual
orientation sheaf and `virtualOrientationSheafChartIso`, it is
`virtualOrientationSheafFootprintPullbackIso`
(`footprintPullbackIsoOfChartIso_virtualOrientationSheafChartIso`). -/
noncomputable def footprintPullbackIsoOfChartIso {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    {I : Finset A}
    (φ : (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (TopCat.comp_apply_eq_of_apply_eq (𝒜.regZeroSetFootprint_restrictAction I) _))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) φ.hom) :
    (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj F ≅
      𝒜.chartOrientationSheaf k I :=
  EquivariantStructure.invariantPushforwardPullbackIso _ _
      (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.isOpenMap_regZeroSetFootprint I)
      (𝒜.surjective_regZeroSetFootprint I)
      (fun _ _ hyz ↦ 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq hyz) ≪≫
    EquivariantStructure.invariantPushforwardMapIso _ _
      ((Sheaf.pullbackCompIsoOfEq _ rfl).app F ≪≫ φ)
      ((EquivariantStructure.isHom_pullbackCompIsoOfEq_hom_app_pullback_trivial F _
        (𝒜.regZeroSetFootprint_restrictAction I)).comp hφ) ≪≫
    eqToIso (𝒜.chartOrientationSheaf_def k I).symm

/-- `footprintPullbackIsoOfChartIso` is
`SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackIso` for the footprint map,
followed by `SymplecticGeometry.EquivariantStructure.invariantPushforwardMapIso` of
`TopCat.Sheaf.pullbackCompIsoOfEq` followed by `φ`, and by `chartOrientationSheaf_def`. -/
theorem footprintPullbackIsoOfChartIso_def {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)}
    {I : Finset A}
    (φ : (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (TopCat.comp_apply_eq_of_apply_eq (𝒜.regZeroSetFootprint_restrictAction I) _))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) φ.hom) :
    𝒜.footprintPullbackIsoOfChartIso k φ hφ =
      EquivariantStructure.invariantPushforwardPullbackIso _ _
          (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.isOpenMap_regZeroSetFootprint I)
          (𝒜.surjective_regZeroSetFootprint I)
          (fun _ _ hyz ↦ 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq hyz) ≪≫
        EquivariantStructure.invariantPushforwardMapIso _ _
          ((Sheaf.pullbackCompIsoOfEq _ rfl).app F ≪≫ φ)
          ((EquivariantStructure.isHom_pullbackCompIsoOfEq_hom_app_pullback_trivial F _
            (𝒜.regZeroSetFootprint_restrictAction I)).comp hφ) ≪≫
        eqToIso (𝒜.chartOrientationSheaf_def k I).symm :=
  (rfl)

open EquivariantStructure in
/-- **A descended chart isomorphism, on germs.** Write `q : Z_I → X` for the footprint map
followed by the inclusion `ι` of `V_I`. Through `TopCat.Sheaf.stalkPullbackIso` along `ι`, the map
of `footprintPullbackIsoOfChartIso` on the stalks at a point `x` of `V_I` sends the germ at `x` of
a section `σ` of `F` over an open `U` of `X` to the germ at `x` of the section `t` of
`chartOrientationSheaf 𝒜 k I` over `ι⁻¹ U` that is, read (`chartOrientationSheaf_def`,
`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`) as a `Γ_I`-invariant
section of `o_(X_I^reg) ⊗ o_(E_I)^∨` over `q⁻¹ U`, the image under `φ` of the pullback of `σ`. -/
theorem stalkFunctor_map_footprintPullbackIsoOfChartIso_hom_stalkPullbackIso_hom_germ
    {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)} {I : Finset A}
    (φ : (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (TopCat.comp_apply_eq_of_apply_eq (𝒜.regZeroSetFootprint_restrictAction I) _))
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
      φ.hom.hom.app _ ((Sheaf.pullbackPushforwardUnit (ofHom (𝒜.regZeroSetFootprint I) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.footprint I))) F).app (op U) σ)) :
    (Presheaf.stalkFunctor _ x).map (𝒜.footprintPullbackIsoOfChartIso k φ hφ).hom.hom
        ((Sheaf.stalkPullbackIso (ModuleCat k) (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
          F x).hom (F.presheaf.germ U _ hx σ)) =
      (𝒜.chartOrientationSheaf k I).presheaf.germ
        ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U) x
        (Opens.mem_map.2 hx) t := by
  rw [Sheaf.germ_stalkPullbackIso_hom_apply, Presheaf.stalkFunctor_map_germ_apply]
  congr 1
  rw [footprintPullbackIsoOfChartIso_def]
  -- `chartOrientationSheaf 𝒜 k I` is the sheaf of invariant sections only through
  -- `chartOrientationSheaf_def`, so generalize it to substitute the equation
  revert t
  generalize 𝒜.chartOrientationSheaf_def k I = e
  revert e
  generalize 𝒜.chartOrientationSheaf k I = L
  rintro rfl t ht
  apply (EquivariantStructure.invariantPushforwardObjEquiv _ _ _ _).injective
  apply Subtype.ext
  rw [eqToHom_refl, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app,
    ConcreteCategory.id_apply] at ht
  rw [ht, Iso.trans_hom, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    EquivariantStructure.invariantPushforwardMapIso_hom,
    EquivariantStructure.coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackIso_hom_app_apply,
    Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply,
    ← Sheaf.pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app_apply]
  -- `pullbackCompIsoOfEq` followed by its inverse is the identity
  exact congrArg _ (((sheafToPresheaf _ _).mapIso
    ((Sheaf.pullbackCompIsoOfEq (ModuleCat k) (f := ofHom (𝒜.regZeroSetFootprint I))
      (g := ofHom (ContinuousMap.subtypeVal (𝒜.footprint I))) rfl).app F)).inv_hom_id_app_apply
        _ _)

open EquivariantStructure in
/-- **A descended chart isomorphism gives back the chart isomorphism.** For a locally orientable
atlas, the pullback along the footprint map `p : Z_I → V_I` of `footprintPullbackIsoOfChartIso`,
preceded by `TopCat.Sheaf.pullbackCompIsoOfEq` and followed by `chartOrientationSheafPullbackIso`,
is `φ`. -/
theorem pullbackCompIsoOfEq_symm_app_trans_footprintPullbackIsoOfChartIso
    (h : 𝒜.IsLocallyOrientable) {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)} {I : Finset A}
    (φ : (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (TopCat.comp_apply_eq_of_apply_eq (𝒜.regZeroSetFootprint_restrictAction I) _))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) φ.hom) :
    (Sheaf.pullbackCompIsoOfEq _ rfl).symm.app F ≪≫
        (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).mapIso
          (𝒜.footprintPullbackIsoOfChartIso k φ hφ) ≪≫
        𝒜.chartOrientationSheafPullbackIso k h I = φ := by
  refine Iso.ext ?_
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, footprintPullbackIsoOfChartIso_def,
    chartOrientationSheafPullbackIso_hom, Iso.trans_hom, Iso.trans_hom, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, eqToIso.hom, eqToHom_map, eqToHom_map,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    EquivariantStructure.invariantPushforwardMapIso_hom,
    EquivariantStructure.pullback_map_invariantPushforwardMap_comp_fromPullbackInvariantPushforward,
    EquivariantStructure.invariantPushforwardPullbackIso_hom,
    pullback_map_toInvariantPushforwardPullback_comp_fromPullbackInvariantPushforward_assoc,
    Iso.trans_hom, Iso.app_hom, Iso.app_hom, Iso.symm_hom, Iso.inv_hom_id_app_assoc]

/-- **A descended chart isomorphism is characterized by its pullback.** For a locally orientable
atlas, `footprintPullbackIsoOfChartIso` of `φ` is an isomorphism
`ψ : ι^* F ≅ chartOrientationSheaf 𝒜 k I` on `V_I` exactly when the pullback of `ψ` along the
footprint map, preceded by `TopCat.Sheaf.pullbackCompIsoOfEq` and followed by
`chartOrientationSheafPullbackIso`, is `φ`. -/
theorem footprintPullbackIsoOfChartIso_eq_iff (h : 𝒜.IsLocallyOrientable)
    {F : (TopCat.of X).Sheaf (ModuleCat.{w} k)} {I : Finset A}
    (φ : (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj F ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I))
    (hφ : EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial F _
        (TopCat.comp_apply_eq_of_apply_eq (𝒜.regZeroSetFootprint_restrictAction I) _))
      (𝒜.regZeroSetOrientationEquivariantStructure k I) φ.hom)
    (ψ : (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj F ≅
      𝒜.chartOrientationSheaf k I) :
    𝒜.footprintPullbackIsoOfChartIso k φ hφ = ψ ↔
      (Sheaf.pullbackCompIsoOfEq _ rfl).symm.app F ≪≫
        (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).mapIso ψ ≪≫
        𝒜.chartOrientationSheafPullbackIso k h I = φ := by
  refine ⟨?_, fun hψ ↦ ?_⟩
  · rintro rfl
    exact 𝒜.pullbackCompIsoOfEq_symm_app_trans_footprintPullbackIsoOfChartIso k h φ hφ
  -- pullback along the footprint map, which is onto, is faithful
  have hp : (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).map
      (𝒜.footprintPullbackIsoOfChartIso k φ hφ).hom =
        (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).map ψ.hom := by
    simpa using congrArg Iso.hom
      ((𝒜.pullbackCompIsoOfEq_symm_app_trans_footprintPullbackIsoOfChartIso k h φ hφ).trans
        hψ.symm)
  exact Iso.ext ((Sheaf.jointlyFaithful_pullback (ι := Unit)
    (fun _ ↦ ofHom (𝒜.regZeroSetFootprint I))
    fun x ↦ ⟨(), 𝒜.surjective_regZeroSetFootprint I x⟩).map_injective fun _ ↦ hp)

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

/-- **Morphisms are determined on the charts.** Two morphisms `f g : F ⟶ G` of sheaves of
`k`-modules on `X` are equal if their pullbacks along the maps `Z_I → X`, the footprint map
followed by the inclusion of `V_I`, are equal for every finite set of indices `I`
(`TopCat.Sheaf.jointlyFaithful_pullback`, since these maps cover `X`). -/
theorem hom_ext_of_pullback_regZeroSetFootprint_map
    {F G : (TopCat.of X).Sheaf (ModuleCat.{w} k)} {f g : F ⟶ G}
    (h : ∀ I : Finset A, (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).map f =
      (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).map g) :
    f = g :=
  (Sheaf.jointlyFaithful_pullback _ 𝒜.exists_regZeroSetFootprint_eq).map_injective h

/-- **Isomorphisms are detected on the charts.** A morphism `f : F ⟶ G` of sheaves of `k`-modules
on `X` is an isomorphism if its pullback along the map `Z_I → X`, the footprint map followed by
the inclusion of `V_I`, is one for every finite set of indices `I`
(`TopCat.Sheaf.jointlyReflectIsomorphisms_pullback`, since these maps cover `X`). -/
theorem isIso_of_isIso_pullback_regZeroSetFootprint_map
    {F G : (TopCat.of X).Sheaf (ModuleCat.{w} k)} (f : F ⟶ G)
    (h : ∀ I : Finset A, IsIso ((Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I) ≫
      ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).map f)) :
    IsIso f :=
  (Sheaf.jointlyReflectIsomorphisms_pullback _ 𝒜.exists_regZeroSetFootprint_eq).isIso_iff f |>.2 h

end TauCeti.ImplicitAtlasWithBoundary

end
