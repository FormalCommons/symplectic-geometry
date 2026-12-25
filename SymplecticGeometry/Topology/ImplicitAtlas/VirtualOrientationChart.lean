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
  (`virtualOrientationSheafFootprintPullbackIso_hom`), since the inverse of the first step is
  described by `TopologicalSpace.Opens.sheafPullbackIso_inv_app_eq_sheafRestrict_map_unit_comp`;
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

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafFootprintPullbackIso`: the pullback of
  `𝔬_X` to the regular footprint `V_I` is `chartOrientationSheaf 𝒜 k I`, for every atlas; on
  germs it takes the `I`-th component
  (`stalkFunctor_map_virtualOrientationSheafFootprintPullbackIso_hom_stalkPullbackIso_hom_germ`).
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafChartIso`: for a locally orientable
  atlas, the isomorphism `ψ_I^* 𝔬_X ≅ o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I`.
* `stalkFunctor_map_virtualOrientationSheafChartIso_hom_stalkPullbackIso_hom_germ`: on germs, it
  sends the germ of a section of `𝔬_X` to the germ of its `I`-th component, read as a
  `Γ_I`-invariant section of `o_(X_I^reg) ⊗ o_(E_I)^∨`.
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafChartIso_equivariant`: it commutes
  with the action of `Γ_I`.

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
  set adj := Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k) V.ofHomVal
  have hS := V.sheafPullbackIso_inv_app_eq_sheafRestrict_map_unit_comp (C := ModuleCat.{w} k)
    ((Sheaf.pushforward _ V.ofHomVal).obj (𝒜.chartOrientationSheaf k I))
  -- the comparison of the two left adjoints, followed by `sheafRestrictPushforwardIso`, is the
  -- counit of the pullback
  have hε : (V.isOpenEmbedding_ofHomVal.isOpenMap.adjunction.sheafPullbackIso (ModuleCat.{w} k)
      (Opens.grothendieckTopology (TopCat.of V)) (Opens.grothendieckTopology (TopCat.of X))).inv.app
        ((Sheaf.pushforward _ V.ofHomVal).obj (𝒜.chartOrientationSheaf k I)) ≫
        adj.counit.app (𝒜.chartOrientationSheaf k I) =
      (V.sheafRestrictPushforwardIso (𝒜.chartOrientationSheaf k I)).hom := by
    rw [hS]
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
      (Opens.sheafRestrictPushforwardIso_hom_naturality V _).symm).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _)
          ((V.sheafRestrict.map_comp _ _).symm.trans <|
            (congrArg V.sheafRestrict.map (adj.right_triangle_components _)).trans
              (V.sheafRestrict.map_id _))).trans (Category.id_comp _)
  rw [virtualOrientationSheafFootprintPullbackIso_def, IsOpen.sheafRestrictPushforwardIso_def,
    Adjunction.homEquiv_counit]
  have hF : (𝒜.virtualOrientationSheafFootprintIso k I V subset_rfl ≪≫
      V.sheafRestrictPushforwardIso (𝒜.chartOrientationSheaf k I)).hom =
        V.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I) ≫
          (V.sheafRestrictPushforwardIso (𝒜.chartOrientationSheaf k I)).hom :=
    (Iso.trans_hom _ _).trans
      (congrArg (· ≫ _) (𝒜.virtualOrientationSheafFootprintIso_hom k I V subset_rfl))
  -- the comparison is natural, so it moves past the projection, and then meets `hε`
  set S := V.isOpenEmbedding_ofHomVal.isOpenMap.adjunction.sheafPullbackIso (ModuleCat.{w} k)
    (Opens.grothendieckTopology (TopCat.of V)) (Opens.grothendieckTopology (TopCat.of X))
  exact (congrArg (_ ≫ ·) hF).trans <|
    (S.hom.naturality_assoc (𝒜.virtualOrientationSheafπ k I) _).symm.trans
      (congrArg (_ ≫ ·) ((Iso.inv_comp_eq (S.app _)).1 hε).symm)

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
  rw [Sheaf.germ_stalkPullbackIso_hom_apply, Presheaf.stalkFunctor_map_germ_apply,
    virtualOrientationSheafFootprintPullbackIso_hom,
    Sheaf.pullbackPushforwardUnit_app_comp_homEquiv_symm_app_apply]
  -- `rfl`: the germ map of a sheaf is that of its underlying presheaf, `TopCat.Sheaf.presheaf`
  rfl

/-- **The virtual orientation sheaf on a chart.** For a locally orientable atlas with boundary
`𝒜`, the pullback of the virtual orientation sheaf `virtualOrientationSheaf 𝒜 k` along the map
`Z_I → X` from the regular zero set, the footprint map `Z_I → V_I` followed by the inclusion of
`V_I`, is isomorphic to the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of
`regZeroSetOrientationEquivariantStructure 𝒜 k I` on `Z_I`. It commutes with the action of `Γ_I`
(`virtualOrientationSheafChartIso_equivariant`).

Milestone: *Virtual orientation sheaf* (`2JTFD`, `TRYF2@1`), the equivariant isomorphisms of the
virtual orientation sheaf with the sheaves on the charts, without their compatibility with the
maps between the charts. -/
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

end TauCeti.ImplicitAtlasWithBoundary

end
