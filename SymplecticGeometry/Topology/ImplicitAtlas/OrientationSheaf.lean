/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph.Corners
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
public import SymplecticGeometry.CategoryTheory.Sites.Whiskering.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.NormalCoordinate
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationLineSplitting
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic
public import SymplecticGeometry.Topology.Sheaves.Compose.ModuleCat
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Representation
public import TauCeti.RepresentationTheory.Pi.External
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.Topology.Maps.Closed
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Basic

/-!
# The orientation sheaves of the charts of an implicit atlas with boundary

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`) whose
thickenings `X_I` live in a universe `Type w`. The group `Γ_I = ∏_(α ∈ I) Γ_α` acts on `X_I` by
homeomorphisms and maps the regular locus `X_I^reg` to itself, so it acts on `X_I^reg`:
`TauCeti.ImplicitAtlas.Core.regLocusAct`, the restriction `TauCeti.ImplicitAtlas.restrictAct` of
that action to the regular loci, defined in `SymplecticGeometry.Topology.ImplicitAtlas.Basic`
for the data `TauCeti.ImplicitAtlas.Core` that implicit atlases with and without boundary share.

With the charts `TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace` of `X_I^reg`, the
transport of the orientation sheaf along these homeomorphisms is a `Γ_I`-equivariant structure,
in the sense of `SymplecticGeometry.EquivariantStructure`, on the orientation sheaf of `X_I^reg`:
`TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationSheafEquivariantStructure`, the case of
`SymplecticGeometry.orientationSheafEquivariantStructure` for this action. The fields `iso_one`
and `iso_mul` of the structure are its conditions on the identity and on products. Neither local
orientability nor the invertibility of the orders of the groups `Γ_α` is assumed. At a point `x`
of `X_I^reg` fixed by `g`, the transport along `g` is an endomorphism `σ_g` of the stalk at `x`:
`TauCeti.ImplicitAtlasWithBoundary.regLocusStalkMap`. It is the stalk action
`SymplecticGeometry.EquivariantStructure.stalkAction` of that equivariant structure
(`stalkAction_regLocusOrientationSheafEquivariantStructure`), so it respects the identity and
products (`regLocusStalkMap_one`, `regLocusStalkMap_mul`) by
`SymplecticGeometry.EquivariantStructure.stalkAction_one` and
`SymplecticGeometry.EquivariantStructure.stalkAction_mul`.

The other action of `Γ_I` that the orientation sheaf of the atlas is built from, on the
orientation line `k ⊗ o_(E_I)` of the obstruction space `E_I = ∏_(α ∈ I) E_α`, is Tau Ceti's:
`((Representation.externalPi fun α : I ↦ ρ α).orientation).baseChange k`, the scalar extension
of `Representation.orientation`, which acts by maps of pairs on the integral orientation line
`TauCeti.orientationModule`, free of rank one (`TauCeti.orientationModule.instInvertible`). As a
representation it satisfies the identity and composition laws by `map_one` and `map_mul`. Its
dual is `Representation.dualOrientationLine`.

From these two actions the file builds the sheaf `𝓛_I` of the chart at `I` on the regular
footprint `V_I ⊆ X`, for a commutative ring `k`, with `X`, the thickenings, the index set and
the obstruction spaces in one universe `Type w` (the sheaves of
`SymplecticGeometry.EquivariantStructure` live over spaces of the universe of `k`):

* `TauCeti.ImplicitAtlas.Core.regZeroSet`: the regular zero set
  `Z_I = {x ∈ X_I^reg | s_I(x) = 0}`, closed in `X_I^reg`
  (`TauCeti.ImplicitAtlas.Core.isClosed_regZeroSet`), which `Γ_I` maps to itself
  (`TauCeti.ImplicitAtlas.Core.mapsTo_regLocusAct_regZeroSet`), so that `Γ_I` acts on it
  (`TauCeti.ImplicitAtlas.Core.regZeroSetAct`);
* `TauCeti.ImplicitAtlas.Core.regZeroSetFootprint`: the footprint map `Z_I → V_I`, onto, open
  (`TauCeti.ImplicitAtlas.Core.isOpenMap_regZeroSetFootprint`) and invariant under `Γ_I`, whose
  fibres are `Γ_I`-orbits
  (`TauCeti.ImplicitAtlas.Core.exists_restrictAction_eq_of_regZeroSetFootprint_eq`);
* `TauCeti.ImplicitAtlas.Core.regZeroSetToBase`: the footprint map followed by the inclusion of
  `V_I`, the map `Z_I ⟶ X` of `TopCat` along which sheaves on `X` are pulled back to `Z_I`;
  the preimage of an open set under it (`TauCeti.ImplicitAtlas.Core.map_regZeroSetToBase_obj`);
  its images cover `X` (`TauCeti.ImplicitAtlas.Core.exists_regZeroSetToBase_eq`); it is
  invariant under `Γ_I` (`TauCeti.ImplicitAtlasWithBoundary.regZeroSetToBase_restrictAction`);
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationSheaf`: the orientation sheaf of
  `X_I^reg` pulled back to `Z_I`;
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure`: the
  `Γ_I`-equivariant sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I`, the restriction
  (`SymplecticGeometry.EquivariantStructure.restrict`) of the orientation sheaf of `X_I^reg` to
  `Z_I`, a closed subset, twisted by the orientation line
  (`SymplecticGeometry.EquivariantStructure.twist`);
* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheaf`: the sheaf of `Γ_I`-invariant
  sections of its pushforward to `V_I`
  (`SymplecticGeometry.EquivariantStructure.invariantPushforward`), with
  `chartOrientationSheaf_def`, and the description of its sections over every open set by
  `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafObjEquiv`, which is
  `SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv` read through
  `chartOrientationSheaf_def`, with its restrictions
  (`coe_chartOrientationSheafObjEquiv_map_apply`), and
  `mem_invariantSubmodule_regZeroSetOrientationEquivariantStructure_iff`; the global section
  `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafSection` that an invariant section over
  all of `Z_I` defines, which reads back as that section
  (`chartOrientationSheafObjEquiv_chartOrientationSheafSection`).

As for the equivariant structure, neither local orientability nor the invertibility of the
orders of the groups `Γ_α` is assumed.

For `I ⊆ J`, the file also sets up the spaces and maps on which the sheaves at `J` and at `I` are
compared, before any sheaf enters. The footprint map `ψ_IJ` of the slice
`TauCeti.ImplicitAtlasWithBoundary.regLocusSlice h ⊆ X_J^reg` over `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceFootprint`, a local homeomorphism, in
`SymplecticGeometry.Topology.ImplicitAtlas.NormalCoordinate`) intertwines the action of
`g ∈ Γ_J` with that of its restriction to `Γ_I` (from Tau Ceti's
`TauCeti.ImplicitAtlas.Core.footprintMap_act`). The points of the regular zero set `Z_J` that lie
in the slice form an open set `W_IJ` of `Z_J`
(`TauCeti.ImplicitAtlasWithBoundary.regZeroSetSlice`, `isOpen_regZeroSetSlice`), and `ψ_IJ` maps
it to `Z_I` (`TauCeti.ImplicitAtlasWithBoundary.regZeroSetSliceFootprint`), compatibly with the
inclusions `W_IJ → regLocusSlice h` and `Z_I → X_I^reg` and with the actions. For
`I ⊆ J ⊆ K`, `W_IK` lies in `W_JK` (`regZeroSetSlice_subset_regZeroSetSlice`, from
`TauCeti.ImplicitAtlasWithBoundary.regLocusSlice_subset_regLocusSlice`), `ψ_JK` maps `W_IK`
into `W_IJ` (`regZeroSetSliceFootprint_mem_regZeroSetSlice`, from
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceFootprint_mem_regLocusSlice`), and the
footprint maps compose as `ψ_IJ ∘ ψ_JK = ψ_IK` on `W_IK`
(`regZeroSetSliceFootprint_regZeroSetSliceFootprint`, from the cocycle condition of the atlas).

Over `W_IJ`, the sheaf `o_(X_J^reg) ⊗ o_(E_J)^∨` restricted from `Z_J` and the pullback along
`ψ_IJ` of `o_(X_I^reg) ⊗ o_(E_I)^∨` are isomorphic:
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetSliceOrientationIso`, with
`regZeroSetSliceOrientationIso_def`. It splits the orientation line of `E_J` along `I ⊆ J` with the
factors exchanged and the Koszul sign `(-1)^(dim E_I · dim E_(J∖I))`
(`Representation.orientationSplittingKoszul`). Then `regZeroSetSliceNormalOrientationIso` cancels
the factor `k ⊗ o(E_(J∖I))` against the normal directions of the slice by the slice isomorphism
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` for the normal coordinate
`s_(J∖I)`, and identifies the orientation sheaf of the slice with the pullback of that of
`X_I^reg` along the local homeomorphism `ψ_IJ`
(`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`): it is the restriction
`regLocusSliceInterNormalOrientationIso`, to the part `W_IJ = Z_J ↓∩ C` of the slice `C`, of the
isomorphism `regLocusSliceNormalOrientationIso` of these two steps on the whole slice
(`SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic`), for the regular zero
sets `Z_J` and `Z_I` (`regLocusSliceFootprint_mem_regZeroSet_iff`), so that the footprint map
`regZeroSetSliceFootprint h` is `regLocusSliceInterFootprint` for these sets
(`regZeroSetSlice_def`, `regZeroSetSliceFootprint_def`), and so is the comparison
(`regZeroSetSliceNormalOrientationIso_def`). Unfolded, as
`regZeroSetSliceNormalOrientationIso_eq`, the pullbacks along the two ways around the squares of
inclusions and footprint maps are matched by
`ofHom_subtypeVal_regZeroSetSlice_comp` and `ofHom_regZeroSetSliceFootprint_comp`. At a point of
`W_IJ` whose image lies in the manifold interior of the slice, the stalk map of
`regZeroSetSliceNormalOrientationIso` is the stalk isomorphism of the slice followed by the inverse
of that of the footprint `ψ_C = regLocusSliceFootprint h` of the slice:
`stalkPullbackIso_inv_stalkFunctor_map_regZeroSetSliceNormalOrientationIso_hom`, read through
`TopCat.Presheaf.stalkCompIso` and `TopCat.Sheaf.stalkPullbackIso`, from the stalk lemmas of the
steps (`SymplecticGeometry.IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom`,
`TopCat.Sheaf.stalkCompIso_ihom_stalkPullbackIso_inv_pullbackSheafComposeIso_inv_apply` and
`TopCat.Sheaf.stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_inv_app_comp_stalkPullbackIso_inv`).
At such a point, the stalk map of `regZeroSetSliceOrientationIso`, with germs of the twists read
as linear maps on the orientation lines, sends `f` to the map whose value at `l ∈ k ⊗ o(E_I)` is
the stalk map of `regZeroSetSliceNormalOrientationIso`, as above, applied to
`m ↦ f (e⁻¹ (m ⊗ l))`, where `e` is the signed splitting
`Representation.orientationSplittingKoszul`:
`stalkPullbackIso_inv_stalkFunctor_map_regZeroSetSliceOrientationIso_hom_apply`, from the stalk
lemmas of the precomposition followed by the currying
(`TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafComposeIhomTensorIso_hom_apply_pre`) and of
the moves of the twists past the pullbacks.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  (implicit atlases with boundary), 4.1.1 (the orientation line of a real vector space) and 4.1.3
  (the `Γ_I`-equivariant sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zeros of `s_I`, to which the
  virtual orientation sheaf pulls back), and Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

noncomputable section

open SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-- The regular zero set `Z_I = {x ∈ X_I^reg | s_I(x) = 0}`, as a subset of the regular locus:
the points of `X_I^reg` in the zero set `Z_∅I` of all the Kuranishi maps `s_α`, `α ∈ I`. -/
def regZeroSet (I : Finset A) : Set (𝒜.regLocus I) :=
  {x | (x : T I) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I}

@[simp]
theorem mem_regZeroSet {I : Finset A} {x : 𝒜.regLocus I} :
    x ∈ 𝒜.regZeroSet I ↔ (x : T I) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I :=
  Iff.rfl

/-- The regular zero set `Z_I` is closed in `X_I^reg`: it is the preimage of the zero set of the
continuous Kuranishi maps `s_α`, `α ∈ I`. -/
theorem isClosed_regZeroSet (I : Finset A) : IsClosed (𝒜.regZeroSet I) :=
  (isClosed_kuranishiZeroSet (𝒜.continuous_kuranishi I)).preimage continuous_subtypeVal

/-- The action of `Γ_I` on `X_I^reg` maps the regular zero set `Z_I` to itself. -/
theorem mapsTo_regLocusAct_regZeroSet (I : Finset A) (g : (α : I) → Γ α) :
    Set.MapsTo (𝒜.regLocusAct I g) (𝒜.regZeroSet I) (𝒜.regZeroSet I) := fun x hx ↦ by
  rw [mem_regZeroSet, coe_regLocusAct_apply]
  exact 𝒜.act_mem_kuranishiZeroSet g hx

/-- The action of `Γ_I` on the regular zero set `Z_I`: the action `regLocusAct` of `Γ_I` on
`X_I^reg`, restricted to `Z_I`, which it maps into itself (`mapsTo_regLocusAct_regZeroSet`), as
an action on the object `TopCat.of Z_I` of `TopCat`. It is reducible, so that the lemmas about
`TopCat.restrictAction` apply to it. -/
abbrev regZeroSetAct (I : Finset A) :
    ((α : I) → Γ α) →* (TopCat.of (𝒜.regZeroSet I) ≃ₜ TopCat.of (𝒜.regZeroSet I)) :=
  TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
    (𝒜.mapsTo_regLocusAct_regZeroSet I)

theorem regZeroSetAct_def (I : Finset A) :
    𝒜.regZeroSetAct I =
      TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I) :=
  (rfl)

-- Not `@[simp]`, for the reason given at `TopCat.restrictAction_apply_coe`.
/-- An element `g` of `Γ_I` acts on a point of `Z_I` as it acts on the regular locus
`X_I^reg`. -/
theorem coe_regZeroSetAct_apply (I : Finset A) (g : (α : I) → Γ α)
    (x : TopCat.of (𝒜.regZeroSet I)) :
    (𝒜.regZeroSetAct I g x : 𝒜.regLocus I) = 𝒜.regLocusAct I g x :=
  TopCat.restrictAction_apply_coe (Y := TopCat.of (𝒜.regLocus I)) _ _ _ g x

/-- The footprint map `Z_I → V_I` onto the regular footprint `V_I ⊆ X`: a point `x` of the
regular zero set goes to `ψ_∅I(x)`, read in `X` through `X_∅ ≃ₜ X`. -/
def regZeroSetFootprint (I : Finset A) : C(𝒜.regZeroSet I, 𝒜.footprint I) where
  toFun x :=
    ⟨𝒜.baseHomeomorph
      (𝒜.footprintMap (Finset.empty_subset I) ⟨x.val, 𝒜.mem_regZeroSet.1 x.property⟩),
    𝒜.mem_footprint.2 ⟨_, x.val.property, rfl⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (𝒜.baseHomeomorph.continuous.comp
      ((𝒜.continuous_footprintMap _).comp ?_)) _
    exact (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_regZeroSetFootprint_apply (I : Finset A) (x : 𝒜.regZeroSet I) :
    (𝒜.regZeroSetFootprint I x : X) =
      𝒜.baseHomeomorph
        (𝒜.footprintMap (Finset.empty_subset I) ⟨x.val, 𝒜.mem_regZeroSet.1 x.property⟩) :=
  (rfl)

/-- The footprint map `Z_I → V_I` is onto. -/
theorem surjective_regZeroSetFootprint (I : Finset A) :
    Function.Surjective (𝒜.regZeroSetFootprint I) := fun ⟨y, hy⟩ ↦ by
  obtain ⟨x, hx, rfl⟩ := 𝒜.mem_footprint.1 hy
  exact ⟨⟨⟨x, hx⟩, x.property⟩, rfl⟩

/-- Every point of `X` is the image of a point of some regular zero set `Z_I` under the footprint
map: the regular footprints cover `X` (`iUnion_footprint`) and the footprint maps are onto. -/
theorem exists_regZeroSetFootprint_eq (x : X) :
    ∃ I : Finset A, ∃ z : 𝒜.regZeroSet I, (𝒜.regZeroSetFootprint I z : X) = x := by
  obtain ⟨I, hI⟩ := Set.mem_iUnion.1 (𝒜.iUnion_footprint ▸ Set.mem_univ x)
  obtain ⟨z, hz⟩ := 𝒜.surjective_regZeroSetFootprint I ⟨x, hI⟩
  exact ⟨I, z, congrArg Subtype.val hz⟩

/-- The footprint map `Z_I → V_I` is open. The regular zero set `Z_I` is an open subset of the
zero set `Z_∅I`, since `X_I^reg` is open in `X_I`, and the footprint map `ψ_∅I` of the atlas is
open (`TauCeti.ImplicitAtlas.Core.isOpenMap_footprintMap`). -/
theorem isOpenMap_regZeroSetFootprint (I : Finset A) :
    IsOpenMap (𝒜.regZeroSetFootprint I) := by
  -- the inclusion of `Z_I` into `Z_∅I`
  let j : 𝒜.regZeroSet I → kuranishiZeroSet 𝒜.kuranishi ∅ I :=
    fun x ↦ ⟨x.val, 𝒜.mem_regZeroSet.1 x.property⟩
  have hj : IsOpenMap j := by
    refine Topology.IsInducing.isOpenMap ?_ ?_
    · have hval : Subtype.val ∘ j = Subtype.val ∘ Subtype.val := rfl
      refine .of_comp (by fun_prop) continuous_subtypeVal ?_
      rw [hval]
      exact Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    · convert (𝒜.isOpen_regLocus I).preimage continuous_subtypeVal
      exact Set.ext fun x ↦
        ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.val.property, fun hx ↦ ⟨⟨⟨x, hx⟩, x.property⟩, rfl⟩⟩
  exact (𝒜.baseHomeomorph.isOpenMap.comp ((𝒜.isOpenMap_footprintMap _).comp hj)).subtype_mk _

/-- The footprint map `Z_I → V_I` is invariant under `Γ_I`. -/
theorem regZeroSetFootprint_regLocusAct (I : Finset A) (g : (α : I) → Γ α)
    (x : 𝒜.regZeroSet I) :
    𝒜.regZeroSetFootprint I
        ((𝒜.regLocusAct I).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regZeroSet I) g x) =
      𝒜.regZeroSetFootprint I x := by
  refine Subtype.ext ?_
  rw [coe_regZeroSetFootprint_apply, coe_regZeroSetFootprint_apply]
  have h := 𝒜.footprintMap_zeroSetAct (Finset.empty_subset I) g
    ⟨x.val, 𝒜.mem_regZeroSet.1 x.property⟩
  rw [Subsingleton.elim (Finset.restrict₂ (π := Γ) (Finset.empty_subset I) g) 1, map_one,
    Homeomorph.one_apply] at h
  refine congrArg _ (Eq.trans (congrArg _ (Subtype.ext ?_)) h)
  rw [coe_zeroSetAct_apply, Subtype.coe_mk, MonoidHom.restrictHomeomorph_apply_coe,
    coe_regLocusAct_apply]

/-- Two points of `Z_I` with the same footprint differ by an element of `Γ_I`: the fibres of the
footprint map `Z_I → V_I` are `Γ_I`-orbits, the converse of `regZeroSetFootprint_regLocusAct`.
This is the atlas condition `footprintMap_eq_footprintMap_iff` for `∅ ⊆ I`. -/
theorem exists_restrictAction_eq_of_regZeroSetFootprint_eq {I : Finset A}
    {x y : 𝒜.regZeroSet I} (hxy : 𝒜.regZeroSetFootprint I x = 𝒜.regZeroSetFootprint I y) :
    ∃ g : (α : I) → Γ α, 𝒜.regZeroSetAct I g x = y := by
  have hxy' := congrArg Subtype.val hxy
  rw [coe_regZeroSetFootprint_apply, coe_regZeroSetFootprint_apply] at hxy'
  obtain ⟨g, -, hg⟩ := (𝒜.footprintMap_eq_footprintMap_iff (Finset.empty_subset I) _ _).1
    (𝒜.baseHomeomorph.injective hxy')
  refine ⟨g, Subtype.ext (Subtype.ext ?_)⟩
  rw [TopCat.restrictAction_apply_coe, coe_regLocusAct_apply]
  exact hg

/-- **The fibres of the footprint map are finite.** The points of the regular zero set `Z_J` with
a given footprint `p ∈ X` form a finite set: they lie in one orbit of the finite group `Γ_J`
(`exists_restrictAction_eq_of_regZeroSetFootprint_eq`), and the fibres of a map that are orbits
of a finite family are finite (`finite_preimage_singleton_of_fiber_eq_orbit`). -/
theorem finite_setOf_regZeroSetFootprint_eq (J : Finset A) (p : X) :
    {z : 𝒜.regZeroSet J | (𝒜.regZeroSetFootprint J z : X) = p}.Finite := by
  exact finite_preimage_singleton_of_fiber_eq_orbit (fun g ↦ 𝒜.regZeroSetAct J g)
    (fun _ _ hxy ↦ 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq (Subtype.ext hxy)) p

end TauCeti.ImplicitAtlas.Core

/-! ### The regular zeros of `X_J` over the regular locus of `X_I`

For `I ⊆ J`, the slice `C = regLocusSlice h ⊆ X_J^reg` over `X_I^reg`, the part `W_IJ` of the
regular zero set `Z_J` that lies in it, and the footprint maps `C → X_I^reg` and `W_IJ → Z_I`. -/

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The action of `g ∈ Γ_J` on `X_J^reg` maps the slice `regLocusSlice h` over `X_I^reg` into
itself. -/
theorem mapsTo_regLocusAct_regLocusSlice {I J : Finset A} (h : I ⊆ J) (g : (α : J) → Γ α) :
    Set.MapsTo (𝒜.regLocusAct J g) (𝒜.regLocusSlice h) (𝒜.regLocusSlice h) := by
  intro y hy'
  obtain ⟨hy, hreg⟩ := 𝒜.mem_regLocusSlice.1 hy'
  have hgy : (𝒜.regLocusAct J g y : T J) ∈ kuranishiZeroSet 𝒜.kuranishi I J := by
    rw [𝒜.coe_regLocusAct_apply]
    exact 𝒜.act_mem_kuranishiZeroSet g hy
  refine 𝒜.mem_regLocusSlice.2 ⟨hgy, 𝒜.footprintMap_zeroSetAct_mem_regLocus h g ?_ hreg⟩
  exact Subtype.ext (by rw [𝒜.coe_zeroSetAct_apply, 𝒜.coe_regLocusAct_apply])

/-- The footprint map of the slice intertwines the action of `g ∈ Γ_J` on the slice with that of
its restriction `g|_I ∈ Γ_I` on `X_I^reg`. -/
theorem regLocusSliceFootprint_regLocusAct {I J : Finset A} (h : I ⊆ J) (g : (α : J) → Γ α)
    (y : 𝒜.regLocusSlice h) :
    𝒜.regLocusSliceFootprint h
        ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice h) g y) =
      𝒜.regLocusAct I (Finset.restrict₂ (π := Γ) h g) (𝒜.regLocusSliceFootprint h y) := by
  refine Subtype.ext ?_
  simp only [coe_regLocusSliceFootprint_apply, MonoidHom.restrictHomeomorph_apply_coe,
    𝒜.coe_regLocusAct_apply]
  exact 𝒜.footprintMap_act h g ⟨y.val, (𝒜.mem_regLocusSlice.1 y.property).fst⟩ _

/-- The part `W_IJ` of the regular zero set `Z_J` that lies in the slice `regLocusSlice h` of
`X_J^reg` over `X_I^reg`, for `I ⊆ J`: the points of `Z_J` whose footprint `ψ_IJ` lies in
`X_I^reg`. -/
-- Exposed: `regZeroSetSlice_def` states it as `Z_J ↓∩ regLocusSlice h`, and
-- `regZeroSetSliceNormalOrientationIso_def` states that the slice comparison on this set is the
-- general one on `Z_J ↓∩ regLocusSlice h`, which needs this set to unfold to that one.
@[expose] def regZeroSetSlice {I J : Finset A} (h : I ⊆ J) : Set (𝒜.regZeroSet J) :=
  {x | (x : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h}

open Set.Notation in
/-- The part `W_IJ` of the regular zero set `Z_J` is its preimage `Z_J ↓∩ C` of the slice
`C = regLocusSlice h` under the inclusion `Z_J → X_J^reg`. -/
theorem regZeroSetSlice_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetSlice h = 𝒜.regZeroSet J ↓∩ 𝒜.regLocusSlice h :=
  (rfl)

@[simp]
theorem mem_regZeroSetSlice {I J : Finset A} {h : I ⊆ J} {x : 𝒜.regZeroSet J} :
    x ∈ 𝒜.regZeroSetSlice h ↔ (x : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h :=
  Iff.rfl

/-- A point `x` of the regular zero set `Z_J` lies in `W_IJ` exactly when its footprint `ψ_IJ(x)`
lies in `X_I^reg`. -/
theorem mem_regZeroSetSlice_iff_footprintMap_mem {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜.regZeroSet J) :
    x ∈ 𝒜.regZeroSetSlice h ↔ 𝒜.footprintMap h
      ⟨x.val, kuranishiZeroSet_mono _ (Finset.empty_subset I) J (𝒜.mem_regZeroSet.1 x.property)⟩
        ∈ 𝒜.regLocus I :=
  ⟨fun hx ↦ (𝒜.mem_regLocusSlice.1 hx).snd, fun hx ↦ 𝒜.mem_regLocusSlice.2 ⟨_, hx⟩⟩

/-- On a subset `s` of `X_J^reg` that lies in the zero set `Z_IJ`, the slice of `X_J^reg` over
`X_I^reg` is relatively open: there it is cut out by the open condition that the footprint
`ψ_IJ` lie in `X_I^reg`. -/
theorem isOpen_preimage_regLocusSlice {I J : Finset A} (h : I ⊆ J) {s : Set (𝒜.regLocus J)}
    (hs : ∀ y ∈ s, (y : T J) ∈ kuranishiZeroSet 𝒜.kuranishi I J) :
    IsOpen (((↑) : s → 𝒜.regLocus J) ⁻¹' 𝒜.regLocusSlice h) := by
  have hc : Continuous fun y : s ↦ 𝒜.footprintMap h ⟨(y : 𝒜.regLocus J), hs y y.property⟩ :=
    (𝒜.continuous_footprintMap h).comp
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
  convert (𝒜.isOpen_regLocus I).preimage hc using 1
  ext y
  exact ⟨fun hy ↦ (𝒜.mem_regLocusSlice.1 hy).snd,
    fun hy ↦ 𝒜.mem_regLocusSlice.2 ⟨hs y y.property, hy⟩⟩

/-- The part `W_IJ` of the regular zero set `Z_J` over `X_I^reg` is open in `Z_J`. -/
theorem isOpen_regZeroSetSlice {I J : Finset A} (h : I ⊆ J) :
    IsOpen (𝒜.regZeroSetSlice h) :=
  𝒜.isOpen_preimage_regLocusSlice h fun _ hy ↦
    kuranishiZeroSet_mono _ (Finset.empty_subset I) J (𝒜.mem_regZeroSet.1 hy)

/-- The inclusion of the part `W_IJ` of the regular zero set `Z_J` into the slice
`regLocusSlice h` of `X_J^reg` over `X_I^reg`. -/
def regZeroSetSliceInclusion {I J : Finset A} (h : I ⊆ J) :
    C(𝒜.regZeroSetSlice h, 𝒜.regLocusSlice h) :=
  ContinuousMap.preimageValInclusion (𝒜.regZeroSet J) (𝒜.regLocusSlice h)

@[simp]
theorem coe_regZeroSetSliceInclusion_apply {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜.regZeroSetSlice h) :
    (𝒜.regZeroSetSliceInclusion h x : 𝒜.regLocus J) = x.val.val :=
  (rfl)

/-- A point of the slice `C = regLocusSlice h` has its footprint in the regular zero set `Z_I`
exactly when it lies in `Z_J`. -/
theorem regLocusSliceFootprint_mem_regZeroSet_iff {I J : Finset A} (h : I ⊆ J)
    (y : 𝒜.regLocusSlice h) :
    𝒜.regLocusSliceFootprint h y ∈ 𝒜.regZeroSet I ↔ (y : 𝒜.regLocus J) ∈ 𝒜.regZeroSet J := by
  rw [ImplicitAtlas.Core.mem_regZeroSet, ImplicitAtlas.Core.mem_regZeroSet,
    coe_regLocusSliceFootprint_apply]
  exact (𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem h _).symm

/-- The footprint map `ψ_IJ : W_IJ → Z_I`, for `I ⊆ J`, from the part of the regular zero set
`Z_J` over `X_I^reg` to the regular zero set `Z_I`: a zero of `s_J` goes to a zero of `s_I`
(`regLocusSliceFootprint_mem_regZeroSet_iff`). It is the footprint map
`regLocusSliceInterFootprint` of the part `Z_J ↓∩ C` of the slice `C = regLocusSlice h`, which is
`W_IJ`. -/
-- Exposed, for `regZeroSetSliceFootprint_def` and `regZeroSetSliceNormalOrientationIso_def`, as
-- `regZeroSetSlice` is.
@[expose] def regZeroSetSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    C(𝒜.regZeroSetSlice h, 𝒜.regZeroSet I) :=
  𝒜.regLocusSliceInterFootprint h (𝒜.regLocusSliceFootprint_mem_regZeroSet_iff h)

/-- The footprint map `ψ_IJ : W_IJ → Z_I` is the footprint map `regLocusSliceInterFootprint` of
the part `Z_J ↓∩ C` of the slice `C = regLocusSlice h`, for the regular zero sets `Z_J` and
`Z_I`. -/
theorem regZeroSetSliceFootprint_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetSliceFootprint h =
      𝒜.regLocusSliceInterFootprint h (𝒜.regLocusSliceFootprint_mem_regZeroSet_iff h) :=
  (rfl)

/-- The footprint maps of `W_IJ` and of the slice commute with the inclusions `W_IJ → C` and
`Z_I → X_I^reg`. -/
@[simp]
theorem coe_regZeroSetSliceFootprint_apply {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜.regZeroSetSlice h) :
    (𝒜.regZeroSetSliceFootprint h x : 𝒜.regLocus I) =
      𝒜.regLocusSliceFootprint h (𝒜.regZeroSetSliceInclusion h x) := by
  rw [regZeroSetSliceFootprint_def]
  exact 𝒜.coe_regLocusSliceInterFootprint_apply h (𝒜.regLocusSliceFootprint_mem_regZeroSet_iff h) x

/-- For `I ⊆ J`, the footprint map `ψ_IJ : W_IJ → Z_I` is a local homeomorphism, as the
footprint map of the part `Z_J ↓∩ C` of the slice `C = regLocusSlice h`
(`isLocalHomeomorph_regLocusSliceInterFootprint`). -/
theorem isLocalHomeomorph_regZeroSetSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    IsLocalHomeomorph (𝒜.regZeroSetSliceFootprint h) := by
  rw [regZeroSetSliceFootprint_def]
  exact 𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
    (𝒜.regLocusSliceFootprint_mem_regZeroSet_iff h)

/-- The action of `g ∈ Γ_J` on the regular zero set `Z_J` maps `W_IJ` into itself. -/
theorem mapsTo_restrictAction_regZeroSetSlice {I J : Finset A} (h : I ⊆ J) (g : (α : J) → Γ α) :
    Set.MapsTo (𝒜.regZeroSetAct J g) (𝒜.regZeroSetSlice h) (𝒜.regZeroSetSlice h) := fun x hx ↦ by
  rw [mem_regZeroSetSlice, TopCat.restrictAction_apply_coe]
  exact 𝒜.mapsTo_regLocusAct_regLocusSlice h g hx

/-- The footprint map `W_IJ → Z_I` intertwines the action of `g ∈ Γ_J` on `W_IJ` with that of
its restriction `g|_I ∈ Γ_I` on `Z_I`. -/
theorem regZeroSetSliceFootprint_restrictAction {I J : Finset A} (h : I ⊆ J) (g : (α : J) → Γ α)
    (x : 𝒜.regZeroSetSlice h) :
    𝒜.regZeroSetSliceFootprint h
        ((𝒜.regZeroSetAct J).restrictHomeomorph _ (𝒜.mapsTo_restrictAction_regZeroSetSlice h) g
          x) =
      𝒜.regZeroSetAct I (Finset.restrict₂ (π := Γ) h g) (𝒜.regZeroSetSliceFootprint h x) := by
  refine Subtype.ext ?_
  rw [TopCat.restrictAction_apply_coe, coe_regZeroSetSliceFootprint_apply,
    coe_regZeroSetSliceFootprint_apply, ← regLocusSliceFootprint_regLocusAct]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_regZeroSetSliceInclusion_apply, MonoidHom.restrictHomeomorph_apply_coe,
    MonoidHom.restrictHomeomorph_apply_coe, coe_regZeroSetSliceInclusion_apply]
  exact TopCat.restrictAction_apply_coe (Y := TopCat.of (𝒜.regLocus J)) _ _ _ g x.val

/-- For `I ⊆ J ⊆ K`, the part `W_IK` of `Z_K` over `X_I^reg` lies in the part `W_JK` over
`X_J^reg`: a point of `Z_K` whose footprint `ψ_IK` is regular has a regular footprint `ψ_JK`. -/
theorem regZeroSetSlice_subset_regZeroSetSlice {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    𝒜.regZeroSetSlice (hIJ.trans hJK) ⊆ 𝒜.regZeroSetSlice hJK := fun _ hx ↦
  𝒜.mem_regZeroSetSlice.2 <|
    𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK (𝒜.mem_regZeroSetSlice.1 hx)

/-- For `I ⊆ J ⊆ K`, the footprint map `ψ_JK` sends a point of `W_IK` into `W_IJ`. -/
theorem regZeroSetSliceFootprint_mem_regZeroSetSlice {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) (x : 𝒜.regZeroSet K) (hI : x ∈ 𝒜.regZeroSetSlice (hIJ.trans hJK)) :
    𝒜.regZeroSetSliceFootprint hJK ⟨x, 𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK hI⟩ ∈
      𝒜.regZeroSetSlice hIJ := by
  have hx : 𝒜.regZeroSetSliceInclusion hJK
      ⟨x, 𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK hI⟩ =
      Set.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)
        ⟨_, 𝒜.mem_regZeroSetSlice.1 hI⟩ :=
    Subtype.ext (by simp)
  rw [mem_regZeroSetSlice, coe_regZeroSetSliceFootprint_apply, hx]
  exact 𝒜.regLocusSliceFootprint_mem_regLocusSlice hIJ hJK _

/-- **The cocycle condition on the regular zeros.** For `I ⊆ J ⊆ K`, on the part `W_IK` of `Z_K`
over `X_I^reg`, the footprint maps satisfy `ψ_IJ ∘ ψ_JK = ψ_IK`. -/
theorem regZeroSetSliceFootprint_regZeroSetSliceFootprint {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) (x : 𝒜.regZeroSet K) (hI : x ∈ 𝒜.regZeroSetSlice (hIJ.trans hJK)) :
    𝒜.regZeroSetSliceFootprint hIJ
        ⟨_, 𝒜.regZeroSetSliceFootprint_mem_regZeroSetSlice hIJ hJK x hI⟩ =
      𝒜.regZeroSetSliceFootprint (hIJ.trans hJK) ⟨x, hI⟩ := by
  refine Subtype.ext (Subtype.ext ?_)
  simp only [coe_regZeroSetSliceFootprint_apply, coe_regLocusSliceFootprint_apply,
    coe_regZeroSetSliceInclusion_apply]
  exact 𝒜.footprintMap_footprintMap_mk hIJ hJK _ (𝒜.mem_regLocusSlice.1 hI).fst

end TauCeti.ImplicitAtlasWithBoundary

open CategoryTheory Opposite TopCat TopologicalSpace TensorProduct

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-- The map `Z_I → X` from the regular zero set to `X`, as a morphism of `TopCat`: the footprint
map `Z_I → V_I` (`regZeroSetFootprint`) followed by the inclusion of the regular footprint `V_I`
into `X`. -/
def regZeroSetToBase (I : Finset A) : TopCat.of (𝒜.regZeroSet I) ⟶ TopCat.of X :=
  ofHom (𝒜.regZeroSetFootprint I) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.footprint I))

/-- The map `Z_I → X` is the footprint map followed by the inclusion of `V_I`. -/
theorem regZeroSetToBase_def (I : Finset A) :
    𝒜.regZeroSetToBase I =
      ofHom (𝒜.regZeroSetFootprint I) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)) :=
  (rfl)

/-- The underlying continuous map of `Z_I → X` is the footprint map followed by the inclusion
of `V_I`. -/
@[simp]
theorem regZeroSetToBase_hom (I : Finset A) :
    (𝒜.regZeroSetToBase I).hom =
      (ContinuousMap.subtypeVal (𝒜.footprint I)).comp (𝒜.regZeroSetFootprint I) :=
  (rfl)

/-- The map `Z_I → X` sends a point of the regular zero set to its footprint, read in `X`. -/
theorem regZeroSetToBase_apply (I : Finset A) (x : 𝒜.regZeroSet I) :
    𝒜.regZeroSetToBase I x = (𝒜.regZeroSetFootprint I x : X) :=
  (rfl)

/-- The preimage of an open set `U` of `X` under the map `Z_I → X` is the preimage under the
footprint map `Z_I → V_I` of the preimage of `U` under the inclusion of `V_I`. -/
theorem map_regZeroSetToBase_obj (I : Finset A) (U : Opens (TopCat.of X)) :
    (Opens.map (𝒜.regZeroSetToBase I)).obj U =
      (Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
        ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj U) := by
  rw [regZeroSetToBase_def, Opens.map_comp_obj]

/-- Every point of `X` is the image of a point of some regular zero set `Z_I` under the map
`Z_I → X`. -/
theorem exists_regZeroSetToBase_eq (x : X) :
    ∃ I : Finset A, ∃ z : TopCat.of (𝒜.regZeroSet I), 𝒜.regZeroSetToBase I z = x := by
  obtain ⟨I, z, hz⟩ := 𝒜.exists_regZeroSetFootprint_eq x
  exact ⟨I, z, (𝒜.regZeroSetToBase_apply I z).trans hz⟩

end TauCeti.ImplicitAtlas.Core

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The inclusion `W_IJ → Z_J → X_J^reg` factors through the slice: it is the inclusion
`W_IJ → regLocusSlice h` followed by the inclusion of the slice into `X_J^reg`. -/
theorem ofHom_subtypeVal_regZeroSetSlice_comp {I J : Finset A} (h : I ⊆ J) :
    ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet J)) =
      ofHom (𝒜.regZeroSetSliceInclusion h) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)) :=
  (TopCat.ofHom_preimageValInclusion_comp_subtypeVal _ _).symm

/-- The footprint map `ψ_IJ : W_IJ → Z_I` followed by the inclusion `Z_I → X_I^reg` is the
inclusion `W_IJ → regLocusSlice h` followed by the footprint map of the slice. -/
theorem ofHom_regZeroSetSliceFootprint_comp {I J : Finset A} (h : I ⊆ J) :
    ofHom (𝒜.regZeroSetSliceFootprint h) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)) =
      ofHom (𝒜.regZeroSetSliceInclusion h) ≫ ofHom (𝒜.regLocusSliceFootprint h) :=
  (𝒜.ofHom_preimageValInclusion_comp_regLocusSliceFootprint h
    (𝒜.regLocusSliceFootprint_mem_regZeroSet_iff h)).symm

variable (k : Type w) [Ring k]

/-- **The `Γ_I`-equivariant structure of the orientation sheaf of the regular locus** `X_I^reg`,
for its charts `regLocusChartedSpace I`: the isomorphism of `g` is the transport of the
orientation sheaf along the homeomorphism of `X_I^reg` by which `g` acts. -/
def regLocusOrientationSheafEquivariantStructure (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    EquivariantStructure (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
      (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) :=
  letI := 𝒜.regLocusChartedSpace I
  orientationSheafEquivariantStructure k _ (𝒜.regLocusAct I)

/-- The equivariant structure of the orientation sheaf of `X_I^reg` is the one of
`SymplecticGeometry.orientationSheafEquivariantStructure`, for the action `regLocusAct I`. -/
theorem regLocusOrientationSheafEquivariantStructure_def (I : Finset A) :
    𝒜.regLocusOrientationSheafEquivariantStructure k I =
      letI := 𝒜.regLocusChartedSpace I
      orientationSheafEquivariantStructure k _ (𝒜.regLocusAct I) :=
  (rfl)

/-- **The stalk map of a stabilizer.** For a point `x` of the regular locus `X_I^reg` and an
element `g ∈ Γ_I` fixing `x`, the endomorphism `σ_g` of the stalk at `x` of the orientation sheaf
of `X_I^reg` (for the charts `regLocusChartedSpace I`): the stalk endomorphism
`SymplecticGeometry.orientationSheafStalkEndOfHomeomorph` of the homeomorphism
`regLocusAct I g` at `x`, that is, its stalk isomorphism at `x` followed by the identification of
the stalks at `g x = x`. -/
def regLocusStalkMap {I : Finset A} (x : 𝒜.regLocus I) (g : (α : I) → Γ α)
    (hg : act I g x = x) :
    letI := 𝒜.regLocusChartedSpace I
    (orientationSheaf k (𝒜.regLocus I)
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk x ⟶
      (orientationSheaf k (𝒜.regLocus I)
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk x :=
  letI := 𝒜.regLocusChartedSpace I
  orientationSheafStalkEndOfHomeomorph k (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
    (𝒜.regLocusAct I g) x (𝒜.regLocusAct_apply_eq_self_iff.2 hg)

theorem regLocusStalkMap_def {I : Finset A} (x : 𝒜.regLocus I) (g : (α : I) → Γ α)
    (hg : act I g x = x) :
    𝒜.regLocusStalkMap k x g hg =
      letI := 𝒜.regLocusChartedSpace I
      orientationSheafStalkEndOfHomeomorph k (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
        (𝒜.regLocusAct I g) x (𝒜.regLocusAct_apply_eq_self_iff.2 hg) :=
  (rfl)

/-- For `g ∈ Γ_I` fixing a point `x` of `X_I^reg` (`hg : regLocusAct I g x = x`), the action of
`g` on the stalk at `x` through the equivariant structure
`regLocusOrientationSheafEquivariantStructure` is the stalk map `regLocusStalkMap` of `g` at `x`,
whose fixed-point hypothesis in `T I` is derived from `hg`. -/
theorem stalkAction_regLocusOrientationSheafEquivariantStructure {I : Finset A}
    {x : 𝒜.regLocus I} {g : (α : I) → Γ α} (hg : 𝒜.regLocusAct I g x = x) :
    (𝒜.regLocusOrientationSheafEquivariantStructure k I).stalkAction hg =
      𝒜.regLocusStalkMap k x g
        (𝒜.regLocusAct_apply_eq_self_iff.1 hg) := by
  let := 𝒜.regLocusChartedSpace I
  rw [regLocusOrientationSheafEquivariantStructure_def, regLocusStalkMap_def]
  exact stalkAction_orientationSheafEquivariantStructure k _ _ _

/-- The identity of `Γ_I` acts on every stalk of the orientation sheaf of `X_I^reg` as the
identity. -/
@[simp]
theorem regLocusStalkMap_one {I : Finset A} (x : 𝒜.regLocus I) (h1 : act I 1 x = x) :
    𝒜.regLocusStalkMap k x 1 h1 = 𝟙 _ := by
  rw [← 𝒜.stalkAction_regLocusOrientationSheafEquivariantStructure k
    (𝒜.regLocusAct_apply_eq_self_iff.2 h1)]
  exact EquivariantStructure.stalkAction_one _ _

/-- If `g` and `h` fix `x`, the stalk map of `g * h` at `x` is that of `h` followed by that
of `g`. -/
@[reassoc]
theorem regLocusStalkMap_mul {I : Finset A} (x : 𝒜.regLocus I) (g h : (α : I) → Γ α)
    (hg : act I g x = x) (hh : act I h x = x) (hgh : act I (g * h) x = x) :
    𝒜.regLocusStalkMap k x (g * h) hgh =
      𝒜.regLocusStalkMap k x h hh ≫ 𝒜.regLocusStalkMap k x g hg := by
  rw [← 𝒜.stalkAction_regLocusOrientationSheafEquivariantStructure k
      (𝒜.regLocusAct_apply_eq_self_iff.2 hgh),
    ← 𝒜.stalkAction_regLocusOrientationSheafEquivariantStructure k
      (𝒜.regLocusAct_apply_eq_self_iff.2 hh),
    ← 𝒜.stalkAction_regLocusOrientationSheafEquivariantStructure k
      (𝒜.regLocusAct_apply_eq_self_iff.2 hg)]
  exact EquivariantStructure.stalkAction_mul _ _ _ _

end TauCeti.ImplicitAtlasWithBoundary

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The footprint map `Z_I → V_I` is invariant under the action of `Γ_I` on `Z_I`. -/
theorem regZeroSetFootprint_restrictAction (I : Finset A) (g : (α : I) → Γ α)
    (x : TopCat.of (𝒜.regZeroSet I)) :
    ofHom (𝒜.regZeroSetFootprint I) (𝒜.regZeroSetAct I g x) =
      ofHom (𝒜.regZeroSetFootprint I) x := by
  rw [ConcreteCategory.hom_ofHom, ImplicitAtlas.Core.regZeroSetAct_def, restrictAction_def]
  exact 𝒜.regZeroSetFootprint_regLocusAct I g x

/-- The map `Z_I → X` is invariant under the action of `Γ_I` on `Z_I`. -/
theorem regZeroSetToBase_restrictAction (I : Finset A) (g : (α : I) → Γ α)
    (x : TopCat.of (𝒜.regZeroSet I)) :
    𝒜.regZeroSetToBase I (𝒜.regZeroSetAct I g x) =
      𝒜.regZeroSetToBase I x := by
  have h := 𝒜.regZeroSetFootprint_restrictAction I g x
  rw [ConcreteCategory.hom_ofHom] at h
  rw [ImplicitAtlas.Core.regZeroSetToBase_apply, ImplicitAtlas.Core.regZeroSetToBase_apply, h]

end TauCeti.ImplicitAtlasWithBoundary

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

variable (k : Type w) [CommRing k]

/-- **The orientation sheaf of `X_I^reg` restricted to the regular zero set** `Z_I`: the
pullback (`TopCat.Sheaf.pullback`) of the orientation sheaf of `X_I^reg` along the
inclusion `Z_I → X_I^reg`. -/
-- Exposed: the equivariant structures below have the pullback in their types, and their
-- statements and those of later files see this sheaf as that pullback.
@[expose] def regZeroSetOrientationSheaf (I : Finset A) :
    (TopCat.of (𝒜.regZeroSet I)).Sheaf (ModuleCat.{w} k) :=
  letI := 𝒜.regLocusChartedSpace I
  (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))).obj
    (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))

theorem regZeroSetOrientationSheaf_def (I : Finset A) :
    𝒜.regZeroSetOrientationSheaf k I =
      letI := 𝒜.regLocusChartedSpace I
      (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))).obj
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) :=
  (rfl)

/-- **The sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zero set** `Z_I`: the restricted
orientation sheaf `regZeroSetOrientationSheaf` twisted by the orientation line
`k ⊗ o_(E_I)` of `E_I = ∏_(α ∈ I) E_α`, that is, the sheaf whose sections over `W` are the
linear maps from `k ⊗ o_(E_I)` to the sections of `regZeroSetOrientationSheaf k I` over `W`.
It carries the `Γ_I`-equivariant structure `regZeroSetOrientationEquivariantStructure`. -/
-- Reducible: it only names the sheaf in statements, and `rw` and `simp` must still see it as a
-- `sheafCompose` of an internal hom, for instance through the restriction maps of `ihom`.
abbrev regZeroSetTwistedOrientationSheaf (I : Finset A) :
    (TopCat.of (𝒜.regZeroSet I)).Sheaf (ModuleCat.{w} k) :=
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
    (𝒜.regZeroSetOrientationSheaf k I)

theorem regZeroSetTwistedOrientationSheaf_def (I : Finset A) :
    𝒜.regZeroSetTwistedOrientationSheaf k I =
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I) :=
  (rfl)

/-- **The `Γ_I`-equivariant sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zero set** `Z_I`: the
restriction `SymplecticGeometry.EquivariantStructure.restrict` to `Z_I` of the orientation sheaf
of `X_I^reg` with its equivariant structure `regLocusOrientationSheafEquivariantStructure`,
twisted (`SymplecticGeometry.EquivariantStructure.twist`) by the orientation line
`k ⊗ o_(E_I)` of `E_I = ∏_(α ∈ I) E_α` with the action of `Γ_I` by the signs of the
determinants. Its sections over `W` are the linear maps from `k ⊗ o_(E_I)` to the sections over
`W` of the restricted orientation sheaf `regZeroSetOrientationSheaf`. -/
def regZeroSetOrientationEquivariantStructure (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    EquivariantStructure (𝒜.regZeroSetAct I) (𝒜.regZeroSetTwistedOrientationSheaf k I) :=
  ((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
    (𝒜.mapsTo_regLocusAct_regZeroSet I)).twist
      ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k)

theorem regZeroSetOrientationEquivariantStructure_def (I : Finset A) :
    𝒜.regZeroSetOrientationEquivariantStructure k I =
      ((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I)).twist
          ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k) :=
  (rfl)

/-- **The orientation sheaf of the chart at `I`**, the sheaf `𝓛_I` of `k`-modules on the regular
footprint `V_I ⊆ X`: the sheaf of `Γ_I`-invariant sections of the pushforward, along the footprint
map `Z_I → V_I`, of the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zero set
(`regZeroSetOrientationEquivariantStructure`). Its sections over `U` are the sections of
`o_(X_I^reg) ⊗ o_(E_I)^∨` over the preimage of `U` in `Z_I` that every element of `Γ_I` fixes
(`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv` and
`mem_invariantSubmodule_regZeroSetOrientationEquivariantStructure_iff`). Neither local
orientability nor the invertibility of the orders of the groups `Γ_α` is assumed. -/
def chartOrientationSheaf (I : Finset A) :
    (TopCat.of (𝒜.footprint I)).Sheaf (ModuleCat.{w} k) :=
  (𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforward
    (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I)

theorem chartOrientationSheaf_def (I : Finset A) :
    𝒜.chartOrientationSheaf k I =
      (𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforward
        (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) :=
  (rfl)

/-- **The sections of the orientation sheaf of the chart at `I` over an open `U` of `V_I`** are
the `Γ_I`-invariant sections of `o_(X_I^reg) ⊗ o_(E_I)^∨` over the preimage of `U` in `Z_I`: the
linear equivalence `SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`, read
through `chartOrientationSheaf_def`. -/
def chartOrientationSheafObjEquiv (I : Finset A) (U : Opens (TopCat.of (𝒜.footprint I))) :
    (𝒜.chartOrientationSheaf k I).obj.obj (op U) ≃ₗ[k]
      (𝒜.regZeroSetOrientationEquivariantStructure k I).invariantSubmodule
        (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) U :=
  (((sheafToPresheaf _ _).mapIso (eqToIso (𝒜.chartOrientationSheaf_def k I))).app
      (op U)).toLinearEquiv.trans
    ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
      (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) U)

theorem chartOrientationSheafObjEquiv_apply (I : Finset A)
    (U : Opens (TopCat.of (𝒜.footprint I))) (s : (𝒜.chartOrientationSheaf k I).obj.obj (op U)) :
    𝒜.chartOrientationSheafObjEquiv k I U s =
      (𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
        (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) U
        ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app (op U) s) :=
  (rfl)

theorem chartOrientationSheafObjEquiv_symm_apply (I : Finset A)
    (U : Opens (TopCat.of (𝒜.footprint I)))
    (s : (𝒜.regZeroSetOrientationEquivariantStructure k I).invariantSubmodule
      (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) U) :
    (𝒜.chartOrientationSheafObjEquiv k I U).symm s =
      (eqToHom (𝒜.chartOrientationSheaf_def k I).symm).hom.app (op U)
        (((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
          (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) U).symm s) :=
  (rfl)

/-- Read through `chartOrientationSheafObjEquiv`, the restriction of a section of the orientation
sheaf of the chart at `I` along `V ⊆ U` is the restriction of the corresponding section of
`o_(X_I^reg) ⊗ o_(E_I)^∨` along the preimages of `V ⊆ U` in `Z_I`. -/
-- Not `@[simp]`: as for `chartOrientationSheafObjEquiv_chartOrientationSheafSection`, `simp` first
-- rewrites the type of the sections inside the coercion (by `sheafCompose_obj_obj`), and the lemma
-- then no longer matches.
theorem coe_chartOrientationSheafObjEquiv_map_apply (I : Finset A)
    {U V : Opens (TopCat.of (𝒜.footprint I))} (f : op U ⟶ op V)
    (s : (𝒜.chartOrientationSheaf k I).obj.obj (op U)) :
    (𝒜.chartOrientationSheafObjEquiv k I V ((𝒜.chartOrientationSheaf k I).obj.map f s) :
        (𝒜.regZeroSetTwistedOrientationSheaf k I).obj.obj
          (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj V))) =
      (𝒜.regZeroSetTwistedOrientationSheaf k I).obj.map
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).op.map f)
        (𝒜.chartOrientationSheafObjEquiv k I U s :
          (𝒜.regZeroSetTwistedOrientationSheaf k I).obj.obj
            (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj U))) := by
  rw [chartOrientationSheafObjEquiv_apply, chartOrientationSheafObjEquiv_apply,
    ← ConcreteCategory.comp_apply, (eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.naturality,
    ConcreteCategory.comp_apply, EquivariantStructure.coe_invariantPushforwardObjEquiv_map_apply]

/-- **The global section of the orientation sheaf of the chart at `I`** that a `Γ_I`-invariant
section `s` of `o_(X_I^reg) ⊗ o_(E_I)^∨` over the whole regular zero set `Z_I` defines: its image
under the inverse of `chartOrientationSheafObjEquiv` over all of `V_I`. -/
def chartOrientationSheafSection (I : Finset A)
    (s : (𝒜.regZeroSetOrientationEquivariantStructure k I).invariantSubmodule
      (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) ⊤) :
    (𝒜.chartOrientationSheaf k I).obj.obj (op ⊤) :=
  (𝒜.chartOrientationSheafObjEquiv k I ⊤).symm s

theorem chartOrientationSheafSection_def (I : Finset A)
    (s : (𝒜.regZeroSetOrientationEquivariantStructure k I).invariantSubmodule
      (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) ⊤) :
    𝒜.chartOrientationSheafSection k I s = (𝒜.chartOrientationSheafObjEquiv k I ⊤).symm s :=
  (rfl)

/-- Read back through `chartOrientationSheafObjEquiv`, the section
`chartOrientationSheafSection 𝒜 k I s` is `s`. -/
-- Not `@[simp]`: `simp` first rewrites the type of the sections inside the coercion of
-- `chartOrientationSheafObjEquiv` (by `sheafCompose_obj_obj`), and the lemma then no longer
-- matches.
theorem chartOrientationSheafObjEquiv_chartOrientationSheafSection (I : Finset A)
    (s : (𝒜.regZeroSetOrientationEquivariantStructure k I).invariantSubmodule
      (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) ⊤) :
    𝒜.chartOrientationSheafObjEquiv k I ⊤ (𝒜.chartOrientationSheafSection k I s) = s := by
  rw [chartOrientationSheafSection_def, LinearEquiv.apply_symm_apply]

/-- **The sections of the orientation sheaf of the chart at `I`.** Let `U` be open in `V_I`
and `W` its preimage in `Z_I`. A linear map `φ` from the orientation line `k ⊗ o_(E_I)` to the
sections over `W` of the restriction to `Z_I` of the orientation sheaf of `X_I^reg`, a section
of `o_(X_I^reg) ⊗ o_(E_I)^∨` over `W`, is a section of `chartOrientationSheaf 𝒜 k I` over `U`
if and only if, for every `g ∈ Γ_I`, precomposing `φ` with the action of `g⁻¹` on the orientation
line and following it by the restriction along `g⁻¹ W = W` and by the action of `g` on the
restricted orientation sheaf gives back `φ`. -/
theorem mem_invariantSubmodule_regZeroSetOrientationEquivariantStructure_iff (I : Finset A)
    (U : Opens (TopCat.of (𝒜.footprint I)))
    (φ : ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)) ⟶
      (𝒜.regZeroSetOrientationSheaf k I).obj.obj
        (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj U))) :
    φ ∈ (𝒜.regZeroSetOrientationEquivariantStructure k I).invariantSubmodule
        (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) U ↔
      ∀ g : (α : I) → Γ α,
        ((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
            (𝒜.mapsTo_regLocusAct_regZeroSet I)).translate (ofHom (𝒜.regZeroSetFootprint I))
            (𝒜.regZeroSetFootprint_restrictAction I) g U ∘ₗ φ.hom ∘ₗ
          (Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k g⁻¹ = φ.hom := by
  refine ((𝒜.regZeroSetOrientationEquivariantStructure k I).mem_invariantSubmodule_iff
    (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) U φ).trans ?_
  refine forall_congr' fun g ↦ ?_
  refine (Eq.congr_left ((𝒜.regZeroSetOrientationEquivariantStructure k I).translate_apply
    (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) g U φ)).trans ?_
  rw [regZeroSetOrientationEquivariantStructure_def]
  refine ModuleCat.hom_ext_iff.trans (Eq.congr_left
    ((EquivariantStructure.twist_iso_hom_app_apply _ _ g _ _).trans ?_))
  rw [EquivariantStructure.translate_def, ModuleCat.hom_comp, LinearMap.comp_assoc]
  -- the restriction maps of `sheafCompose _ (ihom L)` are those of `ihom L`, by definition
  exact congrArg (_ ∘ₗ · ∘ₗ _) (ModuleCat.ihom_map_hom _ φ)

/-- **The twisted orientation sheaf on the slice of the regular zeros**, for `I ⊆ J`. Write
`W_IJ = regZeroSetSlice h ⊆ Z_J`, `w : W_IJ → Z_J` for the inclusion and
`𝓕_J = regZeroSetOrientationSheaf k J`. This is the sheaf `Hom(k ⊗ o(E_(J∖I)), w^* 𝓕_J)` of
`k`-modules on `W_IJ`, where `E_(J∖I) = ∏_(α ∈ J∖I) E_α`: the pullback of `𝓕_J` to the slice,
twisted by the orientation line of the normal factor. It is the source of the slice comparison
`regZeroSetSliceNormalOrientationIso`. -/
-- Reducible: it only names the sheaf in statements, and `rw` and `simp` must still see it as a
-- `sheafCompose` of an internal hom of a pullback, as for `regZeroSetTwistedOrientationSheaf`.
abbrev regZeroSetSliceTwistedOrientationSheaf {I J : Finset A} (h : I ⊆ J) :
    (TopCat.of (𝒜.regZeroSetSlice h)).Sheaf (ModuleCat.{w} k) :=
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
    ((Sheaf.pullback (ModuleCat.{w} k)
      (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
      (𝒜.regZeroSetOrientationSheaf k J))

theorem regZeroSetSliceTwistedOrientationSheaf_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetSliceTwistedOrientationSheaf k h =
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
          (𝒜.regZeroSetOrientationSheaf k J)) :=
  (rfl)

/-- **The slice comparison of orientation sheaves over the regular zeros**, for `I ⊆ J`. Write
`W_IJ = regZeroSetSlice h ⊆ Z_J`, `w : W_IJ → Z_J` for the inclusion,
`ψ = regZeroSetSliceFootprint h : W_IJ → Z_I`, and `𝓕_I = regZeroSetOrientationSheaf k I`, the
restriction to `Z_I` of the orientation sheaf of `X_I^reg`. This is the isomorphism
`Hom(k ⊗ o(E_(J∖I)), w^* 𝓕_J) ≅ ψ^* 𝓕_I` of sheaves of `k`-modules on `W_IJ`, where
`E_(J∖I) = ∏_(α ∈ J∖I) E_α`. With `C = regLocusSlice h` charted as the slice of the normal
coordinate `s_(J∖I)` (`isNormalCoordinate_regLocusSlice`), `r : W_IJ → C` the inclusion and
`ψ_C = regLocusSliceFootprint h : C → X_I^reg`, it is the restriction
`regLocusSliceInterNormalOrientationIso` of the slice comparison on `C` to the part
`Z_J ↓∩ C = W_IJ` of the slice, for `Y = Z_J` and `Y' = Z_I`
(`regLocusSliceFootprint_mem_regZeroSet_iff`). Unfolded
(`regZeroSetSliceNormalOrientationIso_eq`), it is the composite of

* the pullbacks along `W_IJ → Z_J → X_J^reg` and `W_IJ → C → X_J^reg` identified
  (`ofHom_subtypeVal_regZeroSetSlice_comp`);
* the twist by `k ⊗ o(E_(J∖I))` moved past the pullback along `r`
  (`TopCat.Sheaf.pullbackSheafComposeIso`);
* `r^*` of the slice comparison `regLocusSliceNormalOrientationIso` on `C`: the slice
  isomorphism `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` followed by the
  inverse of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the local
  homeomorphism `ψ_C` (`isLocalHomeomorph_regLocusSliceFootprint`);
* the pullbacks along `W_IJ → C → X_I^reg` and `W_IJ → Z_I → X_I^reg` identified
  (`ofHom_regZeroSetSliceFootprint_comp`).

The line `k ⊗ o(F)` of the slice isomorphism is `k ⊗ o(E_(J∖I))` itself, since the target `F`
of `TauCeti.kuranishiSdiff` is `E_(J∖I)`. -/
def regZeroSetSliceNormalOrientationIso {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetSliceTwistedOrientationSheaf k h ≅
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regZeroSetSliceFootprint h))).obj
        (𝒜.regZeroSetOrientationSheaf k I) :=
  𝒜.regLocusSliceInterNormalOrientationIso k h (𝒜.regLocusSliceFootprint_mem_regZeroSet_iff h)

/-- The slice comparison `regZeroSetSliceNormalOrientationIso` is the restriction
`regLocusSliceInterNormalOrientationIso` of the comparison on the slice `C = regLocusSlice h` to
its part `W_IJ = Z_J ↓∩ C`, for the regular zero sets `Z_J` and `Z_I`. -/
theorem regZeroSetSliceNormalOrientationIso_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetSliceNormalOrientationIso k h =
      𝒜.regLocusSliceInterNormalOrientationIso k h
        (𝒜.regLocusSliceFootprint_mem_regZeroSet_iff h) :=
  (rfl)

/-- `regZeroSetSliceNormalOrientationIso` as the composite of the four steps listed there. -/
theorem regZeroSetSliceNormalOrientationIso_eq {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetSliceNormalOrientationIso k h =
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.regLocusChartedSpace I
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
              (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp h)).app _ ≪≫
            (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).symm.app _) ≪≫
        (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (ofHom (𝒜.regZeroSetSliceInclusion h))).symm.app _ ≪≫
        (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regZeroSetSliceInclusion h))).mapIso
          (𝒜.regLocusSliceNormalOrientationIso k h) ≪≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).app _ ≪≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (𝒜.ofHom_regZeroSetSliceFootprint_comp h)).symm.app _ := by
  rw [regZeroSetSliceNormalOrientationIso_def]
  ext : 1
  rw [regLocusSliceInterNormalOrientationIso_hom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  congr 2

/-- **The stalks of the slice comparison over the interior of the slice.** For `I ⊆ J`, let `y`
be a point of `W_IJ = regZeroSetSlice h` whose image `x = r y` under the inclusion
`r : W_IJ → C` lies in the manifold interior of the slice `C = regLocusSlice h`, for its charts as
the slice of the normal coordinate `s_(J∖I)` (`isNormalCoordinate_regLocusSlice`).

Read a germ `s` at `y` of `Hom(k ⊗ o(E_(J∖I)), w^* 𝓕_J)` as a linear map `f` from
`k ⊗ o(E_(J∖I))` to the stalk of the orientation sheaf of `X_J^reg` at `x`: through
`TopCat.Presheaf.stalkCompIso` and the inverses of `TopCat.Sheaf.stalkPullbackIso` along
`w : W_IJ → Z_J` and along `Z_J → X_J^reg`, followed by `eqToHom` from the stalk at the image of
`y` in `X_J^reg` to the stalk at the equal point `x` (`coe_regZeroSetSliceInclusion_apply`).
Read the image of `s` under the stalk map at `y` of `regZeroSetSliceNormalOrientationIso` in the
stalk of the orientation sheaf of `X_I^reg` at `ψ y`, through the inverses of
`stalkPullbackIso` along `ψ = regZeroSetSliceFootprint h` and along `Z_I → X_I^reg`.

Then it is obtained from `f` in three steps: the element of the stalk of the orientation sheaf of
`C` at `x` that the normal factor of the slice on stalks at `x`
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv`) attaches to `f` through
`Module.Invertible.linearMapEquivOfEquivTensor`, as
`SymplecticGeometry.IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom` reads the
slice isomorphism; its image under the stalk map at `x` of the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the local homeomorphism
`ψ_C = regLocusSliceFootprint h` (which
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk` describes in local
homology), read in the stalk at `ψ_C x` through the inverse of `stalkPullbackIso` along `ψ_C`;
and `eqToHom` to the stalk at the equal point `ψ y` (`coe_regZeroSetSliceFootprint_apply`).

Points of `C` on its boundary are left out. -/
theorem stalkPullbackIso_inv_stalkFunctor_map_regZeroSetSliceNormalOrientationIso_hom
    {I J : Finset A} (h : I ⊆ J) (y : 𝒜.regZeroSetSlice h)
    (hy : letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      𝒜.regZeroSetSliceInclusion h y ∈
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).interior (𝒜.regLocusSlice h))
    (s : ↑(Presheaf.stalk (X := TopCat.of (𝒜.regZeroSetSlice h))
      (𝒜.regZeroSetSliceTwistedOrientationSheaf k h).obj y)) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    (Sheaf.stalkPullbackIso (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
        (ofHom (𝒜.regZeroSetSliceFootprint h) y)).inv
      ((Sheaf.stalkPullbackIso (ModuleCat.{w} k) (ofHom (𝒜.regZeroSetSliceFootprint h))
        (𝒜.regZeroSetOrientationSheaf k I) y).inv
        ((Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (𝒜.regZeroSetSlice h)) y).map
          (𝒜.regZeroSetSliceNormalOrientationIso k h).hom.hom s)) =
      eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
          (𝒜.coe_regZeroSetSliceFootprint_apply h y).symm)
      ((Sheaf.stalkPullbackIso (ModuleCat.{w} k) (ofHom (𝒜.regLocusSliceFootprint h))
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
        (𝒜.regZeroSetSliceInclusion h y)).inv
        ((Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (𝒜.regLocusSlice h))
            (𝒜.regZeroSetSliceInclusion h y)).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusSliceFootprint h)
            (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)).inv.hom
          (Module.Invertible.linearMapEquivOfEquivTensor
            ((𝒜.isNormalCoordinate_regLocusSlice h).orientationSheafStalkEquiv k
              (𝒜.regZeroSetSliceInclusion h y)
              (((𝒜.isNormalCoordinate_regLocusSlice h).mem_interior_iff _).1 hy) hy)
            ((Presheaf.stalkCompIso (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
                (X := TopCat.of (𝒜.regZeroSetSlice h)) y
                ((Sheaf.pullback (ModuleCat.{w} k)
                  (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
                  (𝒜.regZeroSetOrientationSheaf k J)).presheaf).hom s ≫
              (Sheaf.stalkPullbackIso (ModuleCat.{w} k)
                (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))
                (𝒜.regZeroSetOrientationSheaf k J) y).inv ≫
              (Sheaf.stalkPullbackIso (ModuleCat.{w} k)
                (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet J)))
                (orientationSheaf k (𝒜.regLocus J)
                  (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))
                (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) y)).inv ≫
              eqToHom (congrArg (orientationSheaf k (𝒜.regLocus J)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))).presheaf.stalk
                (𝒜.coe_regZeroSetSliceInclusion_apply h y).symm)).hom))) := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  rw [regZeroSetSliceNormalOrientationIso_eq]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom]
  -- `erw` here and below: the sheaves of the steps agree with those of the lemmas only up to
  -- unfolding `Functor.comp_obj`, `sheafCompose_obj_obj` and `regZeroSetOrientationSheaf`
  erw [Sheaf.stalkFunctor_map_comp_hom_apply, Sheaf.stalkFunctor_map_comp_hom_apply,
    Sheaf.stalkFunctor_map_comp_hom_apply]
  -- the last two steps, the pullbacks along `W_IJ → C → X_I^reg` and `W_IJ → Z_I → X_I^reg`
  -- identified, are the identification of the stalks at `ψ_C x` and `ψ y`
  have hDE := fun z ↦ ConcreteCategory.congr_hom
    (Sheaf.stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_inv_app_comp_stalkPullbackIso_inv
      (ofHom (𝒜.regZeroSetSliceInclusion h)) (ofHom (𝒜.regLocusSliceFootprint h))
      (ofHom (𝒜.regZeroSetSliceFootprint h)) (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
      rfl (𝒜.ofHom_regZeroSetSliceFootprint_comp h)
      (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
      y) z
  simp only [ConcreteCategory.comp_apply] at hDE
  erw [hDE]
  refine congrArg _ ?_
  -- the slice step, pulled back along `r`, is read at `x`
  have hC := fun z ↦ ConcreteCategory.congr_hom (Sheaf.stalkPullbackIso_inv_naturality
    (ofHom (𝒜.regZeroSetSliceInclusion h)) (𝒜.regLocusSliceNormalOrientationIso k h).hom y) z
  simp only [ConcreteCategory.comp_apply] at hC
  erw [hC]
  -- the slice comparison on `C` on stalks at the interior point `x`
  refine congrArg _
    ((𝒜.stalkFunctor_map_regLocusSliceNormalOrientationIso_hom k h _ hy _).trans ?_)
  refine congrArg _ (congrArg _ (congrArg ModuleCat.Hom.hom ?_))
  -- the first two steps, the pullbacks along `W_IJ → Z_J → X_J^reg` and `W_IJ → C → X_J^reg`
  -- identified and the twist moved past the pullback along `r`, read through `stalkCompIso`
  have hP :=
    Sheaf.stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_inv_app_comp_stalkPullbackIso_inv
    (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))
    (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet J))) (ofHom (𝒜.regZeroSetSliceInclusion h))
    (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
    (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp h) rfl
    (orientationSheaf k (𝒜.regLocus J) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) y
  refine ModuleCat.hom_ext (LinearMap.ext fun l ↦ ?_)
  have hB := Sheaf.stalkCompIso_ihom_stalkPullbackIso_inv_pullbackSheafComposeIso_inv_apply
    (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))
    (ofHom (𝒜.regZeroSetSliceInclusion h))
    ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp h)).hom.app
        (orientationSheaf k (𝒜.regLocus J) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
        (orientationSheaf k (𝒜.regLocus J) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))))
    y s l
  rw [Functor.map_comp (sheafCompose _ _), ObjectProperty.FullSubcategory.comp_hom] at hB
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, hB]
  have hP' := fun z ↦ ConcreteCategory.congr_hom hP z
  simp only [ConcreteCategory.comp_apply] at hP'
  erw [hP']
  erw [ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **The isomorphism of the twisted orientation sheaves over the regular zeros**, for `I ⊆ J`.
Write `W_IJ = regZeroSetSlice h ⊆ Z_J`, `w : W_IJ → Z_J` for the inclusion,
`ψ = regZeroSetSliceFootprint h : W_IJ → Z_I`, and `𝓕_I` for the sheaf
`o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I` of `regZeroSetOrientationEquivariantStructure`, the twist by
`k ⊗ o(E_I)` of `regZeroSetOrientationSheaf k I`. This is the isomorphism `w^* 𝓕_J ≅ ψ^* 𝓕_I`
of sheaves of `k`-modules on `W_IJ`. With `a = dim E_I` and `b = dim E_(J∖I)`, it is the
composite (`regZeroSetSliceOrientationIso_def`) of

* the twist moved past the pullback along `w` (`TopCat.Sheaf.pullbackSheafComposeIso`);
* the twist along the splitting `k ⊗ o(E_J) ≅ (k ⊗ o(E_(J∖I))) ⊗ (k ⊗ o(E_I))`, which is
  `Representation.orientationSplittingKoszul` (`Representation.orientationSplitting` followed
  by the exchange of the two factors with the Koszul sign `(-1)^(a b)`,
  `x ⊗ y ↦ (-1)^(a b) • y ⊗ x`), as the precomposition with its inverse
  `Representation.orientationSplittingKoszulIso`, whose source is the monoidal product, followed
  by the currying, which makes the twist by `k ⊗ o(E_J)` the twist by `k ⊗ o(E_I)` of the twist
  by `k ⊗ o(E_(J∖I))`; together they are `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoTensor`;
* inside the twist by `k ⊗ o(E_I)`, the slice comparison
  `regZeroSetSliceNormalOrientationIso`;
* the twist by `k ⊗ o(E_I)` moved back past the pullback along `ψ`.

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is
assumed. -/
def regZeroSetSliceOrientationIso {I J : Finset A} (h : I ⊆ J) :
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
        (𝒜.regZeroSetTwistedOrientationSheaf k J) ≅
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regZeroSetSliceFootprint h))).obj
        (𝒜.regZeroSetTwistedOrientationSheaf k I) :=
  (Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))
      (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).app _ ≪≫
    (Sheaf.sheafComposeIhomIsoOfIsoTensor
      (Representation.orientationSplittingKoszulIso ρ k h).symm).app _ ≪≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
      (𝒜.regZeroSetSliceNormalOrientationIso k h) ≪≫
    (Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
      (ofHom (𝒜.regZeroSetSliceFootprint h))).symm.app (𝒜.regZeroSetOrientationSheaf k I)

theorem regZeroSetSliceOrientationIso_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetSliceOrientationIso k h =
      (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))
          (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).app _ ≪≫
        (Sheaf.sheafComposeIhomIsoOfIsoTensor
          (Representation.orientationSplittingKoszulIso ρ k h).symm).app _ ≪≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
          (𝒜.regZeroSetSliceNormalOrientationIso k h) ≪≫
        (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (ofHom (𝒜.regZeroSetSliceFootprint h))).symm.app (𝒜.regZeroSetOrientationSheaf k I) :=
  (rfl)

/-- The forward map of `regZeroSetSliceOrientationIso`, as the composite of the forward maps of
the steps of `regZeroSetSliceOrientationIso_def`, with the step
`Sheaf.sheafComposeIhomIsoOfIsoTensor` written as the precomposition with
`Representation.orientationSplittingKoszulIso`, the inverse of the signed splitting
`Representation.orientationSplittingKoszul`, followed by the currying
`Sheaf.sheafComposeIhomTensorIso`. -/
theorem regZeroSetSliceOrientationIso_hom {I J : Finset A} (h : I ⊆ J) :
    (𝒜.regZeroSetSliceOrientationIso k h).hom =
      (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))
          (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).hom.app _ ≫
        (sheafCompose_map _
          (MonoidalClosed.pre (Representation.orientationSplittingKoszulIso ρ k h).hom)).app _ ≫
        (Sheaf.sheafComposeIhomTensorIso
          (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))
          (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).hom.app _ ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).map
          (𝒜.regZeroSetSliceNormalOrientationIso k h).hom ≫
        (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (ofHom (𝒜.regZeroSetSliceFootprint h))).inv.app (𝒜.regZeroSetOrientationSheaf k I) := by
  rw [regZeroSetSliceOrientationIso_def]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Sheaf.sheafComposeIhomIsoOfIsoTensor_hom, Iso.symm_inv, NatTrans.comp_app, Category.assoc]

/-- **The stalks of the isomorphism of twisted orientation sheaves over the interior of the
slice.** For `I ⊆ J`, let `y` be a point of `W_IJ = regZeroSetSlice h` whose image under the
inclusion `r : W_IJ → C` lies in the manifold interior of the slice `C = regLocusSlice h`, for its
charts as the slice of the normal coordinate `s_(J∖I)` (`isNormalCoordinate_regLocusSlice`).

Read a germ `s` at `y` of `w^* Hom(k ⊗ o(E_J), 𝓕_J)` as a linear map `f` from `k ⊗ o(E_J)` to
the stalk of `𝓕_J` at `w y`, through the inverse of `TopCat.Sheaf.stalkPullbackIso` along
`w : W_IJ → Z_J` and `TopCat.Presheaf.stalkCompIso`. Read the image of `s` under the stalk map at
`y` of `regZeroSetSliceOrientationIso` in the same way along `ψ = regZeroSetSliceFootprint h`, as
a linear map from `k ⊗ o(E_I)` to the stalk of `𝓕_I` at `ψ y`, and follow it by the inverse of
`stalkPullbackIso` along `Z_I → X_I^reg`. Write `e` for the signed splitting
`Representation.orientationSplittingKoszul : k ⊗ o(E_J) ≃ (k ⊗ o(E_(J∖I))) ⊗ (k ⊗ o(E_I))` of
the definition.

Then the value of that linear map at `l ∈ k ⊗ o(E_I)` is the image, under the stalk map of
`regZeroSetSliceNormalOrientationIso` as
`stalkPullbackIso_inv_stalkFunctor_map_regZeroSetSliceNormalOrientationIso_hom` reads it, of the
linear map `m ↦ f (e⁻¹ (m ⊗ l))` on `k ⊗ o(E_(J∖I))`, with values moved to the stalk of the
orientation sheaf of `X_J^reg` at `r y` as there. In words: the precomposition with `e⁻¹`, the
currying `CategoryTheory.Sheaf.sheafComposeIhomTensorIso` (on stalks, together with the
precomposition,
`TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafComposeIhomTensorIso_hom_apply_pre`) and,
inside the twist by `k ⊗ o(E_I)`, the slice comparison. The two moves of a twist past a pullback
disappear on stalks, by
`TopCat.Sheaf.stalkFunctor_map_pullbackSheafComposeIso_hom_app_hom_comp_stalkCompIso_hom`
and `TopCat.Sheaf.stalkCompIso_ihom_stalkPullbackIso_inv_pullbackSheafComposeIso_inv_apply`.

Points of `C` on its boundary are left out. -/
theorem stalkPullbackIso_inv_stalkFunctor_map_regZeroSetSliceOrientationIso_hom_apply
    {I J : Finset A} (h : I ⊆ J) (y : 𝒜.regZeroSetSlice h)
    (hy : letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      𝒜.regZeroSetSliceInclusion h y ∈
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).interior (𝒜.regLocusSlice h))
    (s : ↑(Presheaf.stalk (X := TopCat.of (𝒜.regZeroSetSlice h))
      ((Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
        (𝒜.regZeroSetTwistedOrientationSheaf k J)).obj y))
    (l : k ⊗[ℤ] orientationModule ((α : I) → E α)) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    (Sheaf.stalkPullbackIso (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
        (ofHom (𝒜.regZeroSetSliceFootprint h) y)).inv
      (((Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (ofHom (𝒜.regZeroSetSliceFootprint h) y)
          (𝒜.regZeroSetOrientationSheaf k I).presheaf).hom
        ((Sheaf.stalkPullbackIso (ModuleCat.{w} k) (ofHom (𝒜.regZeroSetSliceFootprint h))
          (𝒜.regZeroSetTwistedOrientationSheaf k I) y).inv
          ((Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (𝒜.regZeroSetSlice h)) y).map
            (𝒜.regZeroSetSliceOrientationIso k h).hom.hom s))).hom l) =
      eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
          (𝒜.coe_regZeroSetSliceFootprint_apply h y).symm)
      ((Sheaf.stalkPullbackIso (ModuleCat.{w} k) (ofHom (𝒜.regLocusSliceFootprint h))
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
        (𝒜.regZeroSetSliceInclusion h y)).inv
        ((Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (𝒜.regLocusSlice h))
            (𝒜.regZeroSetSliceInclusion h y)).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusSliceFootprint h)
            (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)).inv.hom
          (Module.Invertible.linearMapEquivOfEquivTensor
            ((𝒜.isNormalCoordinate_regLocusSlice h).orientationSheafStalkEquiv k
              (𝒜.regZeroSetSliceInclusion h y)
              (((𝒜.isNormalCoordinate_regLocusSlice h).mem_interior_iff _).1 hy) hy)
            (((Presheaf.stalkCompIso
                (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))
                (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) y)
                (𝒜.regZeroSetOrientationSheaf k J).presheaf).hom
                ((Sheaf.stalkPullbackIso (ModuleCat.{w} k)
                  (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))
                  (𝒜.regZeroSetTwistedOrientationSheaf k J) y).inv s) ≫
              (Sheaf.stalkPullbackIso (ModuleCat.{w} k)
                (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet J)))
                (orientationSheaf k (𝒜.regLocus J)
                  (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))
                (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) y)).inv ≫
              eqToHom (congrArg (orientationSheaf k (𝒜.regLocus J)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))).presheaf.stalk
                (𝒜.coe_regZeroSetSliceInclusion_apply h y).symm)).hom ∘ₗ
              (Representation.orientationSplittingKoszul ρ k h).toLinearEquiv.symm.toLinearMap ∘ₗ
              (TensorProduct.mk k _ _).flip l)))) := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  rw [regZeroSetSliceOrientationIso_hom]
  -- `erw` here and below: the sheaves of the steps agree with those of the lemmas only up to
  -- unfolding `Functor.comp_obj`, `sheafCompose_obj_obj` and `regZeroSetOrientationSheaf`
  erw [Sheaf.stalkFunctor_map_comp_hom_apply, Sheaf.stalkFunctor_map_comp_hom_apply,
    Sheaf.stalkFunctor_map_comp_hom_apply, Sheaf.stalkFunctor_map_comp_hom_apply]
  -- the last step, the twist by `k ⊗ o(E_I)` moved back past the pullback along `ψ`, drops out
  erw [Sheaf.stalkCompIso_ihom_stalkPullbackIso_inv_pullbackSheafComposeIso_inv_apply]
  -- inside the twist by `k ⊗ o(E_I)`, the slice comparison, read by its stalk lemma
  erw [stalkPullbackIso_inv_stalkFunctor_map_regZeroSetSliceNormalOrientationIso_hom 𝒜 k h y hy]
  refine congrArg _ (congrArg _ (congrArg _ (congrArg _ ?_)))
  refine LinearMap.ext fun m ↦ ?_
  simp only [LinearMap.comp_apply]
  refine congrArg (ConcreteCategory.hom ((Sheaf.stalkPullbackIso (ModuleCat.{w} k)
    (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet J)))
    (orientationSheaf k (𝒜.regLocus J) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))
    (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) y)).inv ≫
      eqToHom (congrArg (orientationSheaf k (𝒜.regLocus J)
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))).presheaf.stalk
        (𝒜.coe_regZeroSetSliceInclusion_apply h y).symm))) ?_
  -- the precomposition with `e⁻¹`, then the currying, read on stalks
  refine (congrArg (Sheaf.stalkPullbackIso (ModuleCat.{w} k)
    (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))
    (𝒜.regZeroSetOrientationSheaf k J) y).inv.hom
    (Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafComposeIhomTensorIso_hom_apply_pre
      (X := TopCat.of (𝒜.regZeroSetSlice h)) y
      (Representation.orientationSplittingKoszulIso ρ k h).hom _ _ m l)).trans ?_
  -- the first step, the twist by `k ⊗ o(E_J)` moved past the pullback along `w`, drops out
  have hP := fun z ↦ ConcreteCategory.congr_hom
    (Sheaf.stalkFunctor_map_pullbackSheafComposeIso_hom_app_hom_comp_stalkCompIso_hom
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))
      (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))
      (𝒜.regZeroSetOrientationSheaf k J) y) z
  simp only [ConcreteCategory.comp_apply] at hP
  refine (ModuleCat.ihom_map_hom_apply _ _ _).symm.trans ?_
  erw [hP]
  simp only [LinearMap.flip_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
    Representation.orientationSplittingKoszulIso_hom_hom]
  -- the two sides differ only in how the linear map of a morphism of `ModuleCat` is written,
  -- `ModuleCat.Hom.hom` on the left and its field `hom'` on the right
  rfl

end TauCeti.ImplicitAtlasWithBoundary
