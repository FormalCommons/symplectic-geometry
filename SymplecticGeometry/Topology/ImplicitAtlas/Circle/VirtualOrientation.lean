/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.RegZeroSet.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.VirtualOrientation
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphFamily
import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback
import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationSheaf
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Generator
import SymplecticGeometry.Topology.Sheaves.Pullback.GermFamily
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# The circle acting on the virtual orientation sheaf

Let `𝒮 : CircleEquivariantAtlas 𝒜` be an `S¹`-equivariant structure on an implicit atlas with
boundary `𝒜` on `X`, and `z : Circle`. The action of `z` is a map of thickenings
`toThickeningMap z` of `𝒜` to itself over the homeomorphism `z • · : X → X`, whose maps of
thickenings are homeomorphisms
(`SymplecticGeometry.Topology.ImplicitAtlas.Circle.RegZeroSet.Basic`). So it is a map of the
atlas `𝒜` to itself over `z • ·`, with the identity of the index sets and of the groups:
`TauCeti.ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData` of `toThickeningMap z`
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.VirtualOrientation`), whose maps of the
regular zero sets and of their slices are the actions of `z` on them.

For a locally orientable `𝒜`, the isomorphism
`VirtualOrientationPullbackData.virtualOrientationSheafIso` of this map then identifies the
pullback of the virtual orientation sheaf `𝔬_X` along `z • ·` with `𝔬_X`. The identity and
composition laws of these isomorphisms
(`VirtualOrientationPullbackData.ofIsLocalHomeomorph_virtualOrientationSheafIso_id` and `_comp`)
make them an action of the circle on `𝔬_X` over its action on `X`.

An element `z` that fixes a point `p` then acts on the stalk of `𝔬_X` at `p`: through Tau Ceti's
`TopCat.Sheaf.stalkPullbackIso`, the stalk of the pullback of `𝔬_X` along `z • ·` at `p` is the
stalk of `𝔬_X` at `z • p = p`, and the isomorphism of `z` maps it to the stalk at `p`. The laws of
the action on `𝔬_X` make this a group hom from the stabilizer of `p` to the automorphisms of the
stalk; the circle is commutative, so the order of the factors does not matter.

## Main definitions and results

* `SymplecticGeometry.CircleEquivariantAtlas.orientationSheafAction`: the pullback of `𝔬_X`
  along `z • ·` is isomorphic to `𝔬_X`, by an isomorphism that the chart isomorphisms of `𝒜`
  determine
  (`pullback_mapIso_orientationSheafAction_trans_virtualOrientationSheafChartIso`).
* `SymplecticGeometry.CircleEquivariantAtlas.orientationSheafAction_one`,
  `SymplecticGeometry.CircleEquivariantAtlas.orientationSheafAction_mul`: these isomorphisms are
  an action, at `1` and at `z * w`.
* `CircleEquivariantAtlas.eventually_germ_regZeroSetTwistedOrientationIso_toThickeningMap_eq`:
  the germ at a point of `Z_I` of the image of a section of `o_(X_I^reg) ⊗ o_(E_I)^∨` under the
  comparison `regZeroSetTwistedOrientationIso` of `toThickeningMap z` does not change for `z`
  near `z₀`, and its case for the orientation sheaf of the regular locus and the comparison
  `regLocusOrientationIso` of `toThickeningMap z`,
  `eventually_germ_regLocusOrientationIso_toThickeningMap_eq`. On the regular locus the
  action of `z` is the homeomorphism `regLocusCircleAct I z`, jointly continuous in `z`, so the
  family lemma
  `eventually_unit_comp_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_germ_eq`
  applies; the restriction to `Z_I` and the twist keep this property, by
  `TauCeti.ImplicitAtlasWithBoundary.eventually_germ_regZeroSetOrientationPullbackIsoOfIso_eq`
  and
  `TauCeti.ImplicitAtlasWithBoundary.eventually_regZeroSetTwistedOrientationPullbackIso_germ_eq`.
* `SymplecticGeometry.CircleEquivariantAtlas.orientationStalkAction`: the automorphism of the stalk
  of `𝔬_X` at `p` by which an element that fixes `p` acts, with its laws
  `orientationStalkAction_one` and `orientationStalkAction_mul`, and its value on germs
  `germ_orientationStalkAction_hom`.
* `SymplecticGeometry.CircleEquivariantAtlas.orientationStalkActionHom`: the action of the
  stabilizer of `p` on the stalk at `p`, as a group hom to its automorphisms.
* `SymplecticGeometry.CircleEquivariantAtlas.eventually_germ_orientationSheafAction_eq`: the germ
  at `p` of the image of a section of `𝔬_X` under `orientationSheafAction` at `z`, the right side
  of `germ_orientationStalkAction_hom`, does not change for `z` near `z₀`. Read at a point `x` of
  a regular zero set `Z_I` over `p`, through `TopCat.Sheaf.stalkPullbackIso` and the chart
  isomorphism at `I`, the action of `z` is the twisted comparison of `toThickeningMap z`
  (`stalkFunctor_map_virtualOrientationSheafChartIso_germ_orientationSheafAction`, from
  `pullback_mapIso_orientationSheafAction_trans_virtualOrientationSheafChartIso` and
  `TopCat.Sheaf.germ_pullbackCompIsoOfComm_inv_app_comp_pullback_map_of_germ_eq`), whose germs
  are locally constant in `z` by the result above. For a section over all of `X`, the circle
  being connected, this germ is the same for all `z`
  (`germ_orientationSheafAction_app_top_eq`).
* `SymplecticGeometry.CircleEquivariantAtlas.IsLocallyCircleOrientable`: the atlas is locally
  orientable and the stabilizer of each point acts trivially on the stalk of `𝔬_X` there, with
  `isLocallyCircleOrientable_iff`. By the result above, a global section of `𝔬_X` whose germs
  span the stalks makes the atlas locally circle-orientable
  (`isLocallyCircleOrientable_of_section`). When `k` is a domain, nonzero germs are enough
  (`isLocallyCircleOrientable_of_germ_ne_zero`): `𝔬_X` is locally constant with value `k`
  (`IsLocallyOrientable.virtualOrientationSheaf_isLocallyConstant`),
  and Tau Ceti's `LinearMap.eq_id_of_apply_eq_self` says that an endomorphism of a module
  isomorphic to `k` fixing a nonzero element is the identity.

The file follows `SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationUnion`, which
does the same for the maps of thickenings of the summands of a union of atlases.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 4.1.3 (the virtual orientation sheaf and
  its isomorphisms with `o_(X_I^reg) ⊗ o_(E_I)^∨` on the charts) and Definition 8.3.1 (the
  action of the circle on the virtual orientation sheaf, local circle-orientability, and the
  remark after it on global sections).
-/

public section

noncomputable section

open CategoryTheory TopCat TauCeti TauCeti.ImplicitAtlasWithBoundary

universe w

namespace SymplecticGeometry.CircleEquivariantAtlas

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜) (k : Type w) [CommRing k]
/-- **The circle on the virtual orientation sheaf.** For a locally orientable atlas with boundary
`𝒜` with an action `𝒮` of the circle and `z : Circle`, the pullback of the virtual orientation
sheaf `𝔬_X` of `𝒜` along the homeomorphism `z • ·` of `X` is isomorphic to `𝔬_X`: the
isomorphism `VirtualOrientationPullbackData.virtualOrientationSheafIso` of the map of atlases
`ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData` of `toThickeningMap z`. These
isomorphisms are an action of the circle on `𝔬_X` over its action on `X`
(`orientationSheafAction_one`, `orientationSheafAction_mul`).

Milestone: *Circle-equivariant implicit atlas* (`JD0AN`, `C5AZ4@1`), the lift of the action to
the virtual orientation sheaf. -/
def orientationSheafAction (h : 𝒜.IsLocallyOrientable) (z : Circle) :
    (Sheaf.pullback _ (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap)).obj
        (𝒜.virtualOrientationSheaf k) ≅
      𝒜.virtualOrientationSheaf k :=
  ((𝒮.toThickeningMap z).virtualOrientationPullbackData k
      (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z)).virtualOrientationSheafIso h h

theorem orientationSheafAction_def (h : 𝒜.IsLocallyOrientable) (z : Circle) :
    𝒮.orientationSheafAction k h z =
      ((𝒮.toThickeningMap z).virtualOrientationPullbackData k
        (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z)).virtualOrientationSheafIso h h :=
  (rfl)

open VirtualOrientationPullbackData in
/-- **The circle on the virtual orientation sheaf, on the charts.** The pullback of
`orientationSheafAction` at `z` along the map `ψ_I : Z_I → X`, followed by the chart
isomorphism `virtualOrientationSheafChartIso` of `𝒜` at `I`, is the identification of the two
pullbacks of `𝔬_X` along the square `ofHom_regZeroSetMap_comp_regZeroSetToBase` of
`toThickeningMap z`, then the pullback along its map `regZeroSetMap I`, the action of `z` on
`Z_I`, of the chart isomorphism at `I`, then its comparison `regZeroSetTwistedOrientationIso`.
By `existsUnique_virtualOrientationSheafIso`, no other isomorphism has this property. -/
theorem pullback_mapIso_orientationSheafAction_trans_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) (z : Circle) (I : Finset A) :
    (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).mapIso (𝒮.orientationSheafAction k h z) ≪≫
      𝒜.virtualOrientationSheafChartIso k h I =
    (Sheaf.pullbackCompIsoOfComm _
        ((𝒮.toThickeningMap z).ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
        (𝒜.virtualOrientationSheaf k) ≪≫
      (Sheaf.pullback _ (ofHom ((𝒮.toThickeningMap z).regZeroSetMap I))).mapIso
        (𝒜.virtualOrientationSheafChartIso k h I) ≪≫
      (𝒮.toThickeningMap z).regZeroSetTwistedOrientationIso k
        (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I) := by
  rw [orientationSheafAction_def,
    pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso,
    ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData_chartIso]

/-- **The action of the circle on the virtual orientation sheaf at `1`.** The isomorphism
`orientationSheafAction` at `1` is the identification of the pullbacks of `𝔬_X` along
`(1 : Circle) • ·` and along the identity of `X`, followed by the isomorphism `(𝟙 X)^* 𝔬_X ≅ 𝔬_X`
of `TopCat.Sheaf.pullbackIdIso`. -/
theorem orientationSheafAction_one (h : 𝒜.IsLocallyOrientable) :
    𝒮.orientationSheafAction k h 1 =
      eqToIso (by congr 2; ext x; simp) ≪≫
        (Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k) := by
  rw [orientationSheafAction_def]
  -- `ThickeningMap.virtualOrientationPullbackData` is an application of `ofIsLocalHomeomorph`,
  -- whose identity law closes the goal
  exact VirtualOrientationPullbackData.ofIsLocalHomeomorph_virtualOrientationSheafIso_id
    (eg := by ext x; simp) (eφ := fun I ↦ by ext x; simp)
    (eψ := fun I ↦ by ext x; simp) ..

/-- **The action of the circle on the virtual orientation sheaf at `z * w`.** Since
`(z * w) • x = z • w • x`, the isomorphism `orientationSheafAction` at `z * w` is the
identification of the pullback of `𝔬_X` along `(z * w) • ·` with the pullback along `w • ·` of
its pullback along `z • ·` (`TopCat.Sheaf.pullbackCompIsoOfEq`), followed by the pullback along
`w • ·` of `orientationSheafAction` at `z`, and then by `orientationSheafAction` at `w`. -/
theorem orientationSheafAction_mul (h : 𝒜.IsLocallyOrientable) (z w : Circle) :
    𝒮.orientationSheafAction k h (z * w) =
      (Sheaf.pullbackCompIsoOfEq _ (by ext x; simp [mul_smul])).symm.app
          (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (Homeomorph.smul w : X ≃ₜ X).toContinuousMap)).mapIso
          (𝒮.orientationSheafAction k h z) ≪≫
        𝒮.orientationSheafAction k h w := by
  simp only [orientationSheafAction_def]
  -- `ThickeningMap.virtualOrientationPullbackData` is an application of `ofIsLocalHomeomorph`,
  -- whose composition law closes the goal
  exact VirtualOrientationPullbackData.ofIsLocalHomeomorph_virtualOrientationSheafIso_comp
    (eφ := fun I ↦ by ext x; simp) (eψ := fun I ↦ by ext x; simp) ..

open scoped Topology in
/-- **The germs of the comparisons of the action on the regular locus are locally constant in
`z`.** Let `V` be an open set of the regular locus `X_I^reg`, `r` a section over `V` of its
orientation sheaf, `x` a point of `X_I^reg` and `z₀ : Circle` with `z₀ • x ∈ V`. Then for `z` near
`z₀` we have `z • x ∈ V`, and the germ at `x` of the image of `r` under the unit of the adjunction
between pullback and pushforward along the action `regLocusMap I` of `z` on `X_I^reg`, followed by
the comparison `regLocusOrientationIso` of `toThickeningMap z`, is the one at `z₀`. -/
theorem eventually_germ_regLocusOrientationIso_toThickeningMap_eq (I : Finset A)
    (V : TopologicalSpace.Opens (𝒜.regLocus I)) (x : 𝒜.regLocus I) (z₀ : Circle)
    (hx : (𝒮.toThickeningMap z₀).regLocusMap I x ∈ V)
    (r : letI := 𝒜.regLocusChartedSpace I
      ToType ((orientationSheaf k (𝒜.regLocus I)
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).obj.obj (Opposite.op V))) :
    letI := 𝒜.regLocusChartedSpace I
    ∀ᶠ z in 𝓝 z₀, ∃ hxz : (𝒮.toThickeningMap z).regLocusMap I x ∈ V,
      (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.germ _ x
          (TopologicalSpace.Opens.mem_map.2 hxz)
          (((𝒮.toThickeningMap z).regLocusOrientationIso k
              (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I)).hom.hom.app _
            ((Sheaf.pullbackPushforwardUnit (ofHom ((𝒮.toThickeningMap z).regLocusMap I))
              (orientationSheaf k (𝒜.regLocus I)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))).app (Opposite.op V) r)) =
        (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.germ _ x
          (TopologicalSpace.Opens.mem_map.2 hx)
          (((𝒮.toThickeningMap z₀).regLocusOrientationIso k
              (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z₀ I)).hom.hom.app _
            ((Sheaf.pullbackPushforwardUnit (ofHom ((𝒮.toThickeningMap z₀).regLocusMap I))
              (orientationSheaf k (𝒜.regLocus I)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))).app (Opposite.op V) r)) := by
  simp only [ImplicitAtlas.Core.ThickeningMap.regLocusOrientationIso_def]
  have h := 𝒜.regLocusDim_eq_regLocusDim 𝒜 I
  let := 𝒜.regLocusChartedSpace I
  -- replace the maps `regLocusMap I` by the homeomorphisms `regLocusCircleAct I z` they are equal
  -- to, so that the family lemma for homeomorphisms applies
  suffices key : ∀ (φ : Circle → C(𝒜.regLocus I, 𝒜.regLocus I))
      (_ : φ = fun z ↦ (𝒮.regLocusCircleAct I z).toContinuousMap)
      (hφ : ∀ z, IsLocalHomeomorph (φ z)) (hx : φ z₀ x ∈ V),
      ∀ᶠ z in 𝓝 z₀, ∃ hxz : φ z x ∈ V,
        (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.germ _ x
            (TopologicalSpace.Opens.mem_map.2 hxz)
            ((𝒜.regLocusOrientationPullbackIso 𝒜 k h (hφ z)).hom.hom.app _
              ((Sheaf.pullbackPushforwardUnit (ofHom (φ z)) (orientationSheaf k (𝒜.regLocus I)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))).app (Opposite.op V) r)) =
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.germ _ x
            (TopologicalSpace.Opens.mem_map.2 hx)
            ((𝒜.regLocusOrientationPullbackIso 𝒜 k h (hφ z₀)).hom.hom.app _
              ((Sheaf.pullbackPushforwardUnit (ofHom (φ z₀)) (orientationSheaf k (𝒜.regLocus I)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))).app (Opposite.op V) r)) from
    key _ (funext fun z ↦ 𝒮.regLocusMap_toThickeningMap I z) _ hx
  rintro φ rfl hφ hx
  filter_upwards [eventually_unit_comp_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_germ_eq
    k h (𝒮.regLocusCircleAct I) (𝒮.continuous_regLocusCircleAct I) V x z₀ hx] with z hz
  obtain ⟨hxz, hz⟩ := hz
  refine ⟨hxz, ?_⟩
  simpa only [regLocusOrientationPullbackIso_def, ConcreteCategory.comp_apply, Functor.op_obj]
    using ConcreteCategory.congr_hom hz r

open scoped Topology in
/-- **The germs of the twisted comparisons of the action are locally constant in `z`.** Let `V`
be an open set of the regular zero set `Z_I`, `s` a section over `V` of the sheaf
`o_(X_I^reg) ⊗ o_(E_I)^∨`, `x` a point of `Z_I` and `z₀ : Circle` with `z₀ • x ∈ V`. Then for `z`
near `z₀` we have `z • x ∈ V`, and the germ at `x` of the image of `s` under the unit of the
adjunction between pullback and pushforward along the action `regZeroSetMap I` of `z` on `Z_I`,
followed by the comparison `regZeroSetTwistedOrientationIso` of `toThickeningMap z`, is the one at
`z₀`. -/
theorem eventually_germ_regZeroSetTwistedOrientationIso_toThickeningMap_eq (I : Finset A)
    (V : TopologicalSpace.Opens (𝒜.regZeroSet I)) (x : 𝒜.regZeroSet I) (z₀ : Circle)
    (hx : (𝒮.toThickeningMap z₀).regZeroSetMap I x ∈ V)
    (s : ToType ((𝒜.regZeroSetTwistedOrientationSheaf k I).obj.obj (Opposite.op V))) :
    ∀ᶠ z in 𝓝 z₀, ∃ hxz : (𝒮.toThickeningMap z).regZeroSetMap I x ∈ V,
      (𝒜.regZeroSetTwistedOrientationSheaf k I).presheaf.germ _ x
          (TopologicalSpace.Opens.mem_map.2 hxz)
          (((𝒮.toThickeningMap z).regZeroSetTwistedOrientationIso k
              (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I)).hom.hom.app _
            ((Sheaf.pullbackPushforwardUnit (ofHom ((𝒮.toThickeningMap z).regZeroSetMap I))
              (𝒜.regZeroSetTwistedOrientationSheaf k I)).app (Opposite.op V) s)) =
        (𝒜.regZeroSetTwistedOrientationSheaf k I).presheaf.germ _ x
          (TopologicalSpace.Opens.mem_map.2 hx)
          (((𝒮.toThickeningMap z₀).regZeroSetTwistedOrientationIso k
              (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z₀ I)).hom.hom.app _
            ((Sheaf.pullbackPushforwardUnit (ofHom ((𝒮.toThickeningMap z₀).regZeroSetMap I))
              (𝒜.regZeroSetTwistedOrientationSheaf k I)).app (Opposite.op V) s)) := by
  simp only [ImplicitAtlas.Core.ThickeningMap.regZeroSetTwistedOrientationIso_def]
  refine eventually_regZeroSetTwistedOrientationPullbackIso_germ_eq 𝒜 𝒜 k _
    (fun z ↦ (𝒮.toThickeningMap z).ofHom_subtypeVal_comp_regLocusMap I) _ V x z₀ hx s
    (fun l ↦ ?_)
  simp only [regZeroSetOrientationPullbackIso_def, ← regZeroSetOrientationPullbackIsoOfIso_def]
  refine eventually_germ_regZeroSetOrientationPullbackIsoOfIso_eq 𝒜 𝒜 k _ _
    (fun V' x' z₀' hx' r ↦ ?_) V x z₀ hx _
  simpa only [ImplicitAtlas.Core.ThickeningMap.regLocusOrientationIso_def] using
    𝒮.eventually_germ_regLocusOrientationIso_toThickeningMap_eq k I V' x' z₀' hx' r

/-- **An element of the circle on the stalk at a point that it fixes.** For `z : Circle` with
`z • p = p`, the automorphism of the stalk of `𝔬_X` at `p` by which `z` acts: the stalk at `p` is
that at `z • p`, which Tau Ceti's `TopCat.Sheaf.stalkPullbackIso` identifies with the stalk at `p`
of the pullback of `𝔬_X` along `z • ·`, and `orientationSheafAction` at `z` maps this to the
stalk of `𝔬_X` at `p`. -/
def orientationStalkAction (h : 𝒜.IsLocallyOrientable) {z : Circle} {p : X} (hz : z • p = p) :
    (𝒜.virtualOrientationSheaf k).presheaf.stalk p ≅
      (𝒜.virtualOrientationSheaf k).presheaf.stalk p :=
  eqToIso (congrArg (𝒜.virtualOrientationSheaf k).presheaf.stalk
      (a₂ := ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap p) (by simp [hz])) ≪≫
    Sheaf.stalkPullbackIso (ModuleCat.{w} k) (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap)
      (𝒜.virtualOrientationSheaf k) p ≪≫
    (Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of X) p).mapIso
      ((sheafToPresheaf _ _).mapIso (𝒮.orientationSheafAction k h z))

theorem orientationStalkAction_def (h : 𝒜.IsLocallyOrientable) {z : Circle} {p : X}
    (hz : z • p = p) :
    𝒮.orientationStalkAction k h hz =
      eqToIso (congrArg (𝒜.virtualOrientationSheaf k).presheaf.stalk
          (a₂ := ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap p) (by simp [hz])) ≪≫
        Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap) (𝒜.virtualOrientationSheaf k) p ≪≫
        (Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of X) p).mapIso
          ((sheafToPresheaf _ _).mapIso (𝒮.orientationSheafAction k h z)) :=
  (rfl)

/-- The automorphism `orientationStalkAction` of the stalk of `𝔬_X` at `p`, as a morphism: the
identification of the stalks at `p` and at `z • p`, then `TopCat.Sheaf.stalkPullbackIso`, then the
map on stalks at `p` of `orientationSheafAction` at `z`. -/
theorem orientationStalkAction_hom (h : 𝒜.IsLocallyOrientable) {z : Circle} {p : X}
    (hz : z • p = p) :
    (𝒮.orientationStalkAction k h hz).hom =
      eqToHom (congrArg (𝒜.virtualOrientationSheaf k).presheaf.stalk
          (a₂ := ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap p) (by simp [hz])) ≫
        (Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap) (𝒜.virtualOrientationSheaf k)
            p).hom ≫
        (Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of X) p).map
          (𝒮.orientationSheafAction k h z).hom.hom :=
  (rfl)

/-- **The action on germs.** For `z : Circle` with `z • p = p` and an open set `V` of `X` that
contains `p`, the automorphism `orientationStalkAction` maps the germ at `p` of a section of `𝔬_X`
over `V` to the germ at `p` of its image over `(z • ·)⁻¹ V` under the unit of the adjunction
between pullback and pushforward along `z • ·`, followed by `orientationSheafAction` at `z`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem germ_orientationStalkAction_hom (h : 𝒜.IsLocallyOrientable) {z : Circle} {p : X}
    (hz : z • p = p) (V : TopologicalSpace.Opens X) (hp : p ∈ V) :
    (𝒜.virtualOrientationSheaf k).presheaf.germ V p hp ≫ (𝒮.orientationStalkAction k h hz).hom =
      (Sheaf.pullbackPushforwardUnit (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap)
          (𝒜.virtualOrientationSheaf k)).app (Opposite.op V) ≫
        (𝒮.orientationSheafAction k h z).hom.hom.app
          (Opposite.op ((TopologicalSpace.Opens.map
            (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap)).obj V)) ≫
        (𝒜.virtualOrientationSheaf k).presheaf.germ _ p
          (TopologicalSpace.Opens.mem_map.2 (by simpa [hz] using hp)) := by
  rw [orientationStalkAction_hom, Presheaf.germ_comp_eqToHom_stalk_assoc _ (by simp [hz]),
    Sheaf.germ_stalkPullbackIso_hom_assoc, Presheaf.stalkFunctor_map_germ]

/-- The neutral element of the circle acts by the identity on every stalk of `𝔬_X`. -/
@[simp]
theorem orientationStalkAction_one (h : 𝒜.IsLocallyOrientable) {p : X}
    (h1 : (1 : Circle) • p = p) : 𝒮.orientationStalkAction k h h1 = Iso.refl _ := by
  ext1
  rw [orientationStalkAction_hom, orientationSheafAction_one]
  simp only [Iso.trans_hom, eqToIso.hom, Iso.app_hom, ObjectProperty.FullSubcategory.comp_hom,
    Iso.refl_hom]
  exact Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app_of_eq
    (f := ofHom (Homeomorph.smul (1 : Circle) : X ≃ₜ X).toContinuousMap) (by ext x; simp) _ _

/-- The action on the stalk of `𝔬_X` at `p` of a product `z * w` of two elements that fix `p` is
that of `z` followed by that of `w`. -/
theorem orientationStalkAction_mul (h : 𝒜.IsLocallyOrientable) {z w : Circle} {p : X}
    (hz : z • p = p) (hw : w • p = p) (hzw : (z * w) • p = p) :
    𝒮.orientationStalkAction k h hzw =
      𝒮.orientationStalkAction k h hz ≪≫ 𝒮.orientationStalkAction k h hw := by
  -- the action of `z` read at any point `q` equal to `p`
  have key : ∀ (q : X) (hq : q = p)
      (e : (𝒜.virtualOrientationSheaf k).presheaf.stalk p =
        (𝒜.virtualOrientationSheaf k).presheaf.stalk
          (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap q)),
      eqToHom e ≫ (Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap) (𝒜.virtualOrientationSheaf k)
            q).hom ≫
        (Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of X) q).map
          (𝒮.orientationSheafAction k h z).hom.hom =
      (𝒮.orientationStalkAction k h hz).hom ≫
        eqToHom (congrArg (𝒜.virtualOrientationSheaf k).presheaf.stalk hq.symm) := by
    rintro q rfl e
    rw [orientationStalkAction_hom, eqToHom_refl, Category.comp_id]
  ext1
  rw [Iso.trans_hom, 𝒮.orientationStalkAction_hom k h hzw, orientationSheafAction_mul]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  rw [Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc,
    ← Sheaf.stalkPullbackIso_hom_naturality_assoc, eqToHom_trans_assoc,
    reassoc_of% (key _ (by simpa using hw)), 𝒮.orientationStalkAction_hom k h hw]

/-- **The stabilizer of a point on the stalk of the virtual orientation sheaf.** For a locally
orientable `𝒜` and `p : X`, the group hom from the stabilizer of `p` in the circle to the
automorphisms of the stalk of `𝔬_X` at `p` that sends `z` to `orientationStalkAction` at `z`.

Milestone: *Circle-equivariant implicit atlas* (`JD0AN`, `C5AZ4@1`), the action of the
stabilizers on the stalks of the virtual orientation sheaf. -/
def orientationStalkActionHom (h : 𝒜.IsLocallyOrientable) (p : X) :
    MulAction.stabilizer Circle p →* Aut ((𝒜.virtualOrientationSheaf k).presheaf.stalk p) where
  toFun z := .of (𝒮.orientationStalkAction k h (MulAction.mem_stabilizer_iff.1 z.prop))
  map_one' := by
    ext1
    exact 𝒮.orientationStalkAction_one k h (one_smul Circle p)
  map_mul' z w := by
    have e : ((z * w : MulAction.stabilizer Circle p) : Circle) = w * z := by
      rw [Subgroup.coe_mul, mul_comm]
    have hzw := MulAction.mem_stabilizer_iff.1 (z * w).prop
    ext1
    rw [Aut.mul_asIso, ← 𝒮.orientationStalkAction_mul k h (MulAction.mem_stabilizer_iff.1 w.prop)
      (MulAction.mem_stabilizer_iff.1 z.prop) (e ▸ hzw)]
    -- the two elements are equal, so they act alike
    have key : ∀ (u v : Circle) (_ : u = v) (hu : u • p = p) (hv : v • p = p),
        𝒮.orientationStalkAction k h hu = 𝒮.orientationStalkAction k h hv := by
      rintro u v rfl hu _
      rfl
    exact key _ _ e hzw _

@[simp]
theorem orientationStalkActionHom_apply_asIso (h : 𝒜.IsLocallyOrientable) (p : X)
    (z : MulAction.stabilizer Circle p) :
    (𝒮.orientationStalkActionHom k h p z).asIso =
      𝒮.orientationStalkAction k h (MulAction.mem_stabilizer_iff.1 z.prop) :=
  (rfl)

open TopologicalSpace in
/-- **The action on the germs of `𝔬_X`, read on a chart.** For a locally orientable `𝒜`, an
open set `V` of `X`, a section `s` of `𝔬_X` over `V`, `z : Circle`, `I` and a point `x` of
`Z_I` whose image under the action of `z` on `Z_I` lies over `V`, map the germ at
`ψ_I x` of the image of `s` under the unit of the adjunction between pullback and pushforward
along `z • ·`, followed by `orientationSheafAction` at `z`, to the stalk at `x` of the twisted
orientation sheaf of `Z_I`, through `TopCat.Sheaf.stalkPullbackIso` and the chart isomorphism
at `I`. The result is the germ at `x` of the image, under the comparison
`regZeroSetTwistedOrientationIso` of `toThickeningMap z`, of the pullback along the action of
`z` on `Z_I` of the section of the twisted sheaf that the chart gives for `s`. -/
theorem stalkFunctor_map_virtualOrientationSheafChartIso_germ_orientationSheafAction
    (h : 𝒜.IsLocallyOrientable) (V : Opens X)
    (s : ToType ((𝒜.virtualOrientationSheaf k).obj.obj (Opposite.op V))) (z : Circle)
    (I : Finset A) (x : 𝒜.regZeroSet I)
    (hxz : x ∈ (Opens.map (ofHom ((𝒮.toThickeningMap z).regZeroSetMap I))).obj
      ((Opens.map (𝒜.regZeroSetToBase I)).obj V)) :
    (Presheaf.stalkFunctor _ x).map (𝒜.virtualOrientationSheafChartIso k h I).hom.hom
        ((Sheaf.stalkPullbackIso _ (𝒜.regZeroSetToBase I) (𝒜.virtualOrientationSheaf k) x).hom
          ((𝒜.virtualOrientationSheaf k).presheaf.germ _ _
            (Opens.mem_map.2 (show z • 𝒜.regZeroSetToBase I x ∈ V from
              𝒮.regZeroSetToBase_toThickeningMap_regZeroSetMap z I x ▸ hxz))
            ((𝒮.orientationSheafAction k h z).hom.hom.app _
              ((Sheaf.pullbackPushforwardUnit
                (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap)
                (𝒜.virtualOrientationSheaf k)).app (Opposite.op V) s)))) =
      (𝒜.regZeroSetTwistedOrientationSheaf k I).presheaf.germ _ x hxz
        (((𝒮.toThickeningMap z).regZeroSetTwistedOrientationIso k
            (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I)).hom.hom.app _
          ((Sheaf.pullbackPushforwardUnit (ofHom ((𝒮.toThickeningMap z).regZeroSetMap I))
            (𝒜.regZeroSetTwistedOrientationSheaf k I)).app _
            ((𝒜.virtualOrientationSheafChartIso k h I).hom.hom.app _
              ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetToBase I)
                (𝒜.virtualOrientationSheaf k)).app (Opposite.op V) s)))) := by
  -- the square of the action of `z` on the chart at `I`, in the direction that
  -- `germ_pullbackCompIsoOfComm_inv_app_comp_pullback_map_of_germ_eq` takes
  have w := ((𝒮.toThickeningMap z).ofHom_regZeroSetMap_comp_regZeroSetToBase I).symm
  -- the action of `z` read on the chart at `I`, in the same form
  have hid :
      (Sheaf.pullbackCompIsoOfComm _ w).inv.app (𝒜.virtualOrientationSheaf k) ≫
          (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).map
            (𝒮.orientationSheafAction k h z).hom ≫
          (𝒜.virtualOrientationSheafChartIso k h I).hom =
        (Sheaf.pullback _ (ofHom ((𝒮.toThickeningMap z).regZeroSetMap I))).map
            (𝒜.virtualOrientationSheafChartIso k h I).hom ≫
          ((𝒮.toThickeningMap z).regZeroSetTwistedOrientationIso k
            (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I)).hom := by
    have e := congrArg Iso.hom
      (𝒮.pullback_mapIso_orientationSheafAction_trans_virtualOrientationSheafChartIso k h z I)
    simp only [Iso.trans_hom, Functor.mapIso_hom, Sheaf.pullbackCompIsoOfComm_symm_app] at e
    rw [e, Iso.app_hom, Iso.inv_hom_id_app_assoc]
  have e := Sheaf.germ_pullbackCompIsoOfComm_inv_app_comp_pullback_map_of_germ_eq w
    (𝒮.orientationSheafAction k h z).hom hxz
    ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetToBase I)
      (𝒜.virtualOrientationSheaf k)).app (Opposite.op V) s)
    hxz s (Sheaf.germ_stalkPullbackIso_hom_apply _ _ _ _ _ _).symm
  rw [← e, Presheaf.stalkFunctor_map_germ_apply]
  have hs : (((Sheaf.pullbackCompIsoOfComm _ w).inv.app (𝒜.virtualOrientationSheaf k) ≫
        (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).map
          (𝒮.orientationSheafAction k h z).hom) ≫
        (𝒜.virtualOrientationSheafChartIso k h I).hom).hom.app _
      ((Sheaf.pullbackPushforwardUnit (ofHom ((𝒮.toThickeningMap z).regZeroSetMap I))
          ((Sheaf.pullback _ (𝒜.regZeroSetToBase I)).obj (𝒜.virtualOrientationSheaf k))).app
          (Opposite.op ((Opens.map (𝒜.regZeroSetToBase I)).obj V))
        ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetToBase I)
          (𝒜.virtualOrientationSheaf k)).app (Opposite.op V) s)) =
      ((𝒮.toThickeningMap z).regZeroSetTwistedOrientationIso k
            (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I)).hom.hom.app _
          ((Sheaf.pullbackPushforwardUnit (ofHom ((𝒮.toThickeningMap z).regZeroSetMap I))
            (𝒜.regZeroSetTwistedOrientationSheaf k I)).app _
            ((𝒜.virtualOrientationSheafChartIso k h I).hom.hom.app _
              ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetToBase I)
                (𝒜.virtualOrientationSheaf k)).app (Opposite.op V) s))) := by
    rw [Category.assoc, hid, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
    congr 1
    exact (ConcreteCategory.congr_hom (Sheaf.pullbackPushforwardUnit_naturality_app _
      (𝒜.virtualOrientationSheafChartIso k h I).hom _) _).symm
  refine Eq.trans ?_
    (congrArg ((𝒜.regZeroSetTwistedOrientationSheaf k I).presheaf.germ _ x hxz) hs)
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
  -- the two sides differ only in how the presheaf of the twisted sheaf is written, as
  -- `Sheaf.obj` or as `TopCat.Sheaf.presheaf`, and in the open set, written with `Opposite.op`
  -- of `Opposite.unop`
  rfl

open TopologicalSpace Topology in
/-- **The germs of the action on `𝔬_X` are locally constant in `z`.** For a locally orientable
`𝒜`, let `V` be an open set of `X`, `s` a section of `𝔬_X` over `V`, `p` a point of `X` and
`z₀ : Circle` with `z₀ • p ∈ V`. Then for `z` near `z₀` we have `z • p ∈ V`, and the germ at `p`
of the image of `s` under the unit of the adjunction between pullback and pushforward along
`z • ·`, followed by `orientationSheafAction` at `z`, is the one at `z₀`. This image is the
right side of `germ_orientationStalkAction_hom`. -/
theorem eventually_germ_orientationSheafAction_eq (h : 𝒜.IsLocallyOrientable) (V : Opens X)
    (p : X) (z₀ : Circle) (hp : z₀ • p ∈ V)
    (s : ToType ((𝒜.virtualOrientationSheaf k).obj.obj (Opposite.op V))) :
    ∀ᶠ z in 𝓝 z₀, ∃ hz : z • p ∈ V,
      (𝒜.virtualOrientationSheaf k).presheaf.germ _ p (Opens.mem_map.2 hz)
          ((𝒮.orientationSheafAction k h z).hom.hom.app _
            ((Sheaf.pullbackPushforwardUnit (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap)
              (𝒜.virtualOrientationSheaf k)).app (Opposite.op V) s)) =
        (𝒜.virtualOrientationSheaf k).presheaf.germ _ p (Opens.mem_map.2 hp)
          ((𝒮.orientationSheafAction k h z₀).hom.hom.app _
            ((Sheaf.pullbackPushforwardUnit
              (ofHom (Homeomorph.smul z₀ : X ≃ₜ X).toContinuousMap)
              (𝒜.virtualOrientationSheaf k)).app (Opposite.op V) s)) := by
  -- read everything at a point `x` of a regular zero set `Z_I` over `p`
  obtain ⟨I, x, rfl⟩ := 𝒜.exists_regZeroSetToBase_eq p
  have hx0 : x ∈ (Opens.map (ofHom ((𝒮.toThickeningMap z₀).regZeroSetMap I))).obj
      ((Opens.map (𝒜.regZeroSetToBase I)).obj V) :=
    Opens.mem_map.2 (Opens.mem_map.2
      (𝒮.regZeroSetToBase_toThickeningMap_regZeroSetMap z₀ I x ▸ hp))
  -- `stalkPullbackIso` and the chart are isomorphisms, so it suffices to compare the images
  have hinj : Function.Injective fun g ↦
      (Presheaf.stalkFunctor _ x).map (𝒜.virtualOrientationSheafChartIso k h I).hom.hom
        ((Sheaf.stalkPullbackIso _ (𝒜.regZeroSetToBase I) (𝒜.virtualOrientationSheaf k)
          x).hom g) :=
    (ConcreteCategory.injective_of_mono_of_preservesPullback _).comp
      (ConcreteCategory.injective_of_mono_of_preservesPullback _)
  filter_upwards [𝒮.eventually_germ_regZeroSetTwistedOrientationIso_toThickeningMap_eq k I _ x
    z₀ hx0 ((𝒜.virtualOrientationSheafChartIso k h I).hom.hom.app _
      ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetToBase I)
        (𝒜.virtualOrientationSheaf k)).app (Opposite.op V) s))] with z ⟨hxz, hz⟩
  refine ⟨𝒮.regZeroSetToBase_toThickeningMap_regZeroSetMap z I x ▸ hxz, hinj
    ((𝒮.stalkFunctor_map_virtualOrientationSheafChartIso_germ_orientationSheafAction k h V s
        z I x hxz).trans
      (hz.trans (𝒮.stalkFunctor_map_virtualOrientationSheafChartIso_germ_orientationSheafAction
        k h V s z₀ I x hx0).symm))⟩

open TopologicalSpace in
/-- **The action of the circle on the germs of a global section of `𝔬_X`.** For a locally
orientable `𝒜`, a section `s` of `𝔬_X` over all of `X` and a point `p`, the germ at `p` of the
image of `s` under the unit of the adjunction between pullback and pushforward along `z • ·`,
followed by `orientationSheafAction` at `z`, is the same for all `z : Circle`: it is locally
constant in `z` (`eventually_germ_orientationSheafAction_eq`), and the circle is connected. -/
theorem germ_orientationSheafAction_app_top_eq (h : 𝒜.IsLocallyOrientable)
    (s : ToType ((𝒜.virtualOrientationSheaf k).obj.obj (Opposite.op ⊤))) (p : X)
    (z z' : Circle) :
    (𝒜.virtualOrientationSheaf k).presheaf.germ _ p (Opens.mem_map.2 (Opens.mem_top _))
        ((𝒮.orientationSheafAction k h z).hom.hom.app _
          ((Sheaf.pullbackPushforwardUnit (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap)
            (𝒜.virtualOrientationSheaf k)).app (Opposite.op ⊤) s)) =
      (𝒜.virtualOrientationSheaf k).presheaf.germ _ p (Opens.mem_map.2 (Opens.mem_top _))
        ((𝒮.orientationSheafAction k h z').hom.hom.app _
          ((Sheaf.pullbackPushforwardUnit (ofHom (Homeomorph.smul z' : X ≃ₜ X).toContinuousMap)
            (𝒜.virtualOrientationSheaf k)).app (Opposite.op ⊤) s)) := by
  refine ((IsLocallyConstant.iff_eventually_eq fun z ↦
    (𝒜.virtualOrientationSheaf k).presheaf.germ _ p (Opens.mem_map.2 (Opens.mem_top _))
      ((𝒮.orientationSheafAction k h z).hom.hom.app _
        ((Sheaf.pullbackPushforwardUnit (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap)
          (𝒜.virtualOrientationSheaf k)).app (Opposite.op ⊤) s))).2
    fun z₀ ↦ ?_).apply_eq_of_preconnectedSpace z z'
  filter_upwards [𝒮.eventually_germ_orientationSheafAction_eq k h ⊤ p z₀ (Opens.mem_top _) s]
    with z ⟨_, hgerm⟩ using hgerm

/-- **Locally circle-orientable atlases.** An atlas with boundary `𝒜` with an action `𝒮` of the
circle is locally circle-orientable, with coefficients in `k`, if it is locally orientable and,
for every point `p` of `X`, every element of the stabilizer of `p` acts by the identity on the
stalk of `𝔬_X` at `p` (`orientationStalkActionHom`). The second condition is stated with the
first, since the action on the stalks is only defined for a locally orientable atlas.

Milestone: *Circle-equivariant implicit atlas* (`JD0AN`, `C5AZ4@1`), the local
circle-orientability. -/
structure IsLocallyCircleOrientable : Prop where
  /-- A locally circle-orientable atlas is locally orientable. -/
  isLocallyOrientable : 𝒜.IsLocallyOrientable
  /-- The stabilizer of each point acts trivially on the stalk of `𝔬_X` there. -/
  orientationStalkActionHom_eq_one :
    ∀ p : X, 𝒮.orientationStalkActionHom k isLocallyOrientable p = 1

variable {𝒮 k} in
/-- In a locally circle-orientable atlas, an element of the circle that fixes `p` acts by the
identity on the stalk of `𝔬_X` at `p`, for any proof `h` of local orientability. -/
theorem IsLocallyCircleOrientable.orientationStalkAction_eq_refl
    (h𝒮 : 𝒮.IsLocallyCircleOrientable k) (h : 𝒜.IsLocallyOrientable) {z : Circle} {p : X}
    (hz : z • p = p) : 𝒮.orientationStalkAction k h hz = Iso.refl _ := by
  have e := congrArg Aut.asIso
    (DFunLike.congr_fun (h𝒮.orientationStalkActionHom_eq_one p) ⟨z, hz⟩)
  rwa [orientationStalkActionHom_apply_asIso, one_apply, Aut.one_asIso] at e

/-- An atlas with boundary with an action of the circle is locally circle-orientable if and only
if it is locally orientable and every element of the circle acts by the identity on the stalk of
`𝔬_X` at each point that it fixes. -/
theorem isLocallyCircleOrientable_iff :
    𝒮.IsLocallyCircleOrientable k ↔ ∃ h : 𝒜.IsLocallyOrientable,
      ∀ {z : Circle} {p : X} (hz : z • p = p), 𝒮.orientationStalkAction k h hz = Iso.refl _ :=
  ⟨fun h𝒮 ↦ ⟨h𝒮.isLocallyOrientable, h𝒮.orientationStalkAction_eq_refl h𝒮.isLocallyOrientable⟩,
    fun ⟨h, hs⟩ ↦ ⟨h, fun p ↦ by
      ext1 z
      ext1
      rw [orientationStalkActionHom_apply_asIso, hs, one_apply, Aut.one_asIso]⟩⟩

open TopologicalSpace in
/-- An element of the circle that fixes `p` fixes, under its action on the stalk of `𝔬_X` at `p`,
the germ at `p` of every section of `𝔬_X` over all of `X`. -/
theorem orientationStalkAction_hom_germ_top (h : 𝒜.IsLocallyOrientable) {z : Circle} {p : X}
    (hz : z • p = p) (s : ToType ((𝒜.virtualOrientationSheaf k).obj.obj (Opposite.op ⊤))) :
    (𝒮.orientationStalkAction k h hz).hom
        ((𝒜.virtualOrientationSheaf k).presheaf.germ ⊤ p (Opens.mem_top _) s) =
      (𝒜.virtualOrientationSheaf k).presheaf.germ ⊤ p (Opens.mem_top _) s := by
  -- the circle being connected, `z` moves the germ of `s` as `1` does, and `1` acts trivially
  rw [germ_orientationStalkAction_hom_apply, 𝒮.germ_orientationSheafAction_app_top_eq k h s p z 1,
    ← germ_orientationStalkAction_hom_apply _ _ _ (one_smul _ p), orientationStalkAction_one,
    Iso.refl_hom, ConcreteCategory.id_apply]

open TopologicalSpace in
/-- **A global section that generates every stalk makes the atlas locally circle-orientable.**
Let `𝒜` be locally orientable, and `s` a section of `𝔬_X` over all of `X` whose germ at every
point spans the stalk there. Then `𝒜` is locally circle-orientable.

[Pardon2016] states this for a global section of `𝔬_X`; here the germs are asked to span the
stalks, which says more than that they are nonzero. -/
theorem isLocallyCircleOrientable_of_section (h : 𝒜.IsLocallyOrientable)
    (s : ToType ((𝒜.virtualOrientationSheaf k).obj.obj (Opposite.op ⊤)))
    (hs : ∀ p : X, Submodule.span k
      {(𝒜.virtualOrientationSheaf k).presheaf.germ ⊤ p (Opens.mem_top _) s} = ⊤) :
    𝒮.IsLocallyCircleOrientable k :=
  -- an element that fixes `p` fixes the germ of `s` at `p`, and a linear map that fixes a
  -- spanning element is the identity
  (𝒮.isLocallyCircleOrientable_iff k).2 ⟨h, fun {_ p} hz ↦ Iso.ext <| ModuleCat.hom_ext <|
    LinearMap.ext_on (hs p) (Set.eqOn_singleton.2 (𝒮.orientationStalkAction_hom_germ_top k h hz s))⟩

open TopologicalSpace in
/-- **Over a domain, a nowhere vanishing global section makes the atlas locally
circle-orientable.** Let `k` be a domain, `𝒜` locally orientable, and `s` a section of `𝔬_X`
over all of `X` whose germ at every point is nonzero. Then `𝒜` is locally circle-orientable.

This is the statement of [Pardon2016] for a global section of `𝔬_X`, read with nonzero germs, for
coefficients in a domain. Without that, a nonzero germ need not be enough: over `ℤ/4` the unit
`3` fixes the nonzero element `2`. -/
theorem isLocallyCircleOrientable_of_germ_ne_zero [IsDomain k] (h : 𝒜.IsLocallyOrientable)
    (s : ToType ((𝒜.virtualOrientationSheaf k).obj.obj (Opposite.op ⊤)))
    (hs : ∀ p : X, (𝒜.virtualOrientationSheaf k).presheaf.germ ⊤ p (Opens.mem_top _) s ≠ 0) :
    𝒮.IsLocallyCircleOrientable k :=
  (𝒮.isLocallyCircleOrientable_iff k).2 ⟨h, fun {_ p} hz ↦ by
    -- `𝔬_X` is locally constant with value `k`, so its stalk at `p` is isomorphic to `k`; an
    -- element that fixes `p` fixes the nonzero germ of `s` at `p`, and over a domain an
    -- endomorphism of `k` that fixes a nonzero element is the identity
    obtain ⟨U, hpU, u, hu⟩ := (Sheaf.isLocallyConstantIn_iff_forall_exists_bijective_smul_germ _).1
      (h.virtualOrientationSheaf_isLocallyConstant k) p
    exact Iso.ext <| ModuleCat.hom_ext <| LinearMap.eq_id_of_apply_eq_self _
      (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ _) (hu p hpU)).symm (hs p)
      (𝒮.orientationStalkAction_hom_germ_top k h hz s)⟩

end SymplecticGeometry.CircleEquivariantAtlas

end
