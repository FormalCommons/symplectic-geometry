/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.RegZeroSet.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationPullback

/-!
# The circle acting on the virtual orientation sheaf

Let `𝒮 : CircleEquivariantAtlas 𝒜` be an `S¹`-equivariant structure on an implicit atlas with
boundary `𝒜` on `X`, and `z : Circle`. The action of `z` is a map of thickenings
`toThickeningMap z` of `𝒜` to itself over the homeomorphism `z • · : X → X`, whose maps of
thickenings are homeomorphisms
(`SymplecticGeometry.Topology.ImplicitAtlas.Circle.RegZeroSet.Basic`). Its maps of the regular
loci, of the regular zero sets and of their slices, which are the actions of `z` on them, with
its comparisons of orientation sheaves
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Orientation`), make `z` a map of the
atlas `𝒜` to itself over `z • ·`, with the identity of the index sets and of the groups. This
is the case of
`TauCeti.ImplicitAtlasWithBoundary.VirtualOrientationPullbackData.ofIsLocalHomeomorph` for the
maps `regLocusMap` of `toThickeningMap z`; its slice hypothesis is
`TauCeti.ImplicitAtlas.Core.ThickeningMap`
`.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso`.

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

* `SymplecticGeometry.CircleEquivariantAtlas.virtualOrientationPullbackData`: the action of `z` as
  a map of atlases from `𝒜` to itself over `z • ·`.
* `SymplecticGeometry.CircleEquivariantAtlas.orientationSheafAction`: the pullback of `𝔬_X`
  along `z • ·` is isomorphic to `𝔬_X`, by an isomorphism that the chart isomorphisms of `𝒜`
  determine
  (`pullback_mapIso_orientationSheafAction_trans_virtualOrientationSheafChartIso`).
* `SymplecticGeometry.CircleEquivariantAtlas.orientationSheafAction_one`,
  `SymplecticGeometry.CircleEquivariantAtlas.orientationSheafAction_mul`: these isomorphisms are
  an action, at `1` and at `z * w`.
* `SymplecticGeometry.CircleEquivariantAtlas.orientationStalkAction`: the automorphism of the stalk
  of `𝔬_X` at `p` by which an element that fixes `p` acts, with its laws
  `orientationStalkAction_one` and `orientationStalkAction_mul`, and its value on germs
  `germ_orientationStalkAction_hom`.
* `SymplecticGeometry.CircleEquivariantAtlas.orientationStalkActionHom`: the action of the
  stabilizer of `p` on the stalk at `p`, as a group hom to its automorphisms.

The file follows `SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationUnion`, which
does the same for the maps of thickenings of the summands of a union of atlases.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 4.1.3 (the virtual orientation sheaf and
  its isomorphisms with `o_(X_I^reg) ⊗ o_(E_I)^∨` on the charts) and Definition 8.3.1 (the
  action of the circle on the virtual orientation sheaf).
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

/-- **An element of the circle as a map of atlases.** For `z : Circle`, the action of `z` maps
the atlas `𝒜` to itself over the homeomorphism `z • ·` of `X`: a finite `I` goes to itself, with
the identity of the groups, the maps `regZeroSetMap` and `regZeroSetSliceMap` of
`toThickeningMap z` of the regular zero sets and of their slices, which are the actions of `z`
on them (`regZeroSetMap_toThickeningMap`, `regZeroSetSliceMap_toThickeningMap`), and the
comparisons `regZeroSetTwistedOrientationIso` of `toThickeningMap z` of the twisted orientation
sheaves. -/
@[expose, simps! index groupHom regZeroSetMap sliceMap]
def virtualOrientationPullbackData (z : Circle) :
    VirtualOrientationPullbackData 𝒜 𝒜 k (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap) :=
  VirtualOrientationPullbackData.ofIsLocalHomeomorph (𝒮.toThickeningMap z).regLocusMap
    (𝒮.toThickeningMap z).regZeroSetMap
    (fun _ _ h ↦ (𝒮.toThickeningMap z).regZeroSetSliceMap h)
    (fun I ↦ (𝒮.toThickeningMap z).isLocalHomeomorph_regLocusMap
      (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I))
    (𝒮.toThickeningMap z).regLocusMap_regLocusAct
    (𝒮.toThickeningMap z).ofHom_subtypeVal_comp_regLocusMap
    (𝒮.toThickeningMap z).ofHom_regZeroSetMap_comp_regZeroSetToBase
    (fun _ _ h ↦ ((𝒮.toThickeningMap z).ofHom_subtypeVal_comp_regZeroSetMap h).symm)
    (fun _ _ h ↦ (𝒮.toThickeningMap z).ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h)
    fun _ _ h ↦ by
      have hΦ := (𝒮.toThickeningMap z)
        |>.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso k h
          (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z _)
          (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z _)
      rwa [ImplicitAtlas.Core.ThickeningMap.regZeroSetOrientationIso_def,
        ImplicitAtlas.Core.ThickeningMap.regZeroSetOrientationIso_def] at hΦ

/-- The twisted orientation isomorphisms of `𝒮.virtualOrientationPullbackData k z` are the
comparisons `regZeroSetTwistedOrientationIso` of `toThickeningMap z`. -/
@[simp]
theorem virtualOrientationPullbackData_twistedOrientationIso (z : Circle) (I : Finset A) :
    (𝒮.virtualOrientationPullbackData k z).twistedOrientationIso I =
      (𝒮.toThickeningMap z).regZeroSetTwistedOrientationIso k
        (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I) := by
  rw [ImplicitAtlas.Core.ThickeningMap.regZeroSetTwistedOrientationIso_def]
  -- the type of the field depends on `index`, so the definition cannot be rewritten; it is
  -- an application of `ofIsLocalHomeomorph`, whose projection lemma closes the goal
  exact VirtualOrientationPullbackData.ofIsLocalHomeomorph_twistedOrientationIso ..

/-- **The pulled back chart isomorphisms of an element of the circle.** The isomorphism
`VirtualOrientationPullbackData.chartIso` of `𝒮.virtualOrientationPullbackData k z` at `I` is
the identification of the two pullbacks of `𝔬_X` along the square
`ofHom_regZeroSetMap_comp_regZeroSetToBase` of `toThickeningMap z`, then the pullback along its
map `regZeroSetMap I`, the action of `z` on `Z_I`, of the chart isomorphism of `𝒜` at `I`, then
its comparison `regZeroSetTwistedOrientationIso`. -/
theorem virtualOrientationPullbackData_chartIso (h : 𝒜.IsLocallyOrientable) (z : Circle)
    (I : Finset A) :
    (𝒮.virtualOrientationPullbackData k z).chartIso h I =
      (Sheaf.pullbackCompIsoOfComm _
          ((𝒮.toThickeningMap z).ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
          (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom ((𝒮.toThickeningMap z).regZeroSetMap I))).mapIso
          (𝒜.virtualOrientationSheafChartIso k h I) ≪≫
        (𝒮.toThickeningMap z).regZeroSetTwistedOrientationIso k
          (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I) := by
  rw [virtualOrientationPullbackData,
    VirtualOrientationPullbackData.ofIsLocalHomeomorph_chartIso,
    ImplicitAtlas.Core.ThickeningMap.regZeroSetTwistedOrientationIso_def]

/-- **The circle on the virtual orientation sheaf.** For a locally orientable atlas with boundary
`𝒜` with an action `𝒮` of the circle and `z : Circle`, the pullback of the virtual orientation
sheaf `𝔬_X` of `𝒜` along the homeomorphism `z • ·` of `X` is isomorphic to `𝔬_X`: the
isomorphism `VirtualOrientationPullbackData.virtualOrientationSheafIso` of
`𝒮.virtualOrientationPullbackData k z`. These isomorphisms are an action of the circle on `𝔬_X`
over its action on `X` (`orientationSheafAction_one`, `orientationSheafAction_mul`).

Milestone: *Circle-equivariant implicit atlas* (`JD0AN`, `C5AZ4@1`), the lift of the action to
the virtual orientation sheaf. -/
def orientationSheafAction (h : 𝒜.IsLocallyOrientable) (z : Circle) :
    (Sheaf.pullback _ (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap)).obj
        (𝒜.virtualOrientationSheaf k) ≅
      𝒜.virtualOrientationSheaf k :=
  (𝒮.virtualOrientationPullbackData k z).virtualOrientationSheafIso h h

theorem orientationSheafAction_def (h : 𝒜.IsLocallyOrientable) (z : Circle) :
    𝒮.orientationSheafAction k h z =
      (𝒮.virtualOrientationPullbackData k z).virtualOrientationSheafIso h h :=
  (rfl)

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
  rw [orientationSheafAction_def, ← virtualOrientationPullbackData_chartIso]
  exact (𝒮.virtualOrientationPullbackData k z)
    |>.pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso h h I

/-- **The action of the circle on the virtual orientation sheaf at `1`.** The isomorphism
`orientationSheafAction` at `1` is the identification of the pullbacks of `𝔬_X` along
`(1 : Circle) • ·` and along the identity of `X`, followed by the isomorphism `(𝟙 X)^* 𝔬_X ≅ 𝔬_X`
of `TopCat.Sheaf.pullbackIdIso`. -/
theorem orientationSheafAction_one (h : 𝒜.IsLocallyOrientable) :
    𝒮.orientationSheafAction k h 1 =
      eqToIso (by congr 2; ext x; simp) ≪≫
        (Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k) := by
  rw [orientationSheafAction_def]
  -- `virtualOrientationPullbackData` is an application of `ofIsLocalHomeomorph`, whose identity
  -- law closes the goal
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
  -- `virtualOrientationPullbackData` is an application of `ofIsLocalHomeomorph`, whose
  -- composition law closes the goal
  exact VirtualOrientationPullbackData.ofIsLocalHomeomorph_virtualOrientationSheafIso_comp
    (eφ := fun I ↦ by ext x; simp) (eψ := fun I ↦ by ext x; simp) ..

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
@[reassoc (attr := simp)]
theorem germ_orientationStalkAction_hom (h : 𝒜.IsLocallyOrientable) {z : Circle} {p : X}
    (hz : z • p = p) (V : TopologicalSpace.Opens X) (hp : p ∈ V) :
    (𝒜.virtualOrientationSheaf k).presheaf.germ V p hp ≫ (𝒮.orientationStalkAction k h hz).hom =
      (Sheaf.pullbackPushforwardUnit (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap)
          (𝒜.virtualOrientationSheaf k)).app (Opposite.op V) ≫
        (𝒮.orientationSheafAction k h z).hom.hom.app _ ≫
        (𝒜.virtualOrientationSheaf k).presheaf.germ _ p
          (TopologicalSpace.Opens.mem_map.2 (by simpa [hz] using hp)) := by
  rw [orientationStalkAction_hom, Presheaf.germ_comp_eqToHom_stalk_assoc _ (by simp [hz]),
    Sheaf.germ_stalkPullbackIso_hom_assoc, Presheaf.stalkFunctor_map_germ]
  -- the two sides differ only in how they are written, which agrees by definition: the open set
  -- `(z • ·)⁻¹ V` as `Functor.op` of the preimage functor at `op V` or as `op` of the preimage, and
  -- the presheaf of `𝔬_X` as `Sheaf.obj` or as `TopCat.Sheaf.presheaf`
  rfl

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

end SymplecticGeometry.CircleEquivariantAtlas

end
