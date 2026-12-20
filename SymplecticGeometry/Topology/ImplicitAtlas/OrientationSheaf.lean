/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Representation
public import TauCeti.RepresentationTheory.Pi.External

/-!
# The orientation sheaves of the charts of an implicit atlas with boundary

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`) whose
thickenings `X_I` live in a universe `Type w`. The group `Γ_I = ∏_(α ∈ I) Γ_α` acts on `X_I` by
homeomorphisms and maps the regular locus `X_I^reg` to itself, so it acts on `X_I^reg`:
`TauCeti.ImplicitAtlas.Core.regLocusAct`, the restriction `TauCeti.ImplicitAtlas.restrictAct` of
that action to the regular loci, as Tau Ceti builds `TauCeti.ImplicitAtlas.Core.zeroSetAct`. It is
stated for the data `TauCeti.ImplicitAtlas.Core` that
implicit atlases with and without boundary share.

With the charts `TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace` of `X_I^reg`, the
transport of the orientation sheaf along these homeomorphisms is a `Γ_I`-equivariant structure,
in the sense of `SymplecticGeometry.EquivariantStructure`, on the orientation sheaf of `X_I^reg`:
`TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationSheafEquivariantStructure`, the case of
`SymplecticGeometry.orientationSheafEquivariantStructure` for this action. The fields `iso_one`
and `iso_mul` of the structure are its conditions on the identity and on products. Neither local
orientability nor the invertibility of the orders of the groups `Γ_α` is assumed. At a point `x`
of `X_I^reg` fixed by `g`, the transport along `g` is an endomorphism `σ_g` of the stalk at `x`:
`TauCeti.ImplicitAtlasWithBoundary.regLocusStalkMap`, which respects the identity and products
(`regLocusStalkMap_one`, `regLocusStalkMap_mul`).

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
  `Z_I = {x ∈ X_I^reg | s_I(x) = 0}`, which `Γ_I` maps to itself
  (`TauCeti.ImplicitAtlas.Core.mapsTo_regLocusAct_regZeroSet`);
* `TauCeti.ImplicitAtlas.Core.regZeroSetFootprint`: the footprint map `Z_I → V_I`, onto and
  invariant under `Γ_I`;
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
  `chartOrientationSheaf_def`, and the description of its sections by
  `SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv` and
  `mem_invariantSubmodule_regZeroSetOrientationEquivariantStructure_iff`.

As for the equivariant structure, neither local orientability nor the invertibility of the
orders of the groups `Γ_α` is assumed.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.1.1,
  4.1.3 and A.6.2.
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

/-- The action of `Γ_I` on the regular locus `X_I^reg` by homeomorphisms: the restriction
`TauCeti.ImplicitAtlas.restrictAct` of its action on `X_I`, which maps `X_I^reg` to itself
(`TauCeti.ImplicitAtlas.Core.act_mem_regLocus`). -/
def regLocusAct (I : Finset A) : ((α : I) → Γ α) →* (𝒜.regLocus I ≃ₜ 𝒜.regLocus I) :=
  restrictAct act 𝒜.regLocus 𝒜.act_mem_regLocus I

/-- The action of `Γ_I` on `X_I^reg` is the restriction of its action on `X_I`. -/
theorem regLocusAct_def (I : Finset A) :
    𝒜.regLocusAct I = restrictAct act 𝒜.regLocus 𝒜.act_mem_regLocus I :=
  (rfl)

/-- An element `g` of `Γ_I` acts on `X_I^reg` as it acts on `X_I`. -/
@[simp]
theorem coe_regLocusAct_apply (I : Finset A) (g : (α : I) → Γ α) (x : 𝒜.regLocus I) :
    (𝒜.regLocusAct I g x : T I) = act I g x := by
  rw [regLocusAct_def, coe_restrictAct_apply]

/-- The regular zero set `Z_I = {x ∈ X_I^reg | s_I(x) = 0}`, as a subset of the regular locus:
the points of `X_I^reg` in the zero set `Z_∅I` of all the Kuranishi maps `s_α`, `α ∈ I`. -/
def regZeroSet (I : Finset A) : Set (𝒜.regLocus I) :=
  {x | (x : T I) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I}

@[simp]
theorem mem_regZeroSet {I : Finset A} {x : 𝒜.regLocus I} :
    x ∈ 𝒜.regZeroSet I ↔ (x : T I) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I :=
  Iff.rfl

/-- The action of `Γ_I` on `X_I^reg` maps the regular zero set `Z_I` to itself. -/
theorem mapsTo_regLocusAct_regZeroSet (I : Finset A) (g : (α : I) → Γ α) :
    Set.MapsTo (𝒜.regLocusAct I g) (𝒜.regZeroSet I) (𝒜.regZeroSet I) := fun x hx ↦ by
  rw [mem_regZeroSet, coe_regLocusAct_apply]
  exact 𝒜.act_mem_kuranishiZeroSet g hx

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

/-- The footprint map `Z_I → V_I` is invariant under `Γ_I`. -/
theorem regZeroSetFootprint_regLocusAct (I : Finset A) (g : (α : I) → Γ α)
    (x : 𝒜.regZeroSet I) :
    𝒜.regZeroSetFootprint I ⟨𝒜.regLocusAct I g x, 𝒜.mapsTo_regLocusAct_regZeroSet I g x.property⟩ =
      𝒜.regZeroSetFootprint I x := by
  refine Subtype.ext ?_
  rw [coe_regZeroSetFootprint_apply, coe_regZeroSetFootprint_apply]
  have h := 𝒜.footprintMap_zeroSetAct (Finset.empty_subset I) g
    ⟨x.val, 𝒜.mem_regZeroSet.1 x.property⟩
  rw [Subsingleton.elim (Finset.restrict₂ (π := Γ) (Finset.empty_subset I) g) 1, map_one,
    Homeomorph.one_apply] at h
  refine congrArg _ (Eq.trans (congrArg _ (Subtype.ext ?_)) h)
  rw [coe_zeroSetAct_apply, coe_regLocusAct_apply]

end TauCeti.ImplicitAtlas.Core

open CategoryTheory Opposite TopCat TopologicalSpace TensorProduct

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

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
of `X_I^reg` (for the charts `regLocusChartedSpace I`): the isomorphism of stalks
`SymplecticGeometry.orientationSheafStalkIsoOfIsHomeomorph` of the homeomorphism
`regLocusAct I g` at `x`, followed by the identification of the stalks at `g x = x`. -/
def regLocusStalkMap {I : Finset A} (x : 𝒜.regLocus I) (g : (α : I) → Γ α)
    (hg : act I g x = x) :
    letI := 𝒜.regLocusChartedSpace I
    (orientationSheaf k (𝒜.regLocus I)
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk x ⟶
      (orientationSheaf k (𝒜.regLocus I)
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk x :=
  letI := 𝒜.regLocusChartedSpace I
  (orientationSheafStalkIsoOfIsHomeomorph k (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusAct I g).toContinuousMap
      (Homeomorph.isHomeomorph _) x).hom ≫
    eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
      (Subtype.ext ((𝒜.coe_regLocusAct_apply I g x).trans hg)))

theorem regLocusStalkMap_def {I : Finset A} (x : 𝒜.regLocus I) (g : (α : I) → Γ α)
    (hg : act I g x = x) :
    𝒜.regLocusStalkMap k x g hg =
      letI := 𝒜.regLocusChartedSpace I
      (orientationSheafStalkIsoOfIsHomeomorph k
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusAct I g).toContinuousMap
          (Homeomorph.isHomeomorph _) x).hom ≫
        eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
          (Subtype.ext ((𝒜.coe_regLocusAct_apply I g x).trans hg))) :=
  (rfl)

/-- The identity of `Γ_I` acts on every stalk of the orientation sheaf of `X_I^reg` as the
identity. -/
@[simp]
theorem regLocusStalkMap_one {I : Finset A} (x : 𝒜.regLocus I) (h1 : act I 1 x = x) :
    𝒜.regLocusStalkMap k x 1 h1 = 𝟙 _ := by
  let := 𝒜.regLocusChartedSpace I
  rw [regLocusStalkMap_def]
  -- generalize the homeomorphism, so that it can be replaced by the identity
  have key : ∀ (f : C(𝒜.regLocus I, 𝒜.regLocus I)) (hf : IsHomeomorph f)
      (_ : f = ContinuousMap.id _) (hx : f x = x),
      (orientationSheafStalkIsoOfIsHomeomorph k
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) f hf x).hom ≫
        eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk hx) = 𝟙 _ := by
    rintro f hf rfl hx
    simp
  exact key _ _ (ContinuousMap.ext fun y ↦ Subtype.ext (by simp))
    (Subtype.ext ((𝒜.coe_regLocusAct_apply I 1 x).trans h1))

/-- If `g` and `h` fix `x`, the stalk map of `g * h` at `x` is that of `h` followed by that
of `g`. -/
theorem regLocusStalkMap_mul {I : Finset A} (x : 𝒜.regLocus I) (g h : (α : I) → Γ α)
    (hg : act I g x = x) (hh : act I h x = x) (hgh : act I (g * h) x = x) :
    𝒜.regLocusStalkMap k x (g * h) hgh =
      𝒜.regLocusStalkMap k x h hh ≫ 𝒜.regLocusStalkMap k x g hg := by
  let := 𝒜.regLocusChartedSpace I
  set 𝓘 := modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)
  rw [regLocusStalkMap_def, regLocusStalkMap_def, regLocusStalkMap_def]
  -- moving the base point of the stalk isomorphism of a homeomorphism along an equality
  have hpt : ∀ (f : C(𝒜.regLocus I, 𝒜.regLocus I)) (hf : IsHomeomorph f) (y : 𝒜.regLocus I)
      (hy : y = x) (hfy : f y = x) (hfx : f x = x),
      (orientationSheafStalkIsoOfIsHomeomorph k 𝓘 𝓘 f hf y).hom ≫
          eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I) 𝓘).presheaf.stalk hfy) =
        eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I) 𝓘).presheaf.stalk hy) ≫
          (orientationSheafStalkIsoOfIsHomeomorph k 𝓘 𝓘 f hf x).hom ≫
            eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I) 𝓘).presheaf.stalk hfx) := by
    rintro f hf y rfl hfy hfx
    simp
  -- generalize the homeomorphism of `g * h`, so that it can be replaced by the composite
  have key : ∀ (F : C(𝒜.regLocus I, 𝒜.regLocus I)) (hF : IsHomeomorph F)
      (_ : F = (𝒜.regLocusAct I g).toContinuousMap.comp (𝒜.regLocusAct I h).toContinuousMap)
      (hx : F x = x),
      (orientationSheafStalkIsoOfIsHomeomorph k 𝓘 𝓘 F hF x).hom ≫
          eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I) 𝓘).presheaf.stalk hx) =
        ((orientationSheafStalkIsoOfIsHomeomorph k 𝓘 𝓘 (𝒜.regLocusAct I h).toContinuousMap
            (Homeomorph.isHomeomorph _) x).hom ≫
          eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I) 𝓘).presheaf.stalk
            (Subtype.ext ((𝒜.coe_regLocusAct_apply I h x).trans hh)))) ≫
        (orientationSheafStalkIsoOfIsHomeomorph k 𝓘 𝓘 (𝒜.regLocusAct I g).toContinuousMap
            (Homeomorph.isHomeomorph _) x).hom ≫
          eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I) 𝓘).presheaf.stalk
            (Subtype.ext ((𝒜.coe_regLocusAct_apply I g x).trans hg))) := by
    rintro F hF rfl hx
    rw [orientationSheafStalkIsoOfIsHomeomorph_hom_comp k 𝓘 𝓘 𝓘 _ (Homeomorph.isHomeomorph _) _
        (Homeomorph.isHomeomorph _),
      Category.assoc, Category.assoc,
      hpt (𝒜.regLocusAct I g).toContinuousMap (Homeomorph.isHomeomorph _)
        ((𝒜.regLocusAct I h).toContinuousMap x)
        (Subtype.ext ((𝒜.coe_regLocusAct_apply I h x).trans hh)) hx
        (Subtype.ext ((𝒜.coe_regLocusAct_apply I g x).trans hg))]
  exact key _ _ (ContinuousMap.ext fun y ↦ Subtype.ext (by simp))
    (Subtype.ext ((𝒜.coe_regLocusAct_apply I (g * h) x).trans hgh))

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
pullback (`CategoryTheory.Sheaf.pullback`) of the orientation sheaf of `X_I^reg` along the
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

/-- **The `Γ_I`-equivariant sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zero set** `Z_I`: the
restriction `SymplecticGeometry.EquivariantStructure.restrict` to `Z_I` of the orientation sheaf
of `X_I^reg` with its equivariant structure `regLocusOrientationSheafEquivariantStructure`,
twisted (`SymplecticGeometry.EquivariantStructure.twist`) by the orientation line
`k ⊗ o_(E_I)` of `E_I = ∏_(α ∈ I) E_α` with the action of `Γ_I` by the signs of the
determinants. Its sections over `W` are the linear maps from `k ⊗ o_(E_I)` to the sections over
`W` of the restricted orientation sheaf `regZeroSetOrientationSheaf`. -/
def regZeroSetOrientationEquivariantStructure (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    EquivariantStructure
      (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I))
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I)) :=
  ((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
    (𝒜.mapsTo_regLocusAct_regZeroSet I)).twist
      ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k)

theorem regZeroSetOrientationEquivariantStructure_def (I : Finset A) :
    𝒜.regZeroSetOrientationEquivariantStructure k I =
      ((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I)).twist
          ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k) :=
  (rfl)

/-- The footprint map `Z_I → V_I` is invariant under the action of `Γ_I` on `Z_I`. -/
theorem regZeroSetFootprint_restrictAction (I : Finset A) (g : (α : I) → Γ α)
    (x : TopCat.of (𝒜.regZeroSet I)) :
    ofHom (𝒜.regZeroSetFootprint I)
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
          (𝒜.mapsTo_regLocusAct_regZeroSet I) g x) =
      ofHom (𝒜.regZeroSetFootprint I) x := by
  rw [ConcreteCategory.hom_ofHom, ← 𝒜.regZeroSetFootprint_regLocusAct I g x]
  exact congrArg _
    (Subtype.ext (restrictAction_apply_coe (Y := TopCat.of (𝒜.regLocus I)) _ _ _ g x))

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
        ((((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
            (𝒜.mapsTo_regLocusAct_regZeroSet I)).iso g).hom.app
              (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj U))).hom ∘ₗ
          ((𝒜.regZeroSetOrientationSheaf k I).obj.map
            (eqToHom (congrArg op (map_actionHom_obj_map_obj _
              (𝒜.regZeroSetFootprint_restrictAction I) g U).symm))).hom ∘ₗ φ.hom ∘ₗ
          (Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k g⁻¹ = φ.hom := by
  refine ((𝒜.regZeroSetOrientationEquivariantStructure k I).mem_invariantSubmodule_iff
    (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) U φ).trans ?_
  refine forall_congr' fun g ↦ ?_
  rw [regZeroSetOrientationEquivariantStructure_def]
  exact ModuleCat.hom_ext_iff.trans
    (Eq.congr_left (EquivariantStructure.twist_iso_hom_app_apply _ _ g _ _))

end TauCeti.ImplicitAtlasWithBoundary
