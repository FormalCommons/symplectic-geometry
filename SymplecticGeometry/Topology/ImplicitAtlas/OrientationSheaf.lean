/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.ImplicitAtlas.NormalCoordinate
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Representation
public import TauCeti.RepresentationTheory.Pi.External
import TauCeti.Topology.ImplicitAtlas.LocalHomeomorph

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

For `I ⊆ J`, the file also sets up the spaces and maps on which the sheaves at `J` and at `I` are
compared, before any sheaf enters. On the slice
`TauCeti.ImplicitAtlasWithBoundary.regLocusSlice h ⊆ X_J^reg` over `X_I^reg`, the footprint map
`ψ_IJ` is a continuous map to `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceFootprint`) and a local homeomorphism
(`isLocalHomeomorph_regLocusSliceFootprint`), since the slice is the open set `ψ_IJ⁻¹(X_I^reg)`
of `Z_IJ` (`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceHomeomorph`) on which Tau Ceti's
`TauCeti.ImplicitAtlas.Core.isLocalHomeomorph_restrict_footprintMap` applies. The points of the
regular zero set `Z_J` that lie in the slice form an open set `W_IJ` of `Z_J`
(`TauCeti.ImplicitAtlasWithBoundary.regZeroSetSlice`, `isOpen_regZeroSetSlice`), and `ψ_IJ` maps
it to `Z_I` (`TauCeti.ImplicitAtlasWithBoundary.regZeroSetSliceFootprint`), compatibly with the
inclusions `W_IJ → regLocusSlice h` and `Z_I → X_I^reg`. Both footprint maps intertwine the
action of `g ∈ Γ_J` with that of its restriction to `Γ_I` (from Tau Ceti's
`TauCeti.ImplicitAtlas.Core.footprintMap_act`), and for `I ⊆ J ⊆ K` they compose as
`ψ_IJ ∘ ψ_JK = ψ_IK` on `W_JK ∩ W_IK`
(`regZeroSetSliceFootprint_regZeroSetSliceFootprint`, from the cocycle condition of the atlas).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  4.1.1, 4.1.3 and A.6.2.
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

/-- The footprint map `ψ_IJ`, for `I ⊆ J`, read on the slice `regLocusSlice h ⊆ X_J^reg` over
`X_I^reg`, as a continuous map to the regular locus `X_I^reg`. -/
def regLocusSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    C(𝒜.regLocusSlice h, 𝒜.regLocus I) where
  toFun y := ⟨𝒜.footprintMap h ⟨y.val, (𝒜.mem_regLocusSlice.1 y.property).fst⟩,
    (𝒜.mem_regLocusSlice.1 y.property).snd⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((𝒜.continuous_footprintMap h).comp ?_) _
    exact (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_regLocusSliceFootprint_apply {I J : Finset A} (h : I ⊆ J) (y : 𝒜.regLocusSlice h) :
    (𝒜.regLocusSliceFootprint h y : T I) =
      𝒜.footprintMap h ⟨y.val, (𝒜.mem_regLocusSlice.1 y.property).fst⟩ :=
  (rfl)

/-- The slice `regLocusSlice h ⊆ X_J^reg` over `X_I^reg` and the open set `ψ_IJ⁻¹(X_I^reg)` of
`Z_IJ` are the same subspace of `X_J`, since `ψ_IJ⁻¹(X_I^reg) ⊆ X_J^reg`. -/
def regLocusSliceHomeomorph {I J : Finset A} (h : I ⊆ J) :
    𝒜.regLocusSlice h ≃ₜ (𝒜.footprintMap h ⁻¹' 𝒜.regLocus I) where
  toFun y := ⟨⟨y.val, (𝒜.mem_regLocusSlice.1 y.property).fst⟩,
    (𝒜.mem_regLocusSlice.1 y.property).snd⟩
  invFun p := ⟨⟨p.val, 𝒜.mem_regLocus_of_footprintMap_mem h p.val p.property⟩,
    𝒜.mem_regLocusSlice.2 ⟨p.val.property, p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- **The footprint map of the slice is a local homeomorphism.** For `I ⊆ J`, the footprint map
`ψ_IJ` from the slice `regLocusSlice h ⊆ X_J^reg` over `X_I^reg` to `X_I^reg` is a local
homeomorphism. -/
theorem isLocalHomeomorph_regLocusSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    IsLocalHomeomorph (𝒜.regLocusSliceFootprint h) := by
  refine IsLocalHomeomorph.of_comp (g := Subtype.val) ?_
    (𝒜.isOpen_regLocus I).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (𝒜.regLocusSliceFootprint h).continuous
  exact (𝒜.isLocalHomeomorph_restrict_footprintMap h).comp
    (𝒜.regLocusSliceHomeomorph h).isLocalHomeomorph

/-- The action of `g ∈ Γ_J` on `X_J^reg` maps the slice `regLocusSlice h` over `X_I^reg` into
itself. -/
theorem mapsTo_regLocusAct_regLocusSlice {I J : Finset A} (h : I ⊆ J) (g : (α : J) → Γ α) :
    Set.MapsTo (𝒜.regLocusAct J g) (𝒜.regLocusSlice h) (𝒜.regLocusSlice h) := by
  intro y hy'
  obtain ⟨hy, hreg⟩ := 𝒜.mem_regLocusSlice.1 hy'
  have hgy := 𝒜.act_mem_kuranishiZeroSet g hy
  refine 𝒜.mem_regLocusSlice.2 ⟨by rwa [𝒜.coe_regLocusAct_apply], ?_⟩
  simp only [𝒜.coe_regLocusAct_apply]
  rw [𝒜.footprintMap_act h g ⟨y, hy⟩ hgy]
  exact 𝒜.act_mem_regLocus I _ _ hreg

/-- The footprint map of the slice intertwines the action of `g ∈ Γ_J` on the slice with that of
its restriction `g|_I ∈ Γ_I` on `X_I^reg`. -/
theorem regLocusSliceFootprint_regLocusAct {I J : Finset A} (h : I ⊆ J) (g : (α : J) → Γ α)
    (y : 𝒜.regLocusSlice h) :
    𝒜.regLocusSliceFootprint h
        ⟨𝒜.regLocusAct J g y, 𝒜.mapsTo_regLocusAct_regLocusSlice h g y.property⟩ =
      𝒜.regLocusAct I (Finset.restrict₂ (π := Γ) h g) (𝒜.regLocusSliceFootprint h y) := by
  refine Subtype.ext ?_
  simp only [coe_regLocusSliceFootprint_apply, 𝒜.coe_regLocusAct_apply]
  exact 𝒜.footprintMap_act h g ⟨y.val, (𝒜.mem_regLocusSlice.1 y.property).fst⟩ _

/-- The part `W_IJ` of the regular zero set `Z_J` that lies in the slice `regLocusSlice h` of
`X_J^reg` over `X_I^reg`, for `I ⊆ J`: the points of `Z_J` whose footprint `ψ_IJ` lies in
`X_I^reg`. -/
def regZeroSetSlice {I J : Finset A} (h : I ⊆ J) : Set (𝒜.regZeroSet J) :=
  {x | (x : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h}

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

/-- The part `W_IJ` of the regular zero set `Z_J` over `X_I^reg` is open in `Z_J`. -/
theorem isOpen_regZeroSetSlice {I J : Finset A} (h : I ⊆ J) :
    IsOpen (𝒜.regZeroSetSlice h) := by
  have hc : Continuous fun x : 𝒜.regZeroSet J ↦ 𝒜.footprintMap h
      ⟨x.val, kuranishiZeroSet_mono _ (Finset.empty_subset I) J (𝒜.mem_regZeroSet.1 x.property)⟩ :=
    (𝒜.continuous_footprintMap h).comp
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
  convert (𝒜.isOpen_regLocus I).preimage hc using 1
  ext x
  exact 𝒜.mem_regZeroSetSlice_iff_footprintMap_mem h x

/-- The inclusion of the part `W_IJ` of the regular zero set `Z_J` into the slice
`regLocusSlice h` of `X_J^reg` over `X_I^reg`. -/
def regZeroSetSliceInclusion {I J : Finset A} (h : I ⊆ J) :
    C(𝒜.regZeroSetSlice h, 𝒜.regLocusSlice h) where
  toFun x := ⟨x.val.val, x.property⟩
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_regZeroSetSliceInclusion_apply {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜.regZeroSetSlice h) :
    (𝒜.regZeroSetSliceInclusion h x : 𝒜.regLocus J) = x.val.val :=
  (rfl)

/-- The footprint map `ψ_IJ : W_IJ → Z_I`, for `I ⊆ J`, from the part of the regular zero set
`Z_J` over `X_I^reg` to the regular zero set `Z_I`: a zero of `s_J` goes to a zero of `s_I`. -/
def regZeroSetSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    C(𝒜.regZeroSetSlice h, 𝒜.regZeroSet I) where
  toFun x := ⟨𝒜.regLocusSliceFootprint h (𝒜.regZeroSetSliceInclusion h x),
    (𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem h _).1 x.val.property⟩
  continuous_toFun :=
    ((𝒜.regLocusSliceFootprint h).continuous.comp
      (𝒜.regZeroSetSliceInclusion h).continuous).subtype_mk _

/-- The footprint maps of `W_IJ` and of the slice commute with the inclusions `W_IJ → C` and
`Z_I → X_I^reg`. -/
@[simp]
theorem coe_regZeroSetSliceFootprint_apply {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜.regZeroSetSlice h) :
    (𝒜.regZeroSetSliceFootprint h x : 𝒜.regLocus I) =
      𝒜.regLocusSliceFootprint h (𝒜.regZeroSetSliceInclusion h x) :=
  (rfl)

/-- The action of `g ∈ Γ_J` on the regular zero set `Z_J` maps `W_IJ` into itself. -/
theorem mapsTo_restrictAction_regZeroSetSlice {I J : Finset A} (h : I ⊆ J) (g : (α : J) → Γ α) :
    Set.MapsTo (TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
      (𝒜.regZeroSet J) (𝒜.mapsTo_regLocusAct_regZeroSet J) g)
      (𝒜.regZeroSetSlice h) (𝒜.regZeroSetSlice h) := fun x hx ↦ by
  rw [mem_regZeroSetSlice, TopCat.restrictAction_apply_coe]
  exact 𝒜.mapsTo_regLocusAct_regLocusSlice h g hx

/-- The footprint map `W_IJ → Z_I` intertwines the action of `g ∈ Γ_J` on `W_IJ` with that of
its restriction `g|_I ∈ Γ_I` on `Z_I`. -/
theorem regZeroSetSliceFootprint_restrictAction {I J : Finset A} (h : I ⊆ J) (g : (α : J) → Γ α)
    (x : 𝒜.regZeroSetSlice h) :
    𝒜.regZeroSetSliceFootprint h
        ⟨_, 𝒜.mapsTo_restrictAction_regZeroSetSlice h g x.property⟩ =
      TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I) (Finset.restrict₂ (π := Γ) h g)
        (𝒜.regZeroSetSliceFootprint h x) := by
  refine Subtype.ext ?_
  rw [TopCat.restrictAction_apply_coe, coe_regZeroSetSliceFootprint_apply,
    coe_regZeroSetSliceFootprint_apply, ← regLocusSliceFootprint_regLocusAct]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_regZeroSetSliceInclusion_apply]
  exact TopCat.restrictAction_apply_coe (Y := TopCat.of (𝒜.regLocus J)) _ _ _ g x.val

/-- For `I ⊆ J ⊆ K`, the footprint map `ψ_JK` sends a point of `Z_K` that lies in both `W_JK`
and `W_IK` into `W_IJ`. -/
theorem regZeroSetSliceFootprint_mem_regZeroSetSlice {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) (x : 𝒜.regZeroSet K) (hJ : x ∈ 𝒜.regZeroSetSlice hJK)
    (hI : x ∈ 𝒜.regZeroSetSlice (hIJ.trans hJK)) :
    𝒜.regZeroSetSliceFootprint hJK ⟨x, hJ⟩ ∈ 𝒜.regZeroSetSlice hIJ := by
  obtain ⟨hIK, hreg⟩ := 𝒜.mem_regLocusSlice.1 hI
  refine 𝒜.mem_regZeroSetSlice.2 (𝒜.mem_regLocusSlice.2
    ⟨(𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem hJK _).1 hIK, ?_⟩)
  simp only [coe_regZeroSetSliceFootprint_apply, coe_regLocusSliceFootprint_apply,
    coe_regZeroSetSliceInclusion_apply]
  rwa [𝒜.footprintMap_footprintMap_mk hIJ hJK]

/-- **The cocycle condition on the regular zeros.** For `I ⊆ J ⊆ K`, on the points of `Z_K` that
lie in both `W_JK` and `W_IK`, the footprint maps satisfy `ψ_IJ ∘ ψ_JK = ψ_IK`. -/
theorem regZeroSetSliceFootprint_regZeroSetSliceFootprint {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) (x : 𝒜.regZeroSet K) (hJ : x ∈ 𝒜.regZeroSetSlice hJK)
    (hI : x ∈ 𝒜.regZeroSetSlice (hIJ.trans hJK)) :
    𝒜.regZeroSetSliceFootprint hIJ
        ⟨_, 𝒜.regZeroSetSliceFootprint_mem_regZeroSetSlice hIJ hJK x hJ hI⟩ =
      𝒜.regZeroSetSliceFootprint (hIJ.trans hJK) ⟨x, hI⟩ := by
  refine Subtype.ext (Subtype.ext ?_)
  simp only [coe_regZeroSetSliceFootprint_apply, coe_regLocusSliceFootprint_apply,
    coe_regZeroSetSliceInclusion_apply]
  exact 𝒜.footprintMap_footprintMap_mk hIJ hJK _ (𝒜.mem_regLocusSlice.1 hI).fst

end TauCeti.ImplicitAtlasWithBoundary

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
of `X_I^reg` (for the charts `regLocusChartedSpace I`): the stalk endomorphism
`SymplecticGeometry.orientationSheafStalkEndOfIsHomeomorph` of the homeomorphism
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
  orientationSheafStalkEndOfIsHomeomorph k (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
    (𝒜.regLocusAct I g).toContinuousMap (Homeomorph.isHomeomorph _) x
    (Subtype.ext ((𝒜.coe_regLocusAct_apply I g x).trans hg))

theorem regLocusStalkMap_def {I : Finset A} (x : 𝒜.regLocus I) (g : (α : I) → Γ α)
    (hg : act I g x = x) :
    𝒜.regLocusStalkMap k x g hg =
      letI := 𝒜.regLocusChartedSpace I
      orientationSheafStalkEndOfIsHomeomorph k (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
        (𝒜.regLocusAct I g).toContinuousMap (Homeomorph.isHomeomorph _) x
        (Subtype.ext ((𝒜.coe_regLocusAct_apply I g x).trans hg)) :=
  (rfl)

/-- The identity of `Γ_I` acts on every stalk of the orientation sheaf of `X_I^reg` as the
identity. -/
@[simp]
theorem regLocusStalkMap_one {I : Finset A} (x : 𝒜.regLocus I) (h1 : act I 1 x = x) :
    𝒜.regLocusStalkMap k x 1 h1 = 𝟙 _ := by
  have h : (𝒜.regLocusAct I 1).toContinuousMap = ContinuousMap.id _ :=
    ContinuousMap.ext fun y ↦ Subtype.ext (by simp)
  simp only [regLocusStalkMap_def, h, orientationSheafStalkEndOfIsHomeomorph_id]

/-- If `g` and `h` fix `x`, the stalk map of `g * h` at `x` is that of `h` followed by that
of `g`. -/
@[reassoc]
theorem regLocusStalkMap_mul {I : Finset A} (x : 𝒜.regLocus I) (g h : (α : I) → Γ α)
    (hg : act I g x = x) (hh : act I h x = x) (hgh : act I (g * h) x = x) :
    𝒜.regLocusStalkMap k x (g * h) hgh =
      𝒜.regLocusStalkMap k x h hh ≫ 𝒜.regLocusStalkMap k x g hg := by
  have e : (𝒜.regLocusAct I (g * h)).toContinuousMap =
      (𝒜.regLocusAct I g).toContinuousMap.comp (𝒜.regLocusAct I h).toContinuousMap :=
    ContinuousMap.ext fun y ↦ Subtype.ext (by simp)
  simp only [regLocusStalkMap_def, e]
  let := 𝒜.regLocusChartedSpace I
  exact orientationSheafStalkEndOfIsHomeomorph_comp k
    (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) _ _ _ _ _ _ _ _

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
